import Veir.Interpreter.Memory

/-!
  Objects are laid out past every other object: the first lands right past
  the arena, and the next follows it with a guard byte, aligned.
-/

open Veir

/- Allocate, and return the new state with the object's address. -/
private def allocated (mem : MemoryState) (size : UInt64) : Option (MemoryState × UInt64) :=
  match mem.alloc size with
  | .ok (mem, p) => some (mem, p.address)
  | _ => none

#guard (allocated .empty 4).map (·.2) = some 0x10000
#guard ((allocated .empty 4).bind fun (m, _) => allocated m 4).map (·.2) = some 0x10010

/- Oversized objects trigger UB before the allocator considers available space. -/
#guard (memorySize (2 ^ 63)).isUB
#guard (memorySize (2 ^ 64)).isUB
#guard (MemoryState.empty.alloc (2 ^ 63)).isUB

/- The first object ends at 2^63 + 65535. After its guard byte, the next
   base is 2^63 + 65536. The second guard can be at 2^64 - 1 but no higher. -/
#guard Id.run do
  let .ok (mem, _) := MemoryState.empty.alloc (2 ^ 63 - 1) | return false
  let .ok (full, _) := mem.alloc (2 ^ 63 - 0x10000 - 1) | return false
  return (mem.alloc (2 ^ 63 - 0x10000)).isUB && (full.alloc 0).isUB

/- Even a caller-supplied object cannot authorize a store wrapping to address
   zero. Check size and one-past-address violations independently. -/
#guard Id.run do
  let last : UInt64 := 0xffffffffffffffff
  let mem := { MemoryState.empty with objects :=
    #[⟨0, 0⟩, ⟨65536, 2 ^ 64⟩, ⟨1, 2 ^ 63⟩, ⟨last, 1⟩] }
  let p : Data.Pointer := ⟨.object 1, last⟩
  return (mem.llvmStore p (.int 16 (.val 0x1234))).isUB &&
    (mem.checkAccess p.wildcard 2).isUB &&
    (mem.checkAccess ⟨.object 2, 1⟩ 1).isUB &&
    (mem.checkAccess ⟨.object 3, last⟩ 1).isUB

/- A missing object ID grants no access even at a valid address. -/
#guard Id.run do
  let .ok (mem, p) := MemoryState.empty.alloc 1 | return false
  let missing := { p with provenance := .object mem.objects.size }
  let .ok () := mem.checkAccess missing 0 | return false
  return (mem.load missing 1).isUB && (mem.llvmStore missing (.int 8 (.val 1))).isUB

/- Two pointers can have identical bits and different access rights. -/
#guard Id.run do
  let .ok (mem, p) := MemoryState.empty.alloc 4 | return false
  let .ok (mem, q) := mem.alloc 4 | return false
  let past := p.addBytes 16
  let .ok () := mem.checkAccess past 0 | return false
  let .ub _ := mem.checkAccess past 1 | return false
  let .ok () := mem.checkAccess q 4 | return false
  let .ok () := mem.checkAccess past.wildcard 4 | return false
  let .ub _ := mem.checkAccess past.wildcard 5 | return false
  let .ub _ := mem.checkAccess { Data.Pointer.null with address := q.address } 1 | return false
  return past.address == q.address &&
    (Data.LLVM.Ptr.val past).glb? (.val q) == some (.val q.wildcard)

/- An overlapping move snapshots the original fragments. Even a same-value
   integer overwrite loses the overwritten fragment. Restoring that fragment
   through an ordinary byte load/store recovers the pointer. -/
#guard Id.run do
  let .ok (mem, p) := MemoryState.empty.alloc 8 | return false
  let .ok (mem, slot) := mem.alloc 16 | return false
  let dest := slot.addBytes 1
  let .ok mem := mem.llvmStore slot (.addr (.val p)) | return false
  let .ok mem := mem.memmove dest slot 8 | return false
  let ptrAt := fun (m : MemoryState) => do
    let b ← m.loadByte dest 64
    return m.ptrOfByte b (m.loadTags dest.address 8)
  let .ok (.val moved) := ptrAt mem | return false
  let high := dest.addBytes 7
  let .ok saved := mem.llvmLoad high byte8Type | return false
  let .ok mem := mem.llvmStore high (.int 8 (.val 0)) | return false
  let .ok (.val broken) := ptrAt mem | return false
  let .ub _ := mem.checkAccess broken 1 | return false
  let .ok mem := mem.llvmStore high saved | return false
  let .ok (.val restored) := ptrAt mem | return false
  -- Both high bytes are zero, but the fragment at index 6 cannot replace index 7.
  let .ok other := mem.llvmLoad (dest.addBytes 6) byte8Type | return false
  let .ok mem := mem.llvmStore high other | return false
  let .ok (.val misplaced) := ptrAt mem | return false
  let .ub _ := mem.checkAccess misplaced 1 | return false
  return moved == p && broken.address == p.address && restored == p && misplaced.address == p.address

/- A right shift introduces untagged high bytes. Storing and reloading the
   shifted value must preserve both its bits and its tag representation. -/
#guard Id.run do
  let .ok (mem, p) := MemoryState.empty.alloc 8 | return false
  let ptr := Data.LLVM.Ptr.val p
  let tags := ByteProvenance.shift (ByteProvenance.ofPtr ptr) 64 8 false
  let shifted := RuntimeValue.byte 64 (ptr.toByte.lshr (.val 8)) tags
  let .ok mem := mem.llvmStore p shifted | return false
  let .ok loaded := mem.llvmLoad p (TypeAttr.of LLVM.ByteType ⟨64⟩) | return false
  return loaded == shifted

/- One vector access must fit in one object, even for a wildcard pointer. -/
#guard Id.run do
  let mem := { MemoryState.empty with objects := #[⟨0, 0⟩, ⟨65536, 4⟩, ⟨65540, 4⟩] }
  let p : Data.Pointer := ⟨.object 1, 65536⟩
  let ty : TypeAttr := VectorType.mk #[2] (.integerType (IntegerType.signless 32)) #[]
  let v := RuntimeValue.vec 32 #[.val 1, .val 2]
  return (p.lane 4 1).provenance == p.provenance && (mem.llvmLoad p ty).isUB &&
    (mem.llvmLoad p.wildcard ty).isUB && (mem.llvmStore p v).isUB &&
    (mem.llvmStore p.wildcard v).isUB

/- Reassembling intact bytes restores the pointer. Partial writes destroy tags. -/
#guard Id.run do
  let p : Data.Pointer := ⟨.object 1, 65536⟩
  let tags := ByteProvenance.ofPtr (.val p)
  let high := tags.bitextract 64 (.val 32) 32
  let low := tags.bitextract 64 (.val 0) 32
  let joined := low.bitinsert high 64 (.val 32) 32
  let overwritten := joined.bitinsert #[] 64 (.val 7) 2
  return joined == tags && (tags.bitextract 64 (.val 1) 8).isEmpty &&
    overwritten[0]?.join.isNone && overwritten[1]?.join.isNone && overwritten[2]? == tags[2]?

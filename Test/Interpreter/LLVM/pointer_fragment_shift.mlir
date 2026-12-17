// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

// Recover the last byte of a stored pointer through a byte-aligned shift
// and truncation. Writing the fragment back must keep its original index.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i64 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %shift = "llvm.mlir.constant"() <{value = 56 : i64}> : () -> i64
    %p = "llvm.alloca"(%one) <{elem_type = i64}> : (i64) -> !llvm.ptr
    %slot = "llvm.alloca"(%one) <{elem_type = !llvm.ptr}> : (i64) -> !llvm.ptr
    "llvm.store"(%one, %p) : (i64, !llvm.ptr) -> ()
    %bits = "llvm.bitcast"(%p) : (!llvm.ptr) -> !llvm.byte<64>
    "llvm.store"(%bits, %slot) : (!llvm.byte<64>, !llvm.ptr) -> ()
    %loaded = "llvm.load"(%slot) : (!llvm.ptr) -> !llvm.byte<64>
    %shifted = "llvm.lshr"(%loaded, %shift) : (!llvm.byte<64>, i64) -> !llvm.byte<64>
    %last = "llvm.trunc"(%shifted) : (!llvm.byte<64>) -> !llvm.byte<8>
    %end = "llvm.getelementptr"(%slot) <{elem_type = i8, rawConstantIndices = array<i32: 7>}> : (!llvm.ptr) -> !llvm.ptr
    "llvm.store"(%last, %end) : (!llvm.byte<8>, !llvm.ptr) -> ()
    %q = "llvm.load"(%slot) : (!llvm.ptr) -> !llvm.ptr
    %v = "llvm.load"(%q) : (!llvm.ptr) -> i64
    "llvm.return"(%v) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000000000000001#64]

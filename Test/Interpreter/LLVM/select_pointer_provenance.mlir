// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE

// The two globals are 16 bytes apart in VeIR. Comparing addresses selects
// %past, whose provenance remains @p through the select and block argument.
// Selecting %q or losing provenance would instead read 7.

"builtin.module"() ({
  "llvm.mlir.global"() <{addr_space = 0 : i32, global_type = i32, linkage = #llvm.linkage<internal>, sym_name = "p", value = 5 : i32}> ({
  }) : () -> ()
  "llvm.mlir.global"() <{addr_space = 0 : i32, global_type = i32, linkage = #llvm.linkage<internal>, sym_name = "q", value = 7 : i32}> ({
  }) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<i32 ()>, sym_name = "main"}> ({
    ^entry():
      %p = "llvm.mlir.addressof"() <{global_name = @p}> : () -> !llvm.ptr
      %q = "llvm.mlir.addressof"() <{global_name = @q}> : () -> !llvm.ptr
      %past = "llvm.getelementptr"(%p) <{elem_type = i8, rawConstantIndices = array<i32: 16>}> : (!llvm.ptr) -> !llvm.ptr
      %eq = "llvm.icmp"(%past, %q) <{predicate = 0 : i64}> : (!llvm.ptr, !llvm.ptr) -> i1
      %selected = "llvm.select"(%eq, %past, %q) : (i1, !llvm.ptr, !llvm.ptr) -> !llvm.ptr
      "llvm.br"(%selected) [^read] : (!llvm.ptr) -> ()
    ^read(%ptr : !llvm.ptr):
      %v = "llvm.load"(%ptr) : (!llvm.ptr) -> i32
      "llvm.return"(%v) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Undefined behavior

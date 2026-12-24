// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// An inbounds GEP can go one past the allocation and then back to its base.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i1 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i32}> : () -> i32
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i32) -> !llvm.ptr
    %end = "llvm.getelementptr"(%p) <{elem_type = i32, rawConstantIndices = array<i32: 1>, noWrapFlags = 3 : i32}> : (!llvm.ptr) -> !llvm.ptr
    %q = "llvm.getelementptr"(%end) <{elem_type = i8, rawConstantIndices = array<i32: -4>, noWrapFlags = 3 : i32}> : (!llvm.ptr) -> !llvm.ptr
    %r = "llvm.icmp"(%p, %q) <{predicate = 0 : i64}> : (!llvm.ptr, !llvm.ptr) -> i1
    "llvm.return"(%r) : (i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x1#1]

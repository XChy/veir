// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// The same negative step wraps when added as an unsigned offset under nuw.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i1 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i32}> : () -> i32
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i32) -> !llvm.ptr
    %end = "llvm.getelementptr"(%p) <{elem_type = i32, rawConstantIndices = array<i32: 1>, noWrapFlags = 3 : i32}> : (!llvm.ptr) -> !llvm.ptr
    %q = "llvm.getelementptr"(%end) <{elem_type = i8, rawConstantIndices = array<i32: -4>, noWrapFlags = 4 : i32}> : (!llvm.ptr) -> !llvm.ptr
    %r = "llvm.icmp"(%p, %q) <{predicate = 0 : i64}> : (!llvm.ptr, !llvm.ptr) -> i1
    "llvm.return"(%r) : (i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[poison]

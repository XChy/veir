// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// Leaving the object poisons the result even when the offsets cancel.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i1 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i32}> : () -> i32
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i32) -> !llvm.ptr
    %q = "llvm.getelementptr"(%p) <{elem_type = !llvm.array<4 x i8>, rawConstantIndices = array<i32: 2, -8>, noWrapFlags = 3 : i32}> : (!llvm.ptr) -> !llvm.ptr
    %r = "llvm.icmp"(%p, %q) <{predicate = 0 : i64}> : (!llvm.ptr, !llvm.ptr) -> i1
    "llvm.return"(%r) : (i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[poison]

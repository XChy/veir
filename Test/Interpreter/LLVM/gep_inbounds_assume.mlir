// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// The one-past address is legal. A second step out of bounds produces poison
// before any memory access, so the comparison cannot satisfy the assumption.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i32 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i32}> : () -> i32
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i32) -> !llvm.ptr
    %end = "llvm.getelementptr"(%p) <{elem_type = i32, rawConstantIndices = array<i32: 1>, noWrapFlags = 3 : i32}> : (!llvm.ptr) -> !llvm.ptr
    %past = "llvm.getelementptr"(%end) <{elem_type = i8, rawConstantIndices = array<i32: 1>, noWrapFlags = 3 : i32}> : (!llvm.ptr) -> !llvm.ptr
    %c = "llvm.icmp"(%p, %past) <{predicate = 1 : i64}> : (!llvm.ptr, !llvm.ptr) -> i1
    "llvm.intr.assume"(%c) <{op_bundle_sizes = array<i32>}> : (i1) -> ()
    "llvm.return"(%one) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Undefined behavior

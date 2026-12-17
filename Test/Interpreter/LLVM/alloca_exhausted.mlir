// RUN: not veir-interpret %s 2>&1 | filecheck %s
// RUN: CTREE_FAIL_CHECK
// NO_CROSS_CHECK: exhaustion depends on the interpreter's allocation policy.

// Each allocation has a legal size, but together they exhaust the address space.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> i64}> ({
    %n = "llvm.mlir.constant"() <{value = 9223372036854775807 : i64}> : () -> i64
    %a = "llvm.alloca"(%n) <{elem_type = i8}> : (i64) -> !llvm.ptr
    %b = "llvm.alloca"(%n) <{elem_type = i8}> : (i64) -> !llvm.ptr
    "func.return"(%n) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: error: failed to interpret operation
// CHECK-NEXT: %b = "llvm.alloca"
// CTREE: error: failed to interpret module

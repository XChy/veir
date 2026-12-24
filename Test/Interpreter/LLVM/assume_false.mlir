// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// A false assumption triggers UB even when the return value is independent.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i8 ()>}> ({
    %f = "llvm.mlir.constant"() <{value = false}> : () -> i1
    %r = "llvm.mlir.constant"() <{value = 7 : i8}> : () -> i8
    "llvm.intr.assume"(%f) <{op_bundle_sizes = array<i32>}> : (i1) -> ()
    "llvm.return"(%r) : (i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Undefined behavior

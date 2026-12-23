// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

"builtin.module"() ({
  "func.func"() <{sym_name = "f", function_type = (vector<2xi32>, i64) -> ()}> ({
  ^bb0(%x0: vector<2xi32>, %x1: i64):
    %r = "llvm.extractelement"(%x0, %x1) : (vector<2xi32>, i64) -> i16
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.extractelement: Expected the result to have the vector element type

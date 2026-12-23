// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

"builtin.module"() ({
  "func.func"() <{function_type = (vector<4xi32>, vector<2xi32>) -> (), sym_name = "f"}> ({
  ^bb0(%x: vector<4xi32>, %y: vector<2xi32>):
    %r = "llvm.shl"(%x, %y) : (vector<4xi32>, vector<2xi32>) -> vector<4xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected both operands to match the integer vector result type

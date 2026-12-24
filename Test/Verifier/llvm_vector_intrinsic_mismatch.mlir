// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

"builtin.module"() ({
  "func.func"() <{function_type = (vector<4xi8>, vector<2xi8>) -> (), sym_name = "f"}> ({
  ^bb0(%x: vector<4xi8>, %y: vector<2xi8>):
    %r = "llvm.intr.fshl"(%x, %x, %y) : (vector<4xi8>, vector<4xi8>, vector<2xi8>) -> vector<4xi8>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected all operands to match the integer vector result type

// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

"builtin.module"() ({
  "func.func"() <{function_type = (vector<4xi8>) -> (), sym_name = "f"}> ({
  ^bb0(%x: vector<4xi8>):
    %r = "llvm.zext"(%x) : (vector<4xi8>) -> vector<2xi16>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Expected matching vector shapes

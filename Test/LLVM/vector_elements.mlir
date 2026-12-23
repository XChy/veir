// RUN: VEIR_ROUNDTRIP
// RUN: MLIR_ROUNDTRIP

"builtin.module"() ({
  "func.func"() <{sym_name = "shuffle", function_type = (vector<2xi8>, vector<2xi8>, i128) -> i8}> ({
  ^bb0(%a: vector<2xi8>, %b: vector<2xi8>, %i: i128):
    %v = "llvm.shufflevector"(%a, %b) <{mask = array<i32: 3, -1, 0>}> : (vector<2xi8>, vector<2xi8>) -> vector<3xi8>
    %x = "llvm.extractelement"(%v, %i) : (vector<3xi8>, i128) -> i8
    "func.return"(%x) : (i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: "llvm.shufflevector"({{.*}}) <{"mask" = array<i32: 3, -1, 0>}> : (vector<2xi8>, vector<2xi8>) -> vector<3xi8>
// CHECK: "llvm.extractelement"({{.*}}) : (vector<3xi8>, i128) -> i8

// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: this test inspects the vector lanes printed by VeIR.

// The middle lane overflows with nsw. The last lane wraps without flags.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (vector<3xi8>, vector<3xi8>, vector<3xi8>)}> ({
    %x = "llvm.mlir.constant"() <{value = dense<[5, 127, -1]> : vector<3xi8>}> : () -> vector<3xi8>
    %y = "llvm.mlir.constant"() <{value = dense<2> : vector<3xi8>}> : () -> vector<3xi8>
    %a = "llvm.add"(%x, %y) <{overflowFlags = 1 : i32}> : (vector<3xi8>, vector<3xi8>) -> vector<3xi8>
    %b = "llvm.sub"(%x, %y) : (vector<3xi8>, vector<3xi8>) -> vector<3xi8>
    %c = "llvm.mul"(%a, %b) : (vector<3xi8>, vector<3xi8>) -> vector<3xi8>
    "func.return"(%a, %b, %c) : (vector<3xi8>, vector<3xi8>, vector<3xi8>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[<0x07#8, poison, 0x01#8>, <0x03#8, 0x7d#8, 0xfd#8>, <0x15#8, poison, 0xfd#8>]

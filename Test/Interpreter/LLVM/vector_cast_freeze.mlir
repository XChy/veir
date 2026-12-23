// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: this test inspects the vector lanes printed by VeIR.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (vector<3xi8>, vector<3xi16>, vector<3xi16>, vector<3xi8>, vector<3xi8>)}> ({
    %x = "llvm.mlir.constant"() <{value = dense<[-1, 7, 128]> : vector<3xi16>}> : () -> vector<3xi16>
    %t = "llvm.trunc"(%x) <{overflowFlags = 1 : i32}> : (vector<3xi16>) -> vector<3xi8>
    %s = "llvm.sext"(%t) : (vector<3xi8>) -> vector<3xi16>
    %z = "llvm.zext"(%t) <{nonNeg}> : (vector<3xi8>) -> vector<3xi16>
    %f = "llvm.freeze"(%t) : (vector<3xi8>) -> vector<3xi8>
    %r = "llvm.xor"(%f, %f) : (vector<3xi8>, vector<3xi8>) -> vector<3xi8>
    "func.return"(%t, %s, %z, %f, %r) : (vector<3xi8>, vector<3xi16>, vector<3xi16>, vector<3xi8>, vector<3xi8>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[<0xff#8, 0x07#8, poison>, <0xffff#16, 0x0007#16, poison>, <poison, 0x0007#16, poison>, <0xff#8, 0x07#8, 0x00#8>, <0x00#8, 0x00#8, 0x00#8>]

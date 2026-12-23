// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: this test inspects the vector lanes printed by VeIR.

// Signed and unsigned comparisons disagree in the first lane.
// The scalar select ignores its unselected poison vector.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (vector<3xi8>, vector<3xi8>)}> ({
    %a = "llvm.mlir.constant"() <{value = dense<[-1, 2, 7]> : vector<3xi8>}> : () -> vector<3xi8>
    %b = "llvm.mlir.constant"() <{value = dense<3> : vector<3xi8>}> : () -> vector<3xi8>
    %p = "llvm.mlir.poison"() : () -> vector<3xi8>
    %f = "llvm.mlir.zero"() : () -> i1
    %x = "llvm.select"(%f, %p, %a) : (i1, vector<3xi8>, vector<3xi8>) -> vector<3xi8>
    %s = "llvm.icmp"(%x, %b) <{predicate = 2 : i64}> : (vector<3xi8>, vector<3xi8>) -> vector<3xi1>
    %u = "llvm.icmp"(%x, %b) <{predicate = 6 : i64}> : (vector<3xi8>, vector<3xi8>) -> vector<3xi1>
    %min = "llvm.select"(%s, %x, %b) : (vector<3xi1>, vector<3xi8>, vector<3xi8>) -> vector<3xi8>
    %umin = "llvm.select"(%u, %x, %b) : (vector<3xi1>, vector<3xi8>, vector<3xi8>) -> vector<3xi8>
    "func.return"(%min, %umin) : (vector<3xi8>, vector<3xi8>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[<0xff#8, 0x02#8, 0x03#8>, <0x03#8, 0x02#8, 0x03#8>]

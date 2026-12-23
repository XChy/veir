// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: this test inspects the vector lanes printed by VeIR.

// Arithmetic does not require byte-sized elements, even though vector loads do.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> vector<3xi1>}> ({
    %bits = "llvm.mlir.constant"() <{value = dense<[true, false, true]> : vector<3xi1>}> : () -> vector<3xi1>
    %ones = "llvm.mlir.constant"() <{value = dense<true> : vector<3xi1>}> : () -> vector<3xi1>
    %zero = "llvm.mlir.zero"() : () -> vector<3xi1>
    %mask = "llvm.or"(%bits, %zero) <{isDisjoint}> : (vector<3xi1>, vector<3xi1>) -> vector<3xi1>
    %result = "llvm.xor"(%mask, %ones) : (vector<3xi1>, vector<3xi1>) -> vector<3xi1>
    "func.return"(%result) : (vector<3xi1>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[<0x0#1, 0x1#1, 0x0#1>]

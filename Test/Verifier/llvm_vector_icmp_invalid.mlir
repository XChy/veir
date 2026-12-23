// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

"builtin.module"() ({
  "func.func"() <{sym_name = "f", function_type = (vector<2xi32>, vector<2xi32>) -> ()}> ({
  ^bb0(%x0: vector<2xi32>, %x1: vector<2xi32>):
    %r = "llvm.icmp"(%x0, %x1) <{predicate = 0 : i64}> : (vector<2xi32>, vector<2xi32>) -> vector<3xi1>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.icmp: Expected an i1 vector matching the operand shape

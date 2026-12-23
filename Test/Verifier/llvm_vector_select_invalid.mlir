// RUN: not veir-opt %s 2>&1 | filecheck %s

"builtin.module"() ({
  "func.func"() <{sym_name = "f", function_type = (vector<3xi1>, vector<2xi32>, vector<2xi32>) -> ()}> ({
  ^bb0(%x0: vector<3xi1>, %x1: vector<2xi32>, %x2: vector<2xi32>):
    %r = "llvm.select"(%x0, %x1, %x2) : (vector<3xi1>, vector<2xi32>, vector<2xi32>) -> vector<2xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.select: Expected i1 or an i1 vector matching the selected vectors

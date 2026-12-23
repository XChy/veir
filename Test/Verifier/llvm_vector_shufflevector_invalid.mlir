// RUN: not veir-opt %s 2>&1 | filecheck %s

"builtin.module"() ({
  "func.func"() <{sym_name = "f", function_type = (vector<2xi32>, vector<2xi32>) -> ()}> ({
  ^bb0(%x0: vector<2xi32>, %x1: vector<2xi32>):
    %r = "llvm.shufflevector"(%x0, %x1) <{mask = array<i32: 4, 0>}> : (vector<2xi32>, vector<2xi32>) -> vector<2xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: llvm.shufflevector: Shuffle index outside the concatenated input vectors

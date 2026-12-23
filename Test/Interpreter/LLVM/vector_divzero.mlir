// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// A zero divisor in the second lane makes the entire operation undefined.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i32 ()>}> ({
    %x = "llvm.mlir.constant"() <{value = dense<7> : vector<2xi32>}> : () -> vector<2xi32>
    %y = "llvm.mlir.constant"() <{value = dense<[2, 0]> : vector<2xi32>}> : () -> vector<2xi32>
    %q = "llvm.udiv"(%x, %y) : (vector<2xi32>, vector<2xi32>) -> vector<2xi32>
    %zero = "llvm.mlir.zero"() : () -> i32
    "llvm.return"(%zero) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Undefined behavior

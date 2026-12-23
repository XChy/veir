// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// Insert into a poison vector, then select the inserted lane from the second input.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i32 ()>}> ({
    %a = "llvm.mlir.constant"() <{value = dense<[8, 9]> : vector<2xi32>}> : () -> vector<2xi32>
    %p = "llvm.mlir.poison"() : () -> vector<2xi32>
    %x = "llvm.mlir.constant"() <{value = 42 : i32}> : () -> i32
    %i = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %b = "llvm.insertelement"(%p, %x, %i) : (vector<2xi32>, i32, i64) -> vector<2xi32>
    %s = "llvm.shufflevector"(%a, %b) <{mask = array<i32: 0, 3, -1>}> : (vector<2xi32>, vector<2xi32>) -> vector<3xi32>
    %r = "llvm.extractelement"(%s, %i) : (vector<3xi32>, i64) -> i32
    "llvm.return"(%r) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000002a#32]

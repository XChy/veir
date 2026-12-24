// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// Count set bits per byte and reduce the four counts.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i8 ()>}> ({
    %i = "llvm.mlir.constant"() <{value = 16909311 : i32}> : () -> i32
    %v = "llvm.bitcast"(%i) : (i32) -> vector<4xi8>
    %c = "llvm.intr.ctpop"(%v) : (vector<4xi8>) -> vector<4xi8>
    %sum = "llvm.intr.vector.reduce.add"(%c) : (vector<4xi8>) -> i8
    "llvm.return"(%sum) : (i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0c#8]

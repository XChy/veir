// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: inspect the intermediate vector values and the little-endian bitcast.

"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (i32, vector<2xi16>, vector<4xi8>, i8, i8)}> ({
    %v = "llvm.mlir.constant"() <{value = dense<[1, 2, 3, -1]> : vector<4xi8>}> : () -> vector<4xi8>
    %i = "llvm.bitcast"(%v) : (vector<4xi8>) -> i32
    %h = "llvm.bitcast"(%i) : (i32) -> vector<2xi16>
    %s = "llvm.intr.bswap"(%h) : (vector<2xi16>) -> vector<2xi16>
    %b = "llvm.bitcast"(%s) : (vector<2xi16>) -> vector<4xi8>
    %c = "llvm.intr.ctpop"(%b) : (vector<4xi8>) -> vector<4xi8>
    %x = "llvm.intr.sadd.sat"(%c, %c) : (vector<4xi8>, vector<4xi8>) -> vector<4xi8>
    %sum = "llvm.intr.vector.reduce.add"(%x) : (vector<4xi8>) -> i8
    %min = "llvm.intr.vector.reduce.smin"(%v) : (vector<4xi8>) -> i8
    "func.return"(%i, %s, %x, %sum, %min) : (i32, vector<2xi16>, vector<4xi8>, i8, i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0xff030201#32, <0x0102#16, 0x03ff#16>, <0x02#8, 0x02#8, 0x10#8, 0x04#8>, 0x18#8, 0xff#8]

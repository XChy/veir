// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// On little-endian targets the two i16 lanes are 0x0304 and 0x0102.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i32 ()>}> ({
    %x = "llvm.mlir.constant"() <{value = 16909060 : i32}> : () -> i32
    %a = "llvm.bitcast"(%x) : (i32) -> vector<4xi8>
    %b = "llvm.bitcast"(%a) : (vector<4xi8>) -> vector<2xi16>
    %v = "llvm.intr.bswap"(%b) : (vector<2xi16>) -> vector<2xi16>
    %r = "llvm.bitcast"(%v) : (vector<2xi16>) -> i32
    "llvm.return"(%r) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x02010403#32]

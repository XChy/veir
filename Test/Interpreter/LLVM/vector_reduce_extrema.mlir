// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// The lane 0x80 is the signed minimum, while 1 is the unsigned minimum.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i8 ()>}> ({
    %x = "llvm.mlir.constant"() <{value = 384 : i16}> : () -> i16
    %v = "llvm.bitcast"(%x) : (i16) -> vector<2xi8>
    %s = "llvm.intr.vector.reduce.smin"(%v) : (vector<2xi8>) -> i8
    %u = "llvm.intr.vector.reduce.umin"(%v) : (vector<2xi8>) -> i8
    %r = "llvm.xor"(%s, %u) : (i8, i8) -> i8
    "llvm.return"(%r) : (i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x81#8]

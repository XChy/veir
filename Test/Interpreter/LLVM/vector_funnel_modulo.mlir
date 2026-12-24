// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// Each shift is reduced modulo 8. Shift 8 selects 0x12, shift 12 forms 0x4c.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i16 ()>}> ({
    %x = "llvm.mlir.constant"() <{value = 13330 : i16}> : () -> i16
    %y = "llvm.mlir.constant"() <{value = 52651 : i16}> : () -> i16
    %k = "llvm.mlir.constant"() <{value = 3080 : i16}> : () -> i16
    %a = "llvm.bitcast"(%x) : (i16) -> vector<2xi8>
    %b = "llvm.bitcast"(%y) : (i16) -> vector<2xi8>
    %s = "llvm.bitcast"(%k) : (i16) -> vector<2xi8>
    %v = "llvm.intr.fshl"(%a, %b, %s) : (vector<2xi8>, vector<2xi8>, vector<2xi8>) -> vector<2xi8>
    %r = "llvm.bitcast"(%v) : (vector<2xi8>) -> i16
    "llvm.return"(%r) : (i16) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x4c12#16]

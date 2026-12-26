// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the pointer provenance in the output is specific to VeIR.

// Untagged zero bits and the null pointer have the same address. Only
// the latter carries the provenance of object zero.
"builtin.module"() ({
  "func.func"() <{sym_name = "main", function_type = () -> (!llvm.ptr, !llvm.ptr)}> ({
    %zero = "llvm.mlir.constant"() <{value = 0 : i64}> : () -> i64
    %bits = "llvm.bitcast"(%zero) : (i64) -> !llvm.byte<64>
    %lost = "llvm.bitcast"(%bits) : (!llvm.byte<64>) -> !llvm.ptr
    %null = "llvm.mlir.zero"() : () -> !llvm.ptr
    %repr = "llvm.bitcast"(%null) : (!llvm.ptr) -> !llvm.byte<64>
    %restored = "llvm.bitcast"(%repr) : (!llvm.byte<64>) -> !llvm.ptr
    "func.return"(%lost, %restored) : (!llvm.ptr, !llvm.ptr) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[ptr(lost, 0), ptr(0, 0)]

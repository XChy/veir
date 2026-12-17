// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: an oversized global can exhaust the host's memory.

// Check the full byte count before conversion to UInt64. This type occupies
// exactly 2^64 bytes and would otherwise become a zero-sized global.
"builtin.module"() ({
  "llvm.mlir.global"() <{addr_space = 0 : i32, global_type = !llvm.array<4294967296 x !llvm.array<4294967296 x i8>>, linkage = #llvm.linkage<external>, sym_name = "g"}> ({
  }) : () -> ()
  "llvm.func"() <{function_type = !llvm.func<i8 ()>, sym_name = "main"}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i8}> : () -> i8
    "llvm.return"(%one) : (i8) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Undefined behavior

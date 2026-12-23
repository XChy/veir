// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: llvm.byte is specific to the byte model.

// Copy a pointer in two byte-aligned halves and dereference the result.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i64 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %lo = "llvm.mlir.constant"() <{value = 0 : i32}> : () -> i32
    %hi = "llvm.mlir.constant"() <{value = 32 : i32}> : () -> i32
    %p = "llvm.alloca"(%one) <{elem_type = i64}> : (i64) -> !llvm.ptr
    "llvm.store"(%one, %p) : (i64, !llvm.ptr) -> ()
    %bits = "llvm.bitcast"(%p) : (!llvm.ptr) -> !llvm.byte<64>
    %a = "llvm.bitextract"(%bits, %lo) : (!llvm.byte<64>, i32) -> !llvm.byte<32>
    %b = "llvm.bitextract"(%bits, %hi) : (!llvm.byte<64>, i32) -> !llvm.byte<32>
    %empty = "llvm.mlir.poison"() : () -> !llvm.byte<64>
    %low = "llvm.bitinsert"(%empty, %a, %lo) : (!llvm.byte<64>, !llvm.byte<32>, i32) -> !llvm.byte<64>
    %both = "llvm.bitinsert"(%low, %b, %hi) : (!llvm.byte<64>, !llvm.byte<32>, i32) -> !llvm.byte<64>
    %q = "llvm.bitcast"(%both) : (!llvm.byte<64>) -> !llvm.ptr
    %v = "llvm.load"(%q) : (!llvm.ptr) -> i64
    "llvm.return"(%v) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000000000000001#64]

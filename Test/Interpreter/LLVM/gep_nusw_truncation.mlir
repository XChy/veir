// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// Truncating 2^64 to the 64-bit pointer index type loses the signed value.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i1 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i32}> : () -> i32
    %p = "llvm.alloca"(%one) <{elem_type = i32}> : (i32) -> !llvm.ptr
    %wide = "llvm.mlir.constant"() <{value = 18446744073709551616 : i128}> : () -> i128
    %q = "llvm.getelementptr"(%p, %wide) <{elem_type = i8, rawConstantIndices = array<i32: -2147483648>, noWrapFlags = 2 : i32}> : (!llvm.ptr, i128) -> !llvm.ptr
    %r = "llvm.icmp"(%p, %q) <{predicate = 0 : i64}> : (!llvm.ptr, !llvm.ptr) -> i1
    "llvm.return"(%r) : (i1) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[poison]

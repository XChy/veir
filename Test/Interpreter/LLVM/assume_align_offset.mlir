// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// The align bundle tests q minus the offset. The address of q alone is odd.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i32 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i32}> : () -> i32
    %p = "llvm.alloca"(%one) <{elem_type = i32, alignment = 4 : i64}> : (i32) -> !llvm.ptr
    %q = "llvm.getelementptr"(%p) <{elem_type = i8, rawConstantIndices = array<i32: 1>, noWrapFlags = 3 : i32}> : (!llvm.ptr) -> !llvm.ptr
    %t = "llvm.mlir.constant"() <{value = true}> : () -> i1
    %r = "llvm.mlir.constant"() <{value = 4 : i32}> : () -> i32
    "llvm.intr.assume"(%t, %q, %r, %one) <{op_bundle_sizes = array<i32: 3>, op_bundle_tags = ["align"]}> : (i1, !llvm.ptr, i32, i32) -> ()
    "llvm.return"(%r) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x00000004#32]

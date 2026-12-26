// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI_CHECK
// RUN: ALIVE_EXEC_CHECK

// Freezing a poison pointer yields some pointer; the interpreter picks address zero.
// llubi and alive-exec pick some pointer as well; which one is theirs to choose.
// In CTrees, freeze may choose any address without access rights. The default runner chooses address zero.

"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<!llvm.ptr ()>}> ({
    %p = "llvm.mlir.poison"() : () -> !llvm.ptr
    %f = "llvm.freeze"(%p) : (!llvm.ptr) -> !llvm.ptr
    "llvm.return"(%f) : (!llvm.ptr) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[ptr(lost, 0)]
// ALIVE_EXEC: Program output: #[ptr]
// LLUBI: Program output: #[ptr]

// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// The first allocation moves the next available address off a 64-byte boundary.
// An explicitly aligned store through the second allocation must still succeed.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i64 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i64}> : () -> i64
    %a = "llvm.alloca"(%one) <{elem_type = i64, alignment = 1 : i64}> : (i64) -> !llvm.ptr
    %b = "llvm.alloca"(%one) <{elem_type = i64, alignment = 64 : i64}> : (i64) -> !llvm.ptr
    "llvm.store"(%one, %b) <{alignment = 64 : i64}> : (i64, !llvm.ptr) -> ()
    %res = "llvm.load"(%b) <{alignment = 64 : i64}> : (!llvm.ptr) -> i64
    "llvm.return"(%res) : (i64) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0000000000000001#64]

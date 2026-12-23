// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// RUN: LLUBI
// RUN: ALIVE_EXEC

// Signed division rounds toward zero. Read back the packed lanes after a store.
"builtin.module"() ({
  "llvm.func"() <{sym_name = "main", function_type = !llvm.func<i32 ()>}> ({
    %one = "llvm.mlir.constant"() <{value = 1 : i32}> : () -> i32
    %slot = "llvm.alloca"(%one) <{elem_type = i32, alignment = 4 : i64}> : (i32) -> !llvm.ptr
    %x = "llvm.mlir.constant"() <{value = dense<[-7, 11]> : vector<2xi16>}> : () -> vector<2xi16>
    %y = "llvm.mlir.constant"() <{value = dense<3> : vector<2xi16>}> : () -> vector<2xi16>
    %q = "llvm.sdiv"(%x, %y) : (vector<2xi16>, vector<2xi16>) -> vector<2xi16>
    %r = "llvm.srem"(%x, %y) : (vector<2xi16>, vector<2xi16>) -> vector<2xi16>
    %diff = "llvm.sub"(%q, %r) : (vector<2xi16>, vector<2xi16>) -> vector<2xi16>
    "llvm.store"(%diff, %slot) <{alignment = 4 : i64}> : (vector<2xi16>, !llvm.ptr) -> ()
    %packed = "llvm.load"(%slot) : (!llvm.ptr) -> i32
    "llvm.return"(%packed) : (i32) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: Program output: #[0x0001ffff#32]

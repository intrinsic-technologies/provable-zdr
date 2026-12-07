import ProvableZdr.Llama2c.Musl.Fn.QsortLoopFrame

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A byte offset from the bottom of the admitted qsort stack region. -/
def stackAt (c : Call) (o : Nat) := bottom c+BitVec.ofNat 64 o

theorem headerAt (c : Call) (k : Nat) :
    (header c).sp+BitVec.ofNat 64 k=stackAt c (1400+k) := by
  change c.rsp-888+_=c.rsp-2288+BitVec.ofNat 64 (1400+k)
  rw [BitVec.ofNat_add]; bv_omega

theorem Stack.offset {c} (s : Stack c) {o : Nat} (h : o<2296) :
    (stackAt c o).toNat=(bottom c).toNat+o := toNat_add_ofNat s.read.1 h

theorem Stack.readAt {c} (s : Stack c) {o n : Nat} (off : o<2296) (ok : o+n≤2296) :
    Readable c.mem (stackAt c o) n := by
  apply s.read.sub <;> rw [s.offset off] <;> omega

theorem Stack.writeAt {c} (s : Stack c) {o n : Nat} (ok : o+n≤2288) :
    Writable code c.mem (stackAt c o) n := by
  apply s.write.sub <;> rw [s.offset (by omega : o<2296)] <;> omega

/-- The two mask words and pushed arguments use 64 bits. The saved rank uses
32 bits. Offsets and widths determine which prior input a later load observes. -/
structure StackStore where
  offset : Nat
  width : Nat
  bits : BitVec width

namespace StackStore

def valid (x : StackStore) := x.offset+x.width/8≤2288 ∧ x.width%8=0 ∧ x.width≤128
def compatible (o n : Nat) (x : StackStore) :=
  (x.offset=o ∧ x.width=n) ∨ o+n/8≤x.offset ∨ x.offset+x.width/8≤o

def run (c : Call) : List StackStore → KernelData → KernelData
  | [],m => m
  | x::xs,m => run c xs (memStore m (stackAt c x.offset) x.bits)

def ranges (c : Call) (xs : List StackStore) : List Range := xs.map (fun x => (stackAt c x.offset,x.width/8))

def value (o n : Nat) : List StackStore → BitVec n → BitVec n
  | [],v => v
  | x::xs,v => value o n xs (if x.offset=o ∧ x.width=n then x.bits.setWidth n else v)

theorem frame (c : Call) (xs : List StackStore) (m : KernelData) : KeptBytes m (run c xs m) (ranges c xs) := by
  induction xs generalizing m with
  | nil => exact KeptBytes.refl _ _
  | cons x xs ih => exact (KeptBytes.store m (stackAt c x.offset) x.bits).trans (ih _)

theorem run_append (c : Call) (xs ys : List StackStore) (m : KernelData) :
    run c (xs++ys) m=run c ys (run c xs m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem load {c m W} (stk : Stack c) (before : KeptBytes c.mem m W) (o n : Nat)
    (off : o<2296) (bound : o+n/8≤2296) (xs : List StackStore)
    (ok : ∀ x ∈ xs, valid x ∧ compatible o n x) :
    memLoad (run c xs m) (stackAt c o) n = value o n xs (memLoad m (stackAt c o) n) := by
  induction xs generalizing W m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨fits,divides,small⟩,sep⟩ := ok x (.head _)
    simp only [run,value]
    rw [ih (before.trans (KeptBytes.store m (stackAt c x.offset) x.bits))
      (fun y hy => ok y (.tail _ hy))]
    congr 1
    by_cases same : x.offset=o ∧ x.width=n
    · rw [ite_eq_left same]
      obtain ⟨rfl,rfl⟩ := same
      rw [BitVec.setWidth_eq]
      exact memLoad_memStore_kernel code m _ divides small x.bits (before.writable (stk.writeAt fits))
    · rw [ite_eq_right same]
      have dis := sep.resolve_left same
      exact memLoad_memStore_apart_kernel m x.bits (stk.readAt off bound).1
        ((AllInjective.of_space before.space stk.injective).apart (stk.readAt off bound).1 (stk.writeAt fits).1
          (by unfold NumDisjoint; dsimp only; rw [stk.offset off,stk.offset (by omega : x.offset<2296)]; omega))

theorem lowDword (m : KernelData) (p : BitVec 64) :
    (memLoad m p 64).extractLsb' 0 32=memLoad m p 32 := by
  simpa using extractLsb'_memLoad m p (n:=64) 0 32 (by decide) (by decide) (by decide)

end StackStore
end ProvableZdr.Llama2c.Qsort

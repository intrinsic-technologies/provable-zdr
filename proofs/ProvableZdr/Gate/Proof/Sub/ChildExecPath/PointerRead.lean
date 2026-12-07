import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ArgumentBuffer

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra

abbrev pointerLoop := privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers.loop
abbrev pointers := privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers

structure PointerWord (k : KernelData) (sp : AddressSpace) (a v : Nat) : Prop where
  buffer : KernelBuffer k sp a (leBytes 8 v)
  decode : littleEndian (leBytes 8 v) = v

private theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

theorem lifted_ok {α : Type} {op : SysM α} {c : Context} {x : α} (done_ : op.run c = .ok (x,c)) :
    ((liftM op : ExceptT Errno SysM α).run).run c = .ok (.ok x,c) := by
  change (do let (value,last) ← op.run c; pure (Except.ok value,last)) = _
  rw [done_]; rfl

set_option maxRecDepth 4096 in
private theorem PointerWord.unfold_loop {k sp a v} (w : PointerWord k sp a v) (c : Context)
    (kernel : c.kernel = k) (fuel : Nat) (rev : List Nat) :
    ((pointerLoop (fuel+1) a rev).run).run c =
      (if v = 0 then .ok (.ok rev,c)
       else if v ≥ 2^64 - Errno.MAX_ERRNO then .ok (.error Errno.EFAULT,c)
       else ((pointerLoop fuel (a+8) (v::rev)).run).run c) := by
  subst k
  have access : VM.AccessOk c.kernel .read a 8 := w.buffer.access
  have checked : (checkUserAccess .read a 8).run c = .ok ((),c) :=
    VM.checkUserAccess_run_of_ok c.kernel .read a 8 c.answers access c.events
  have space : getAddressSpace.run c = .ok (sp,c) := by simp [getAddressSpace,StateT.run_bind,StateT.run_get,w.buffer.space] <;> rfl
  have bound : AddressSpace.isUserRange a 8 = true := by
    have low : a+8 ≤ AddressSpace.userAddressLimit := w.buffer.bound
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]; omega
  have raw : sp.readBytes c.kernel.backing a 8 = some (leBytes 8 v) := w.buffer.readBytes
  have gets : (get : SysM Context).run c = .ok (c,c) := rfl
  let rest := ((pointerLoop fuel (a+8) (v::rev)).run).run c
  change _ = if v = 0 then .ok (.ok rev,c) else if v ≥ 2^64 - Errno.MAX_ERRNO then .ok (.error Errno.EFAULT,c) else rest
  unfold pointerLoop
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
      (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers.loop))))
  simp only [ExceptT.run_bind,StateT.run_bind,lifted_ok checked,lifted_ok space,lifted_ok gets,
    ok_bind,ite_true,bound,raw,w.decode,beq_iff_eq]
  by_cases zero : v = 0
  · simp only [ite_eq_left zero]; rfl
  · simp only [ite_eq_right zero]
    by_cases invalid : v ≥ 2^64 - Errno.MAX_ERRNO
    · simp only [ite_eq_left invalid]; rfl
    · simp only [ite_eq_right invalid]; rfl

/-- Read each eight-byte element in order and stop at the null word. Linux
returns the accumulated pointers in reverse order for its string-copy loop. -/
theorem read_pointer_vector {k sp} (c : Context) (kernel : c.kernel = k) (xs : List Nat) (a fuel : Nat)
    (rev : List Nat) (enough : xs.length < fuel)
    (words : ∀ j : Fin (xs.length+1), PointerWord k sp (a + 8*j.val) ((xs++[0])[j.val]'(by simpa using j.isLt)))
    (valid : ∀ v ∈ xs, v ≠ 0 ∧ v < 2^64 - Errno.MAX_ERRNO) :
    ((pointerLoop fuel a rev).run).run c = .ok (.ok (xs.reverse ++ rev),c) := by
  induction xs generalizing a fuel rev with
  | nil =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      have w : PointerWord k sp a 0 := by simpa using words 0
      simpa using w.unfold_loop c kernel n rev
  | cons v xs ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      have w : PointerWord k sp a v := by simpa using words 0
      have ok := valid v List.mem_cons_self
      rw [w.unfold_loop c kernel n rev,ite_eq_right ok.1,ite_eq_right (Nat.not_le.mpr ok.2)]
      have tail := ih (a+8) n (v::rev) (by simpa using enough) (by
        intro j
        let shifted : Fin ((v::xs).length+1) := ⟨j.val+1,by simpa using j.isLt⟩
        have word := words shifted
        simpa only [shifted,List.cons_append,List.getElem_cons_succ,Nat.mul_add,Nat.mul_one,
          Nat.add_assoc,Nat.add_comm 8] using word) (fun b hb => valid b (List.mem_cons_of_mem _ hb))
      simpa [List.reverse_cons,List.append_assoc] using tail

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

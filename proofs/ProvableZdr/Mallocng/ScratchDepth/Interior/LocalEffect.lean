import LinuxUserProofs.VM.TimerExpiry

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM

/-- Expiry updates the timer and its epoll notifications. Writes already
    evaluated at the native boundary commute with those updates, including
    writes through an alias of the current address space. -/
theorem applyWrites_expired (s : KernelState) (writes : List Write) (file : OpenFileId)
    (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    applyWrites {s with external := expiredKernel s.external file st dl tm} writes =
      {applyWrites s writes with external := expiredKernel (applyWrites s writes).external file st dl tm} := by
  induction writes generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons,applyWrites_cons,← ih]
    congr 1
    rcases w with @⟨n,dst,val⟩
    cases dst <;> first | rfl | (simp only [Write.apply,Operand.write,memStore_expiredKernel])

private theorem expiry_state (p : BitVec 64) (reads : List Reg) (args : Values Value reads.length)
    (k : KernelData) (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    Op.state p reads args (expiredKernel k file st dl tm) =
      {Op.state p reads args k with external := expiredKernel k file st dl tm} :=
  stateOf_replace_external ..

/-- The generated `exec` operation only needs expiry invariance of its native
    guard and its write list. No assumption on another block is involved. -/
theorem exec_local (cm : CodeMap) (p : BitVec 64) (pre : KernelState → Prop) (effect : KernelState → Effect)
    (reads : List Reg) (args : Values Value reads.length) (k : KernelData)
    (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState)
    (guard : ∀ s : KernelState, s.RIP = p →
      (Guard cm pre effect {s with external := expiredKernel s.external file st dl tm}
        (expiredKernel s.external file st dl tm) ↔ Guard cm pre effect s s.external))
    (writes : ∀ s : KernelState, (effect {s with external := expiredKernel s.external file st dl tm}).writes = (effect s).writes) :
    OpOn.eval cm (.exec p pre effect reads) args (expiredKernel k file st dl tm) =
      (OpOn.eval cm (.exec p pre effect reads) args k).map
        (fun result => (result.1,expiredKernel result.2 file st dl tm)) := by
  classical
  let s := Op.state p reads args k
  have store : s.external = k := stateOf_external ..
  have g := guard s (Op.state_RIP_kernel reads args k)
  have w := writes s
  have comm := applyWrites_expired s (effect s).writes file st dl tm
  rw [store] at g w comm
  simp only [OpOn.eval,expiry_state]
  change (if Guard cm pre effect {s with external := expiredKernel k file st dl tm} _ then _ else _) = _
  rw [propext g]
  simp only [show Op.state p reads args k = s from rfl]
  by_cases h : Guard cm pre effect s k
  · simp only [h,ite_true,Option.map_some]
    rw [w,comm]
  · simp only [h,ite_false,Option.map_none]

/-- An output determined by registers and the current process memory is
    insensitive to expiry even when its input register vector is symbolic. -/
theorem out_local (cm : CodeMap) (p : BitVec 64) (effect : KernelState → Effect) (part : EffectPart)
    (reads : List Reg) (args : Values Value reads.length) (k : KernelData)
    (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState)
    (same : ∀ s : KernelState, let s' := {s with external := expiredKernel s.external file st dl tm}
      part.value (effect s') s' = part.value (effect s) s) :
    OpOn.eval cm (.out p effect reads part) args (expiredKernel k file st dl tm) =
      (OpOn.eval cm (.out p effect reads part) args k).map
        (fun result => (result.1,expiredKernel result.2 file st dl tm)) := by
  have compatible := same (Op.state p reads args k)
  simp only [Op.state,stateOf_external] at compatible
  simp only [OpOn.eval,expiry_state,Option.map_some,Prod.mk.injEq,Option.some.injEq,and_true]
  exact compatible

/-- Reduce model preconditions to the current address space and registers. -/
macro "expiry_guard" : tactic => `(tactic|
  (intro s pc
   first
   | rfl
   | (apply and_congr
      · simp (disch := exact pc) only [forAllInputs_dataLoadPre, forAllInputs_dataStorePre,
            forAllInputs_dataRetPre, forAllInputs_dataRmwPre, forAllInputs_dataLockedRmwPre,
            forAllInputs_dataAlignedLoadPre, forAllInputs_dataAlignedStorePre,
            forAllInputs_dataMovsPre, forAllInputs_repStosStepPre, forAllInputs_repMovsStepPre, forAllInputs_rip]
        all_goals rfl
      · rfl)))

/-- Check each concrete operation against native guard, output and memory
    preservation. All reduction here takes place in the Lean kernel. -/
macro "block_locality" body:ident : tactic => `(tactic|
  (unfold $body
   simp only [ExpiryLocal,and_true]
   all_goals repeat' apply And.intro
   all_goals first
     | (intro args k v u ran; exact op_eval_backing _ _ _ _ _ _ ran)
     | (intros args k f st dl tm
        first
        | rfl
        | (apply out_local; intro s; rfl)
        | (apply exec_local
           · expiry_guard
           · intro s; rfl))))

end ProvableZdr.Mallocng.ScratchDepth.Interior

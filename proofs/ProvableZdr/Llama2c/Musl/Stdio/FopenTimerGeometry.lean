import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerSpec

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Transfer the accepted expiry history to the caller's entry, before its
    stack stores. Both descriptions refer to the same pending syscall. -/
def Context.withExpiredTimers (a : Context) (prior : KernelData) : Context :=
  {a with caller := {a.caller with mem := {a.caller.mem with
    openFiles := prior.openFiles, time := prior.time}}}

private abbrev resetTimers (m prior : KernelData) : KernelData :=
  {m with openFiles := prior.openFiles, time := prior.time}

private theorem byteTimers (m prior : KernelData) (a : BitVec 64) (v : UInt8) :
    X86.Machine.PhysicalMemory.write (resetTimers m prior) a v =
      resetTimers (X86.Machine.PhysicalMemory.write m a v) prior := by
  change Machine.Platform.writeByte _ _ _ = resetTimers (Machine.Platform.writeByte _ _ _) _
  unfold Machine.Platform.writeByte
  rw [show (resetTimers m prior).currentSpace? = m.currentSpace? from rfl]
  split <;> rfl

private theorem storeTimers (m prior : KernelData) (a : BitVec 64) {n} (v : BitVec n) :
    X86Proofs.memStore (resetTimers m prior) a v = resetTimers (X86Proofs.memStore m a v) prior := by
  unfold X86Proofs.memStore
  generalize List.range (n / 8) = xs
  induction xs generalizing m with
  | nil => rfl
  | cons i xs ih => simp only [List.foldl_cons,byteTimers]; exact ih _

private theorem savedTimers {n} (c d : Call) (sp : d.rsp = c.rsp)
    (xs : List (Fin (n+1) × BitVec 64)) (m prior : KernelData) :
    StackWords.save d xs {m with openFiles := prior.openFiles, time := prior.time} =
      {StackWords.save c xs m with openFiles := prior.openFiles, time := prior.time} := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    simp only [StackWords.save]
    rw [show StackWords.slot d x.1 = StackWords.slot c x.1 by unfold StackWords.slot; rw [sp]]
    rw [show X86Proofs.memStore _ _ _ = _ from storeTimers m prior (StackWords.slot c x.1) x.2]
    exact ih _

set_option maxRecDepth 8192 in
theorem TimerReply.geometry {a tid e raw m} (r : TimerReply a tid e raw m) :
    ∃ prior, TimersExpired (input a.caller) prior ∧
      Reply (a.withExpiredTimers prior) tid e raw m := by
  obtain ⟨prior,hist,phase⟩ := r.before
  have same := congrArg (fun k : KernelData => {k with openFiles := prior.openFiles, time := prior.time})
    (Mallocng.timers_rest hist)
  have prepared : input (a.withExpiredTimers prior).caller = prior := by
    calc
      _ = {input a.caller with openFiles := prior.openFiles, time := prior.time} :=
        savedTimers a.caller (a.withExpiredTimers prior).caller rfl
          (OpenEntry.requestSpills a.caller) a.caller.mem prior
      _ = prior := same.symm
  refine ⟨prior,hist,r.completed,?_,r.current,r.result⟩
  rw [prepared]
  exact phase

end ProvableZdr.Llama2c.Musl.Stdio.Fopen

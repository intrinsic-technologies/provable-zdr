import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenTemp

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls Musl.Fmt.Print

private theorem phaseTimer {k k' : KernelData} {t : Tid} (p : PhaseChanged k k' t) (nt : NoArmedTimer k) :
    NoArmedTimer k' := by
  obtain ⟨_,_,_,_,_,rfl⟩ := p; exact nt

private theorem storeTimer {k : KernelData} {a : BitVec 64} {n : Nat} (v : BitVec n) (nt : NoArmedTimer k) :
    NoArmedTimer (memStore k a v) := timerKept nt (KeptBytes.store k a v)

/-- Neither failed fopen arms a timer: an open denial changes only the task
    phase and memory, and the cleanup after a null FILE allocation only
    closes the new descriptor. -/
theorem failedOpenTimer {a : Fopen.Context} {tid o rs} (h : Fopen.Result a tid o rs) (null : word o.values 0=0)
    (nt : NoArmedTimer a.caller.mem) : NoArmedTimer o.store := by
  have start : NoArmedTimer (Fopen.input a.caller) :=
    timerKept nt (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem)
  have reply {e raw m} (r : Fopen.Reply a tid e raw m) : NoArmedTimer m := by
    have first := phaseTimer r.before start
    obtain ⟨k,ret,ph⟩ := r.result
    exact phaseTimer ph (Fopen.quiet ret first)
  cases h with
  | denied r _ _ _ _ frame _ _ => exact timerKept (reply r) frame
  | opened _ _ _ _ nz ret _ _ => exact (nz (ret.symm.trans null)).elim
  | @failed e m v inner mid ans event r saved child returned zero closed _ _ =>
    have atReply := reply r
    have atChild : NoArmedTimer inner.mem := by rw [child.mem]; exact storeTimer _ (storeTimer _ atReply)
    obtain ⟨_,_,_,w,mid',H',_,heap,_,same,_,fail|done_⟩ := returned
    · obtain ⟨_,_,store⟩ := fail
      have callTimer : NoArmedTimer (Fdopen.Context.heap (a.wrap inner) w).call.mem :=
        timerKept atChild (StackWords.save_kept _ _ _)
      have afterHeap := Fdopen.quietAfterHeap heap callTimer
      rw [← store] at afterHeap
      have nk : NoKvm mid.store := store ▸ heap.sys.ready.kvm
      have before := phaseTimer closed.before afterHeap
      obtain ⟨args,k,_,eff,back⟩ := closed.effect
      have count := eff.armedCount (closed.before.noKvm nk)
      rw [armedCount_eq_zero before] at count
      exact phaseTimer back (noArmedTimer_of_armedCount (Nat.eq_zero_of_le_zero count))
    · exact (done_.2.2.1.rep.nonnull zero).elim

end ProvableZdr.Llama2c.BuildTokenizer.Build

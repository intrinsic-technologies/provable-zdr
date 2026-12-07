import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteFrame
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.MTruncate.Gone

/-! The measured WEIGHTS CALL lies outside the child window. Until the pending
write returns, its wrapper row excludes the saved context of a fork. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Census.Prov Contracts.Reply Sub.Kept

private def writeWrapper : Row where
  anchors := [Span.at 0x4031e9]
  live := [⟨0x400160,0x400170,[0x4031e9]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wrapper_ok : writeWrapper.closed = true := by kept_closed writeWrapper

private theorem fork_saved {e : Edge} {c : Call} (call : e.call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 57) (mi : MachineInv e.before) :
    ∃ ctx, Here e.before ctx ∧ ctx.RIP.toNat = 0x400214 := by
  suffices saved : ∃ task en, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase en ∧
      (Engine.syscallNumber en.context).toNat = 57 by
    obtain ⟨t,en,got,carries,num⟩ := saved
    have row := Phase.saved_row mi got carries
    have unique : ∀ row ∈ Coverage.syscallRows, row.2 = 57 → row.1 = 0x400214 := by decide +kernel
    exact ⟨_,.inr ⟨t,en,got,carries,rfl⟩,unique _ row num⟩
  rcases Contracts.Attempt.call_cases call with ⟨a,d,_⟩ | ⟨a,d⟩
  · obtain ⟨ref,_,num,_⟩ := Contracts.Attempt.call_reply d call
    obtain ⟨_,got,ph⟩ := pendingSyscall_lookup ref
    exact ⟨ref.task,ref.entry,pid ▸ got,.inl ph,num.symm.trans nr⟩
  · obtain ⟨_,t,en,wait,got,ph,num,_⟩ := Contracts.Attempt.call_resume d call
    exact ⟨t,en,pid ▸ got,.inr (.inl ⟨wait,ph⟩),num.symm.trans nr⟩

/-- PID 1 has no child while an inode-7 write awaits its reply. -/
theorem pending_no_child {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 1)
    {f : OpenFile} (fd : descriptorFile? s pid1 ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some f)
    (target : f.target = .file 7) : outstandingChild h = none := by
  obtain ⟨fr,head,_,site,_⟩ := weights_write_frame inv src call nr fd target
  obtain ⟨_,got,ph⟩ := pendingSyscall_lookup call
  let ctx := Pid1Prov.savedIssueContext call.entry
  have ret := measured_write_return src.machine.pid1Ctx ⟨call.task,got,.inl ph⟩ (by rw [nr]; rfl)
  have ip : ctx.RIP.toNat = 0x40016e := by
    change (call.entry.returnPoint.rip - 2).toNat = _
    rw [ret]; rfl
  have on : ∃ p ∈ writeWrapper.live, onSpan h ctx p := by
    obtain ⟨rest,stack⟩ := List.head?_eq_some_iff.mp head
    refine ⟨⟨0x400160,0x400170,[0x4031e9]⟩,by decide,ip ▸ (by decide : 0x400160 ≤ 0x40016e),
      ip ▸ (by decide : 0x40016e ≤ 0x400170),?_⟩
    simp [callSites,stack,site]
  obtain ⟨pre,e,v,tail,i,split,p,dec,sel,anchor,_,_,stay,_⟩ := Row.holds_regs_src writeWrapper
    wrapper_ok (by simp [writeWrapper]) rfl (by simp [writeWrapper]) inv src _ (.inr ⟨_,_,got,.inl ph,rfl⟩) on
  rcases anchor with ⟨_,a,mem,lo,hi,_⟩ | ⟨a,mem,_⟩
  · cases List.mem_singleton.mp mem
    have pos : e.before.RIP.toNat = 0x4031e9 := Nat.le_antisymm hi lo
    have noChild : outstandingChild pre = none := by
      cases child : outstandingChild pre with
      | none => rfl
      | some tid =>
        have win := p.endpoint.refined.lifetime.parent _ child sel.1 sel.2
        exact absurd (pos ▸ win) (by decide : ¬ChildWindow 0x4031e9)
    have safe : ∀ x ∈ e :: tail, ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 →
        c.result = some n → False := by
      intro x xmem c n seen who fork _
      rcases List.mem_cons.mp xmem with rfl | later
      · simp [Edge.call,dec] at seen
      · obtain ⟨bef,aft,cut⟩ := List.append_of_mem later
        have inH : x ∈ h := by simp [split,cut]
        obtain ⟨g,here,pc⟩ := fork_saved seen who fork (src.prefixMachine x inH)
        have reached : ReleasePC.reached g.RIP.toNat = true := by rw [pc]; decide +kernel
        obtain ⟨span,m,low,high,_⟩ := stay bef x aft cut g here reached
        simp only [writeWrapper,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl | rfl <;> rw [pc] at low high <;> contradiction
    rw [split,outstandingChild,List.foldl_append]
    change (e :: tail).foldl childAfter (outstandingChild pre) = none
    rw [noChild]
    exact (Sub.MTruncate.fold_noFork _ _ safe).elim id id
  · simp [writeWrapper] at mem

end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile

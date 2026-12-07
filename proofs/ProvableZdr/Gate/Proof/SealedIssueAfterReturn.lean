import ProvableZdr.Gate.Proof.SealedRestoreRows
import ProvableZdr.Gate.Proof.SealedCryptoReturn

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire CallSetup

/-- The instruction of a sealed-site syscall. For the release sleep, the
saved return frame also identifies the exact gate_main caller. -/
def SealedIssueAt (reply : Bool) (h : List Edge) (s : KernelState) : Prop :=
  s.RIP = 0x40016e ∨ (reply = true ∧ s.RIP = 0x400349 ∧
    ∃ f tail, callStack h = f :: tail ∧ f.continuation = 0x400f5b)

theorem SealedIssueAt.position {reply h s} (issue : SealedIssueAt reply h s) :
    s.RIP = 0x40016e ∨ (reply = true ∧ s.RIP = 0x400349) :=
  issue.imp id (fun rest => ⟨rest.1,rest.2.1⟩)

private def afterSeal (reply : Bool) (frames : List CallFrame) (pc : BitVec 64) : Prop :=
  SealRestoreLocation reply frames pc ∨ SealedTailLocation reply frames pc

private theorem after_seal_step (reply : Bool) (returns : PublicReturnFrames)
    (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn)
    {h s w i u es} (inv : Invariant installed h s w) (old : SiteControl (afterSeal reply) h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es) (clear : enterSite u = none) :
    SiteControl (afterSeal reply) (h ++ [⟨s,.run i,u,es⟩]) u := by
  rcases old _ (.inl ⟨sel,rfl⟩) with restore | tail
  · obtain ⟨next,stay | main | cleanup | aes⟩ := sealed_restore_step reply live aligned inv sel restore step
    · exact site_control_selected (allowed := afterSeal reply) next (.inl stay)
    · apply site_control_selected (allowed := afterSeal reply) next
      apply Or.inr ∘ Or.inr ∘ Or.inl
      rw [main]; cases reply <;> decide +kernel
    · simp [enterSite,next.1,next.2,cleanup,ReleasePC.failHeaders] at clear
    · simp [enterSite,next.1,next.2,aes,ReleasePC.failHeaders] at clear
  · exact fun ctx src => .inr (sealed_tail_step reply returns live aligned inv sel tail step clear ctx src)

/-- At a measured syscall, the restore code itself has already finished;
the only live calls are write and REP's deadline sleep. -/
private theorem seal_after_return_issue (reply : Bool) {h s} (control : SiteControl (afterSeal reply) h s)
    (sel : Control.selected s) (sys : s.RIP ∈ syscallPCs) :
    SealedIssueAt reply h s := by
  have listed : s.RIP.toNat ∈ syscallPCs.map BitVec.toNat := List.mem_map.mpr ⟨_,sys,rfl⟩
  rcases control _ (.inl ⟨sel,rfl⟩) with restore | shared | main | ⟨wire,_⟩ | ⟨rfl,sleep,frame⟩
  · exact (seal_restore_no_syscall reply restore sys).elim
  · refine .inl (fail_region_issue (h := h) (site_control_selected (allowed := FailLocation) sel shared) sel sys)
  · have none : ∀ p ∈ syscallPCs.map BitVec.toNat, p ∉ sealedMainPCs reply := by cases reply <;> decide +kernel
    exact (none _ listed main).elim
  · have only : ∀ p ∈ syscallPCs.map BitVec.toNat,
        (p ∈ writePrelude.sites.map BitVec.toNat ∨ p = writePrelude.issue.toNat ∨ p = 0x400170) → p = 0x40016e := by
      decide +kernel
    apply Or.inl ∘ BitVec.toNat_inj.mp
    apply only _ listed
    rcases wire with before | issue | done
    · exact .inl (List.mem_map.mpr ⟨_,before,rfl⟩)
    · exact .inr (.inl (congrArg BitVec.toNat issue))
    · exact .inr (.inr (congrArg BitVec.toNat done))
  · have only : ∀ p ∈ syscallPCs.map BitVec.toNat, p ∈ Census.F400330.entries.map (fun row => row.1.toNat) →
        p = 0x400349 := by decide +kernel
    exact .inr ⟨rfl,BitVec.toNat_inj.mp (only _ listed sleep),frame⟩

/-- After the actual AES call at either marker, follow the measured return,
restore the outer dispatcher frames, and classify the first later issued
syscall before the next site marker. -/
theorem sealed_issue_after_aes_frame (reply : Bool) (machine : Receive.ReachedMachineInv)
    (returns : PublicReturnFrames) (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn)
    {pre s i entered events body last w}
    (inv : Invariant installed (pre ++ (⟨s,.run i,entered,events⟩ : Edge) :: body) last w)
    (atCall : s.RIP = if reply then 0x40659f else 0x401319) (sel : Control.selected s)
    (frames : (if reply then [0x403af8,0x400025,0x400ecf] else [0x400025,0x400e4a]) <+:
      (callStack pre).map (fun f => f.continuation.toNat))
    (clear : ∀ e ∈ body, enterSite e.after = none)
    (endSel : Control.selected last) (sys : last.RIP ∈ syscallPCs) :
    SealedIssueAt reply (pre ++ (⟨s,.run i,entered,events⟩ : Edge) :: body) last := by
  have marked : ∀ p ∈ syscallPCs.map BitVec.toNat, ReleasePC.reached p = true := by decide +kernel
  obtain ⟨mid,j,cpu,u,tail,rfl,pc,restored,alone,path⟩ :=
    sealed_crypto_return reply inv atCall sel endSel (marked _ (List.mem_map.mpr ⟨_,sys,rfl⟩))
  let reachedPrefix :=  (pre ++ (⟨s,.run i,entered,events⟩ : Edge) :: mid) ++ [⟨cpu,.run j,u,[]⟩]
  have entry : SiteControl (afterSeal reply) reachedPrefix u := by
    apply site_control_selected (allowed := afterSeal reply) (Receive.selected_of_solo alone)
    left
    unfold reachedPrefix
    rw [pc,restored]
    exact seal_restore_entry reply frames
  have tailInv : Invariant installed (reachedPrefix ++ tail) last w := by simpa [reachedPrefix,List.append_assoc] using inv
  suffices result : SealedIssueAt reply (reachedPrefix ++ tail) last by simpa [reachedPrefix,List.append_assoc] using result
  apply seal_after_return_issue reply (h := reachedPrefix ++ tail) _ endSel sys
  exact site_control_along machine (fun src old chosen ran next =>
    after_seal_step reply returns live aligned src old chosen ran next)
    tailInv path entry (fun e m => clear e (List.mem_append_right _ (List.mem_cons_of_mem _ m)))

/-- Starting at gate_main's successful launch return or READY's record
return already puts the saved context directly in the checked main tail. -/
theorem sealed_issue_from_main_frame (reply : Bool) (machine : Receive.ReachedMachineInv)
    (returns : PublicReturnFrames) (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn)
    {pre s body last w} (inv : Invariant installed (pre ++ body) last w) (path : DispatcherPath s body last)
    (sel : Control.selected s) (main : s.RIP = if reply then 0x400ecf else 0x400e4a)
    (clear : ∀ e ∈ body, enterSite e.after = none) (endSel : Control.selected last) (sys : last.RIP ∈ syscallPCs) :
    SealedIssueAt reply (pre ++ body) last := by
  apply seal_after_return_issue reply (h := pre ++ body) _ endSel sys
  apply site_control_along machine (fun src old chosen ran next =>
    after_seal_step reply returns live aligned src old chosen ran next) inv path _ clear
  apply site_control_selected (allowed := afterSeal reply) sel
  apply Or.inr ∘ Or.inr ∘ Or.inl
  rw [main]; cases reply <;> decide +kernel

end ProvableZdr.Gate.Proof

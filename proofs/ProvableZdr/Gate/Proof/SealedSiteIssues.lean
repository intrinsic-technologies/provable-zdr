import ProvableZdr.Gate.Proof.ReadyPreludeHistory
import ProvableZdr.Gate.Proof.SealedIssueAfterReturn
import ProvableZdr.Gate.Proof.ReceiveReqOrigin
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Contracts.Wire

private def sealedMarkers (reply : Bool) : List Nat :=
  if reply then [0x403af3,0x40659f,0x400ecf] else [0x400e30,0x401319]

private theorem sealed_marker (reply : Bool) {s : KernelState}
    (mark : enterSite s = some (if reply then .reply else .ready)) :
    Control.selected s ∧ s.RIP.toNat ∈ sealedMarkers reply := by
  have current : s.external.current = some pid1 := by
    apply Classical.byContradiction; intro no
    simp [enterSite,no] at mark
  have user : (s.external.task? pid1).any (fun t => t.phase.isUser) = true := by
    apply Classical.byContradiction; intro no
    simp [enterSite,no,current] at mark
  refine ⟨⟨current,user⟩,?_⟩
  simp only [enterSite,current,user,beq_self_eq_true,bne,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,ite_false] at mark
  generalize eq : s.RIP.toNat = n at mark ⊢
  cases reply <;> simp only [Bool.false_eq_true,ite_false,ite_true] at mark
  all_goals repeat first | contradiction | (solve | decide +kernel) | split at mark

private theorem clear_after {s edges t} (path : DispatcherPath s edges t)
    (clear : ∀ e ∈ edges, enterSite e.before = none) (last : enterSite t = none) :
    ∀ e ∈ edges, enterSite e.after = none := by
  induction path with
  | nil => simp
  | @cons a d b es tail t _ _ rest ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | later
    · change enterSite b = none
      cases rest with
      | nil => exact last
      | cons => exact clear _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact ih (fun x m => clear x (List.mem_cons_of_mem _ m)) last _ later

private theorem head_after_clear {s edges t} (path : DispatcherPath s edges t)
    (clear : ∀ e ∈ edges, enterSite e.before = none) (last : enterSite t = none) :
    enterSite s = none := by
  cases path with
  | nil => exact last
  | cons => exact clear _ List.mem_cons_self

/-- The outer continuations at the two AES markers in the reached history. -/
def SealCallerFramesAt (reply : Bool) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    s.RIP = (if reply then 0x40659f else 0x401319) →
    (if reply then [0x403af8,0x400025,0x400ecf] else [0x400025,0x400e4a]) <+:
      (callStack h).map (fun f => f.continuation.toNat)

def SealCallerFrames : Prop := ∀ reply, SealCallerFramesAt reply

/-- A selected SYSCALL owned by READY or REP comes from its last actual
marker. READY's main marker and REP's length check require another marker
before a syscall. At the AES markers the call returns through its dispatcher. -/
theorem sealed_site_issue_frame (reply : Bool) (machine : Receive.ReachedMachineInv) (kept : Receive.Pid1VisibleKept)
    (returns : PublicReturnFrames) (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn)
    (frames : SealCallerFramesAt reply) {h s w} (inv : Invariant installed h s w)
    (owner : siteAt h s = (if reply then .reply else .ready)) (sel : Control.selected s) (sys : s.RIP ∈ syscallPCs) :
    SealedIssueAt reply h s := by
  have disjoint : ∀ p ∈ sealedMarkers reply, p ∉ syscallPCs.map BitVec.toNat := by cases reply <;> decide +kernel
  have last : enterSite s = none := by
    cases found : enterSite s with
    | none => rfl
    | some tag =>
      have same : tag = (if reply then .reply else .ready) := by simpa [siteAt,found] using owner
      obtain ⟨_,pc⟩ := sealed_marker reply (found.trans (congrArg some same))
      exact (disjoint _ pc (List.mem_map.mpr ⟨_,sys,rfl⟩)).elim
  obtain ⟨pre,e,tail,rfl,mark,clear⟩ :=
    (privconst% ProvableZdr.Gate.Proof.ReceiveReqOrigin ProvableZdr.Gate.Proof.Receive.last_record)
      (target := if reply then .reply else .ready) (by cases reply <;> decide) h (by simpa [siteAt,last] using owner)
  obtain ⟨v,a⟩ := inv.prefix pre.length e (by simp)
  have src : Invariant installed pre e.before v := by simpa using a
  obtain ⟨step,rest⟩ := last_segment (e := e) inv.reached
  obtain ⟨active,pc⟩ := sealed_marker reply mark
  have path : DispatcherPath e.before (e :: tail) s := by cases e; exact .cons step (fun _ => trivial) rest
  have clearTail := clear_after rest clear last
  have clearHead := head_after_clear rest clear last
  have noMark : ∀ a ∈ e :: tail, enterSite a.after = none := fun a mem =>
    (List.mem_cons.mp mem).elim (fun eq => eq ▸ clearHead) (clearTail a)
  by_cases aes : e.before.RIP = (if reply then 0x40659f else 0x401319)
  · obtain ⟨k,ran⟩ : ∃ k, e.decision = .run k := by
      apply Classical.byContradiction; intro absent
      have outside : ¬ ChildWindow e.before.RIP.toNat := by rw [aes]; cases reply <;> decide
      have solo := dispatcher_solo src.endpoint active outside
      rcases solo.interleaving (fun _ _ => False) (fun k eq _ => absent ⟨k,eq⟩) step with same | impossible
      · obtain ⟨_,found,phase⟩ := (same.solo solo).user
        have next : Control.selected e.after := ⟨(same.solo solo).current,by simp [found,phase,Task.Phase.isUser]⟩
        have atAES : e.after.RIP = (if reply then 0x40659f else 0x401319) :=
          ((congrArg (fun c : KernelState => c.RIP) same.cpu).trans rfl).trans aes
        cases reply <;> simp [enterSite,next.1,next.2,atAES,ReleasePC.failHeaders] at clearHead
      · contradiction
    cases e with
    | mk a d b log =>
      change d = .run k at ran
      subst d
      exact sealed_issue_after_aes_frame reply machine returns live aligned inv aes active (frames src active aes) clearTail sel sys
  cases reply
  · have start : e.before.RIP = 0x400e30 := by
      simp only [sealedMarkers,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at pc
      exact BitVec.toNat_inj.mp (pc.resolve_right (fun eq => aes (BitVec.toNat_inj.mp eq)))
    obtain ⟨mid,b,i,u,es,after,cut,on,atAES,_⟩ := ready_aes_before_issue machine kept inv path active start sel sys
    cases mid with
    | nil =>
      have same := List.cons.inj cut
      have eq : e.before = b := congrArg Edge.before same.1
      exact (aes ((congrArg (fun c : KernelState => c.RIP) eq).trans atAES)).elim
    | cons x xs =>
      obtain ⟨_,tailEq⟩ := List.cons.inj cut
      have no := clear (Edge.mk b (.run i) u es) (by rw [tailEq]; simp)
      simp [enterSite,on.1,on.2,atAES,ReleasePC.failHeaders] at no
  · simp only [sealedMarkers,ite_true,List.mem_cons,List.not_mem_nil,or_false] at pc
    rcases pc with prep | crypto | main
    · exact (reply_seal_before_syscall machine live aligned inv path active (BitVec.toNat_inj.mp prep) noMark sel sys).elim
    · exact (aes (BitVec.toNat_inj.mp crypto)).elim
    · exact sealed_issue_from_main_frame true machine returns live aligned inv path active (BitVec.toNat_inj.mp main) noMark sel sys

theorem sealed_site_issue_at (reply : Bool) (machine : Receive.ReachedMachineInv) (kept : Receive.Pid1VisibleKept)
    (returns : PublicReturnFrames) (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn)
    (frames : SealCallerFramesAt reply) {h s w} (inv : Invariant installed h s w)
    (owner : siteAt h s = (if reply then .reply else .ready)) (sel : Control.selected s) (sys : s.RIP ∈ syscallPCs) :
    s.RIP = 0x40016e ∨ (reply = true ∧ s.RIP = 0x400349) :=
  (sealed_site_issue_frame reply machine kept returns live aligned frames inv owner sel sys).position

theorem sealed_site_issue (reply : Bool) (machine : Receive.ReachedMachineInv) (kept : Receive.Pid1VisibleKept)
    (returns : PublicReturnFrames) (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn)
    (frames : SealCallerFrames) {h s w} (inv : Invariant installed h s w)
    (owner : siteAt h s = (if reply then .reply else .ready)) (sel : Control.selected s) (sys : s.RIP ∈ syscallPCs) :
    s.RIP = 0x40016e ∨ (reply = true ∧ s.RIP = 0x400349) :=
  sealed_site_issue_at reply machine kept returns live aligned (frames reply) inv owner sel sys

end ProvableZdr.Gate.Proof

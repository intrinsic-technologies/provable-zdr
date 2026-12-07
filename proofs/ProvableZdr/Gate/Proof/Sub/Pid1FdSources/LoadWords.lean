import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateStore
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InitWords
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.TerminalWipe
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRows

/-! # PID 1's descriptor words before model creation -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The session initialization has executed its ACTIVE store. -/
def Activated (h : List Edge) : Prop :=
  ∃ e ∈ h, (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧ e.before.RIP = 0x400b56

theorem activated_on_arm {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (site : ∃ p ∈ Sub.MTruncate.armPath.live, onSpan h ctx p) : Activated h := by
  obtain ⟨pre,e,_,tail,i,cut,_,dec,on,anch,_⟩ :=
    Row.holds_of_regs _ Sub.MTruncate.armPath_closed (by simp [Sub.MTruncate.armPath]) rfl
      (by simp [Sub.MTruncate.armPath]) inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp))
      ctx here site
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,never,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨e,cut ▸ List.mem_append_right _ List.mem_cons_self,⟨i,dec⟩,on,BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)⟩
  · cases never

private theorem disjoint_phases (p : Phase) : Files.PostLaunch p → ¬ Receive.Fam p := by
  induction p <;> simp_all [Files.PostLaunch,Receive.Fam]

private theorem no_pipe_reply {h s w ans u es} (after : Invariant installed (h ++ [⟨s,.reply ans,u,es⟩]) u w)
    (fam : Receive.Fam (monAt installed (h ++ [⟨s,.reply ans,u,es⟩])).session.phase)
    (ref : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some ref)
    (nr : Engine.syscallNumber ref.entry.context = 293) : False := by
  let e : Edge := ⟨s,.reply ans,u,es⟩
  obtain ⟨c,seen,pid,num⟩ : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 293 := by simp [e,Edge.call,ref.selected,pending,nr]
  have late := Files.observed_attempt_call_post installed (monAt installed h) e
    (Contracts.Attempt.monitor_inv installed (history h)) seen pid (.inr (.inl num))
    (by simpa [e,monAt,history,monitor,List.foldl_append] using after.endpoint.monitor)
  exact disjoint_phases _ (by simpa [e,Files.PostLaunchMonitor,monAt,history,monitor,List.foldl_append] using late) fam

private def FdSentinels (s : KernelState) : Prop := ∀ a, sessionFdByte a → Control.gateByte s a = some 255

/-- Once the session is initialized, the fd words keep their sentinel throughout
the pre-create phases. The thirteen clears can only restore it, the model store
requires a successful create, and the monitor excludes pipe allocation. -/
theorem load_fd_sentinels_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (init : Activated h)
    (before : ¬ Sub.MTruncate.Wiped h) (fam : Receive.Fam (monAt installed h).session.phase) :
    ∀ a, sessionFdByte a → Control.gateByte s a = some 255 := by
  let X := fun h s => ∀ (w : Cursor), Invariant installed h s w → Activated h → ¬ Sub.MTruncate.Wiped h →
    Receive.Fam (monAt installed h).session.phase → FdSentinels s
  suffices all : X h s from all w inv init before fam
  refine @SourceFacts.carried X ?_ ?_ h s w inv src
  · rintro b s _ _ w _ ⟨e,mem,_⟩
    cases mem
  · intro h s w d u es prior old prev run w' after init nowipe family a addr
    let e : Edge := ⟨s,d,u,es⟩
    have preFam := (ModelOpen.creating_prefix h [e] family).1
    have preWipe : ¬ Sub.MTruncate.Wiped h := fun old => nowipe (old.mono [e])
    have lower : 0x408000 ≤ a := by rcases addr with h | h <;> omega
    have upper : a < 0x554728 := by rcases addr with h | h <;> omega
    by_cases activating : (∃ i, d = .run i) ∧ Control.selected s ∧ s.RIP = 0x400b56
    · obtain ⟨⟨i,rfl⟩,on,pc⟩ := activating
      have away : ¬ (WriteCensus.WriteKind.const 0x44e001 1).MayWrite s a := by
        rintro ⟨j,lt,rfl⟩
        obtain rfl : j = 0 := by omega
        rcases addr with h | h <;> revert h <;> decide
      rw [(WriteCensus.W400980P0.write400b56 prior on pc run).1 a away]
      exact init_fd_bytes prior old on (congrArg BitVec.toNat pc) a addr
    have previous : Activated h := by
      obtain ⟨x,mem,act⟩ := init
      rcases List.mem_append.mp mem with earlier | last
      · exact ⟨x,earlier,act⟩
      · obtain rfl := List.mem_singleton.mp last
        exact (activating act).elim
    have priorByte := prev w prior previous preWipe preFam a addr
    by_cases writing : ∃ i, d = .run i ∧ Control.selected s ∧ s.RIP ∈ bssFdWriterPCs
    · obtain ⟨i,rfl,on,writer⟩ := writing
      have srcPC : s.RIP ≠ 0x400ff3 := by
        intro pc
        obtain ⟨_,_,x,mem,c,seen,pid,nr,flags,res⟩ := ModelOpen.create_store_of_agreement agree prior old on pc
        exact ModelOpen.no_create_in_load prior old preFam mem seen pid nr flags res (by decide)
      have wipePC : s.RIP ≠ 0x4000a7 := fun pc => nowipe
        ⟨_,List.mem_append_right _ List.mem_cons_self,⟨i,rfl⟩,on,pc⟩
      have initPC : s.RIP ≠ 0x400b56 := fun pc => activating ⟨⟨i,rfl⟩,on,pc⟩
      have cover : ∀ p ∈ bssFdWriterPCs, p ≠ 0x4000a7 → p ≠ 0x400ff3 → p ≠ 0x400b56 →
          p ∈ descriptorClears.map Prod.fst := by decide +kernel
      obtain ⟨⟨p,k⟩,clear,eq⟩ := List.mem_map.mp (cover _ writer wipePC srcPC initPC)
      change p = s.RIP at eq
      rw [eq] at clear
      have notSys : s.RIP ∉ syscallPCs := of_decide_eq_true (List.all_eq_true.mp
        (show bssFdWriterPCs.all (fun p => decide (p ∉ syscallPCs)) = true from by decide +kernel) _ writer)
      have selected : Control.selected u := by
        rcases pid1_run_row_or_syscall prior on run with row | ⟨_,_,_,_,issued⟩
        · exact ⟨row.current.trans on.1,row.task ▸ on.2⟩
        · exact (notSys issued.site).elim
      obtain ⟨filled,unchanged⟩ := descriptor_clear prior on clear run after.endpoint.refined.machine selected a lower upper
      by_cases hit : k.MayWrite s a
      · exact filled hit
      · exact (unchanged hit).trans priorByte
    · refine (bss prior old run (fun i eq on pc => writing ⟨i,eq,on,pc⟩) ?_ a (Or.inr addr)).trans priorByte
      rintro ans ref rfl pending nr
      exact no_pipe_reply after family ref pending nr

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources

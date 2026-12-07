import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActiveByte
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor

/-! # The model descriptor is free of regular files on both cleanup opens -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

/-- Both the initial truncate and the retry trace back to the inactive branch
or the clear. A failed truncate can run the sleep loop repeatedly. -/
private def cleanupOpens : Row where
  anchors := [Span.at 0x40060e,Span.at 0x4006e8]
  live := [⟨0x4006f2,0x4008d1,[]⟩,⟨0x4008e6,0x4008f0,[]⟩,
    ⟨0x400900,0x40090e,[]⟩,⟨0x400920,0x400970,[]⟩,
    ⟨0x400220,0x400234,[0x4006f7]⟩,⟨0x4003d0,0x4003e8,[0x4008c9]⟩,
    ⟨0x4003d0,0x4003e8,[0x400900]⟩,⟨0x400330,0x40034b,[0x400951]⟩]

private theorem closed : cleanupOpens.closed = true := by kept_closed cleanupOpens
private abbrev spans := cleanupOpens.live ++ cleanupOpens.anchors

private theorem active_fall (bss : BssFdStepSrc) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x40060e) (run : Engine.step P s (.run i) = .next u es)
    (act : Activated h) : Control.selected u ∧ u.RIP = 0x400614 := by
  obtain ⟨pre,e,tail,j,cut,ran,sel,ip,shown,idle⟩ := setter_own (Q := [0x400607]) inv src on
    (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)
  have cmpPc : e.before.RIP = 0x400607 := BitVec.eq_of_toNat_eq (List.mem_singleton.mp ip)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  have cmpRun := ran ▸ step_at inv cut
  have priorAct : Activated pre := by
    obtain ⟨x,mem,⟨k,dx⟩,selx,loc⟩ := act
    rw [cut,List.mem_append] at mem
    rcases mem with early | more
    · exact ⟨x,early,⟨k,dx⟩,selx,loc⟩
    · rcases List.mem_cons.mp more with rfl | later
      · exact absurd (cmpPc.symm.trans loc) (by decide)
      · exact ((idle x later).2 ⟨k,dx,selx⟩).elim
  have one := active_after_activation bss prior old priorAct (before_wipe prior old sel (by rw [cmpPc]; decide))
  have m := prior.endpoint.refined.machine
  have byte : Control.gateByte e.before 0x44e001 = some (storedByte (memLoad e.before.external 0x44e001 8) 0) :=
    Receive.weights_bss_word_byte m sel 0x44e001 (memLoad e.before.external 0x44e001 8) rfl 0
      (by decide) (by decide) (by decide)
  have word : memLoad e.before.external 0x44e001 8 = 1 := by
    apply storedByte_injective (by decide)
    intro j hj
    obtain rfl : j = 0 := by omega
    exact (Option.some.inj (byte.symm.trans one)).trans (by decide)
  have eff := (F4005f0.row400607.step m sel cmpPc cmpRun).1
  have next := Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff)
  have cap := Option.some.inj ((Control.activeContext next.1 next.2).symm.trans shown)
  have flags : e.after.RFLAGS = s.RFLAGS := congrArg ThreadContext.RFLAGS cap
  have z : (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF = (cmpSpec (memLoad e.before.external 0x44e001 8) 1).ZF :=
    eff.flags.2.2.2.1
  rw [flags,word] at z
  have off : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
    change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true at z
    simp [condHolds,z]
  obtain ⟨_,ext,_,dest⟩ := Receive.jumpForm_step_exact (.jcc32 5 0x2b5) inv.endpoint.refined.machine on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run
  refine ⟨Receive.selected_of_tables on (by unfold CryptoBridge.KernelTables; rw [ext]),?_⟩
  change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 6) at dest
  rw [off,pc] at dest
  exact dest

private def AfterClear (h : List Edge) (s : KernelState) : Prop := Activated h → ModelBytes s 0xffffffff

theorem cleanup_word (bss : BssFdStepSrc) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x4008c9 ∨ s.RIP.toNat = 0x400900) :
    Activated h → ModelBytes s 0xffffffff := by
  have live : ∃ p ∈ cleanupOpens.live, onSpan h (ThreadContext.capture s) p := by
    rcases pc with p | p
    · exact ⟨⟨0x4006f2,0x4008d1,[]⟩,by decide,by change 0x4006f2 ≤ s.RIP.toNat; omega,
        by change s.RIP.toNat ≤ 0x4008d1; omega,List.nil_prefix⟩
    · exact ⟨⟨0x400900,0x40090e,[]⟩,by decide,by change 0x400900 ≤ s.RIP.toNat; omega,
        by change s.RIP.toNat ≤ 0x40090e; omega,List.nil_prefix⟩
  obtain ⟨pre,e,_,rest,i,cut,prior,ran,sel,anchor,_,_,stay,fresh⟩ :=
    Row.holds_of_regs _ closed (by simp [cleanupOpens]) rfl (by simp [cleanupOpens])
      inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) _ (here_capture on) live
  have start : AfterClear (pre ++ [e]) e.after := by
    have old := src_at src cut
    have step := ran ▸ step_at inv cut
    obtain ⟨_,after⟩ := Cleanup.archived_edge_successor (pre := pre) (e := e) (tail := rest) (cut ▸ inv)
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · simp only [cleanupOpens,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · have loc : e.before.RIP = 0x40060e := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
        rintro ⟨a,mem,act⟩
        rcases List.mem_append.mp mem with before | last
        · obtain ⟨next,dest⟩ := active_fall bss prior old sel loc step ⟨a,before,act⟩
          obtain ⟨g,p,member,pos⟩ := anchor_after inv (here_capture on) live cut stay next (by rw [dest]; decide +kernel)
          have miss : ∀ p ∈ spans, p.has 0x400614 = false := by decide +kernel
          have hit := has_of_on pos
          change p.has e.after.RIP.toNat = true at hit
          rw [dest] at hit
          change p.has 0x400614 = true at hit
          rw [miss p member] at hit
          contradiction
        · obtain rfl := List.mem_singleton.mp last
          exact absurd (loc.symm.trans act.2.2) (by decide)
      · have loc : e.before.RIP = 0x4006e8 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
        exact fun _ => (model_clear bss prior old sel step (.inl loc) after.endpoint.refined.machine).1
    · cases bad
  refine after_anchor (C := AfterClear) inv cut start ?_
  intro pr x tail split prev act
  have cut' : h = (pre ++ e :: pr) ++ x :: tail := by rw [cut,split]; simp
  obtain ⟨_,ix⟩ := inv_at inv cut'
  have sx := src_at src cut'
  obtain ⟨_,after⟩ := Cleanup.archived_edge_successor (pre := pre ++ e :: pr) (e := x) (tail := tail) (cut' ▸ inv)
  have miss (j : StepInputs) (dx : x.decision = .run j) (selected : Control.selected x.before)
      (pc : Nat) (bad : pc ∈ [0x4000a7,0x4006e8,0x400b20,0x400b56,0x400ff3,0x40329e]) :
      x.before.RIP.toNat ≠ pc := by
    intro eq
    have reached : ReleasePC.reached x.before.RIP.toNat = true := by
      rw [eq]; exact of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
        [0x4000a7,0x4006e8,0x400b20,0x400b56,0x400ff3,0x40329e].all (fun p => decide (ReleasePC.reached p = true)) = true) _ bad)
    obtain ⟨p,mem,pos⟩ := stay pr x tail split _ (here_capture selected) reached
    rcases List.mem_append.mp mem with live | anch
    · have disjoint : ∀ n ∈ [0x4000a7,0x4006e8,0x400b20,0x400b56,0x400ff3,0x40329e],
          ∀ p ∈ cleanupOpens.live, p.has n = false := by decide +kernel
      have hit := has_of_on pos
      change p.has x.before.RIP.toNat = true at hit
      rw [eq,disjoint pc bad p live] at hit
      contradiction
    · exact fresh pr x tail j split dx selected (.inl ⟨reached,p,anch,pos⟩)
  have previous : Activated (pre ++ e :: pr) := by
    obtain ⟨a,mem,exec⟩ := act
    rcases List.mem_append.mp mem with early | last
    · exact ⟨a,early,exec⟩
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨⟨j,dx⟩,selected,ip⟩ := exec
      exact (miss j dx selected 0x400b56 (by decide) (congrArg BitVec.toNat ip)).elim
  have keep := model_bytes_keep bss ix sx (step_at inv cut') after.endpoint.refined.machine (fun j dx selected hit => by
    have sub : ∀ n ∈ [0x4000a7,0x4006e8,0x400b20,0x400ff3,0x40329e],
        n ∈ [0x4000a7,0x4006e8,0x400b20,0x400b56,0x400ff3,0x40329e] := by decide
    exact miss j dx selected _ (sub _ hit) rfl)
  exact fun j hj => (keep j hj).trans (prev previous j hj)

/-- A live file 7 would require the value 2 in the model word at either caller. -/
theorem cleanup_no_model_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x4008c9 ∨ s.RIP.toNat = 0x400900) : ¬ SlotModel (pid1FdLedger h) := by
  intro file
  obtain ⟨act,two⟩ := model_at_word_of_agreement agree bss inv src on (fun p eq => by
    rw [eq] at pc; cases p <;> exact absurd pc (by decide)) (by rcases pc with pc | pc <;> rw [pc] <;> decide) file
  have word := (cleanup_word bss inv src on pc act).read on
  exact absurd (two.symm.trans word) (by decide)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen

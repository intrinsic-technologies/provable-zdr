import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupModelWord
import ProvableZdr.Gate.Contracts.Cleanup.ChildFlag

/-! # The cleanup close callers reachable before the ACTIVE store -/

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites Sub.Pid1FdSources Sub.MTruncate

set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

private theorem inactive_byte (bss : BssFdStepSrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (never : ¬ Activated h) (nowipe : ¬ Wiped h) :
    Control.gateByte s 0x44e001 = some 0 := by
  let X := fun h s => ∀ w, Invariant installed h s w → ¬ Activated h → ¬ Wiped h →
    Control.gateByte s 0x44e001 = some 0
  refine SourceFacts.carried (X := X) ?_ ?_ inv src w inv never nowipe
  · intro b t ok loaded _ _ _ _
    exact Cleanup.boot_active_flag_zero loaded
  · intro hist t v d u es prior old ih step w after early unwiped
    let e : Edge := ⟨t,d,u,es⟩
    rw [(privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActiveByte
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.active_keep) bss prior old step after.endpoint.refined.machine
      (fun i eq on =>
        ⟨fun pc => unwiped ⟨e,List.mem_append_right _ List.mem_cons_self,⟨i,eq⟩,on,pc⟩,
         fun pc => early ⟨e,List.mem_append_right _ List.mem_cons_self,⟨i,eq⟩,on,pc⟩⟩)]
    exact ih v prior (fun ⟨x,mem,act⟩ => early ⟨x,List.mem_append_left _ mem,act⟩)
      (fun gone => unwiped (gone.mono [e]))

private theorem inactive_branch (bss : BssFdStepSrc) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x40060e) (run : Engine.step P s (.run i) = .next u es)
    (never : ¬ Activated h) : Control.selected u ∧ u.RIP = 0x4008c9 := by
  obtain ⟨pre,e,tail,j,cut,ran,sel,ip,shown,_⟩ := setter_own (Q := [0x400607]) inv src on
    (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)
  have cmpPc : e.before.RIP = 0x400607 := BitVec.eq_of_toNat_eq (List.mem_singleton.mp ip)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have m := prior.endpoint.refined.machine
  have zero := inactive_byte bss prior (src_at src cut)
    (fun ⟨x,mem,act⟩ => never ⟨x,cut ▸ List.mem_append_left _ mem,act⟩)
    (before_wipe prior (src_at src cut) sel (by rw [cmpPc]; decide))
  have byte := Receive.weights_bss_word_byte m sel 0x44e001 (memLoad e.before.external 0x44e001 8) rfl 0
    (by decide) (by decide) (by decide)
  have word : memLoad e.before.external 0x44e001 8 = 0 := by
    apply storedByte_injective (by decide)
    intro j hj
    obtain rfl : j = 0 := by omega
    exact (Option.some.inj (byte.symm.trans zero)).trans (by decide)
  have eff := (F4005f0.row400607.step m sel cmpPc (ran ▸ step_at inv cut)).1
  have next := Receive.selected_of_tables sel (CryptoBridge.kernelTables_of_effect eff)
  have cap := Option.some.inj ((Control.activeContext next.1 next.2).symm.trans shown)
  have flags : e.after.RFLAGS = s.RFLAGS := congrArg ThreadContext.RFLAGS cap
  have z : (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF = (cmpSpec (memLoad e.before.external 0x44e001 8) 1).ZF :=
    eff.flags.2.2.2.1
  rw [flags,word] at z
  have take : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
    change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at z
    simp [condHolds,z]
  obtain ⟨_,ext,_,dest⟩ := Receive.jumpForm_step_exact (.jcc32 5 0x2b5) inv.endpoint.refined.machine on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run
  refine ⟨Receive.selected_of_tables on (by unfold CryptoBridge.KernelTables; rw [ext]),?_⟩
  change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 6) at dest
  rw [take,pc] at dest
  exact dest

private def stopCloses : Row where
  anchors := [Span.at 0x40060e]
  live := [⟨0x400614,0x4006f7,[]⟩,⟨0x400280,0x400297,[0x400623]⟩,
    ⟨0x400260,0x400272,[0x400643]⟩,⟨0x400220,0x400234,[0x4006a7]⟩,
    ⟨0x400220,0x400232,[0x4006f7]⟩]

private theorem stop_closed : stopCloses.closed = true := by kept_closed stopCloses

/-- A saved close from either the stop scan or its model-word cleanup must follow activation. -/
theorem activated_at_stop_close (bss : BssFdStepSrc) {h s w ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400232)
    (caller : [0x4006a7] <+: callSites h ∨ [0x4006f7] <+: callSites h) : Activated h := by
  apply Classical.byContradiction
  intro never
  have live : ∃ p ∈ stopCloses.live, onSpan h ctx p := by
    rcases caller with chain | chain
    · exact ⟨⟨0x400220,0x400234,[0x4006a7]⟩,by decide,by change 0x400220 ≤ ctx.RIP.toNat; omega,
        by change ctx.RIP.toNat ≤ 0x400234; omega,chain⟩
    · exact ⟨⟨0x400220,0x400232,[0x4006f7]⟩,by decide,by change 0x400220 ≤ ctx.RIP.toNat; omega,
        Nat.le_of_eq pc,chain⟩
  obtain ⟨pre,e,_,rest,i,cut,prior,ran,sel,anchor,_,_,stay,_⟩ :=
    Row.holds_of_regs _ stop_closed (by simp [stopCloses]) rfl (by simp [stopCloses])
      inv (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ here live
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have loc : e.before.RIP = 0x40060e := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    obtain ⟨next,dest⟩ := inactive_branch bss prior (src_at src cut) sel loc (ran ▸ step_at inv cut)
      (fun ⟨x,mem,act⟩ => never ⟨x,cut ▸ List.mem_append_left _ mem,act⟩)
    obtain ⟨g,p,member,pos⟩ := anchor_after inv here live cut stay next (by rw [dest]; decide +kernel)
    have miss : ∀ p ∈ stopCloses.live ++ stopCloses.anchors, p.has 0x4008c9 = false := by decide +kernel
    have hit := has_of_on pos
    change p.has e.after.RIP.toNat = true at hit
    rw [dest] at hit
    exact Bool.noConfusion ((miss p member).symm.trans hit)
  · cases bad

end ProvableZdr.Gate.Proof.Sub.KfProvenance

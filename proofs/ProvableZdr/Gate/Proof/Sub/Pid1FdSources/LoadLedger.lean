import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadClose
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.HeldSince
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.SessionSlots

/-! # The serving ledger from session activation through a creating open -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites PipeSlots Sub.MTruncate

theorem activation_room_of_agreement (agree : SourceAgreement) {h s w pre e rest i}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = pre ++ e :: rest)
    (run : e.decision = .run i) (on : Control.selected e.before) (pc : e.before.RIP = 0x400b56) :
    Room 2 (pid1FdLedger (pre ++ [e])) := by
  obtain ⟨v,prior⟩ := inv_at inv cut
  have old := src_at src cut
  obtain ⟨_,after,source⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  have step := step_at inv cut
  rw [run] at step
  have eff := (F400980P0.row400b56.step prior.endpoint.refined.machine on pc step).1
  have sel := Receive.selected_of_tables on (CryptoBridge.kernelTables_of_effect eff)
  have header : e.after.RIP = 0x400b5d := eff.rip
  obtain ⟨ch,session,_⟩ := source.extra.session _ (Control.activeContext sel.1 sel.2)
    (by change e.after.RIP.toNat ∈ Extra.headerPcs; rw [header]; decide)
  apply (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.SessionSlots
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.room_of_session) (agree after source) _ session
  rw [pid1FdLedger_snoc_other (by simp [fdReply,run])]
  exact sessionInit_slots_of_agreement agree prior old on (congrArg BitVec.toNat pc)

/-- During LOAD every prefix after activation stays on the serving path. Its
only possible close operand is the -1 sentinel, so both boot slots stay held. -/
theorem load_held_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (fam : Receive.Fam (monAt installed h).session.phase) (here : Here s ctx)
    (site : ∃ p ∈ armPath.live, onSpan h ctx p) :
    (pid1FdLedger h 0).isSome = true ∧ (pid1FdLedger h 1).isSome = true := by
  obtain ⟨g,e,_,rest,i,cut,_,run,on,anchor,_,_,stays,_⟩ :=
    Row.holds_of_regs _ armPath_closed (by simp [armPath]) rfl (by simp [armPath])
      inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) ctx here site
  rcases anchor with ⟨_,p,member,lo,hi,_⟩ | ⟨p,never,_⟩
  · obtain rfl := List.mem_singleton.mp member
    have pc : e.before.RIP = 0x400b56 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have room := activation_room_of_agreement agree inv src cut run on pc
    have split : h = (g ++ [e]) ++ rest := by simpa using cut
    have held (n : Nat) (small : n ≤ 1) (base : (pid1FdLedger (g ++ [e]) n).isSome = true) :
        (pid1FdLedger h n).isSome = true := by
      rw [split]
      apply held_since_of_agreement agree (split ▸ inv) (split ▸ src) base
      intro pre x post part call nr
      have sp : h = ((g ++ [e]) ++ pre) ++ x :: post := by simp [split,part]
      obtain ⟨v,prior⟩ := inv_at inv sp
      have old := src_at src sp
      have family := (ModelOpen.creating_prefix _ (x :: post) (sp ▸ fam)).1
      have path : StaysOn (armPath.live ++ armPath.anchors) ((g ++ [e]) ++ pre) x.before := by
        intro ctx shown measured
        simpa only [List.append_assoc,List.singleton_append] using stays pre x post part ctx shown measured
      rw [load_close_sentinel_of_agreement agree bss prior old family path call nr]
      change 4294967295 ≠ n
      omega
    exact ⟨held 0 (by decide) room.zero,held 1 (by decide) room.one⟩
  · cases never

/-- The actual issuing state of every creating open has exactly the three slots
required by the model-open leaf, including any retry. -/
theorem ModelOpen.create_issue_slots_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x4003c6) : ModelOpen.ModelSlots (pid1FdLedger h) := by
  obtain ⟨g,e,_,_,_,prior,old,on,entry,same⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateSlotFree
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.create_start) inv src here pc
  obtain ⟨_,_,phase⟩ := prior.endpoint.memory.createOpen on entry
  obtain ⟨zero,one⟩ := load_held_of_agreement agree bss prior old (phase ▸ trivial) (here_capture on)
    ⟨⟨0x4003b0,0x4003c8,[]⟩,by decide +kernel,by change 0x4003b0 ≤ e.before.RIP.toNat; rw [entry]; decide,
      by change e.before.RIP.toNat ≤ 0x4003c8; rw [entry]; decide,List.nil_prefix⟩
  exact ⟨same ▸ zero,same ▸ one,ModelOpen.create_slot_two_free_of_agreement agree inv src here pc⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources

import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Boot
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRows

/-! PID 1 keeps the NSM description in slot zero after session activation. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open Sub.Pid1OpenSites Sub.Pid1FdSources

private theorem nsm_same {L L' : Pid1FdSources.Ledger} {S : Nat → Prop}
    (same : Same S L L') (outside : ¬ S 0) (old : NsmAt0 L) : NsmAt0 L' := by
  obtain ⟨f, slot, target⟩ := old
  obtain ⟨g, newSlot, _, kept⟩ := (same 0 outside).2 f slot
  exact ⟨g, newSlot, nsm_kept kept target⟩

private theorem nsm_allocated {L L' : Pid1FdSources.Ledger} {p v} (alloc : Allocated p v L L')
    (old : NsmAt0 L) : NsmAt0 L' := by
  rcases alloc with ⟨_, _, same⟩ | ⟨fd, _, _, vacant, _, _, _, same⟩
  · exact nsm_same same not_false old
  · apply nsm_same same _ old
    rintro rfl
    obtain ⟨_, slot, _⟩ := old
    simp_all

private theorem nsm_effect {L L' : Pid1FdSources.Ledger} {nr raw v} (eff : Pid1FdSources.Effect nr raw v L L')
    (number : nr ∈ [2, 3, 41, 293]) (old : NsmAt0 L) (held : (L' 0).isSome = true) :
    NsmAt0 L' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at number
  rcases number with rfl | rfl | rfl | rfl
  · exact nsm_allocated (eff.opened rfl) old
  · rcases eff.closed rfl with ⟨_, _, same⟩ | ⟨_, free, same⟩
    · exact nsm_same same not_false old
    · apply nsm_same same _ old
      intro eq
      rw [eq, free] at held
      contradiction
  · exact nsm_allocated (eff.socketed rfl) old
  · rcases eff.piped rfl with ⟨_, same⟩ | ⟨_, rd, wr, _, _, _, _, r, _, w, _, _, _, _, _, _, _, same⟩
    · exact nsm_same same not_false old
    · apply nsm_same same _ old
      obtain ⟨_, slot, _⟩ := old
      rintro (rfl | rfl) <;> simp_all

private theorem nsm_step (frame : Pid1FdsFrame) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (old : NsmAt0 (pid1FdLedger h))
    (held : (pid1FdLedger (h ++ [⟨s,d,u,es⟩]) 0).isSome = true) :
    NsmAt0 (pid1FdLedger (h ++ [⟨s,d,u,es⟩])) := by
  cases hit : fdReply ⟨s,d,u,es⟩ with
  | none => rwa [pid1FdLedger_snoc_other hit]
  | some pair =>
    obtain ⟨ref, _, _, _, _, _, _, _, eff⟩ := fdReply_effect inv src.machine step hit (agreesAt frame inv src)
    obtain ⟨⟨a,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
    simp only [fdReply] at hit
    split at hit <;> try contradiction
    obtain ⟨call, _, listed⟩ := Option.bind_eq_some_iff.mp hit
    split at listed <;> try contradiction
    have eq := Task.Phase.syscall.inj ((Cleanup.phase_of_pending ref).symm.trans (Cleanup.phase_of_pending call))
    exact nsm_effect eff (by rw [eq]; assumption) old held

/-- The successful session-initialization edge belongs to this prefix. -/
def AfterActivation (h : List Edge) : Prop :=
  ∃ e ∈ h, (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧ e.before.RIP = 0x400b56

/-- Supplied by the descriptor ledger's session-initialization and guarded-close proofs. -/
structure ActivationSlots : Prop where
  atStore : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x400b56 → NsmAt0 (pid1FdLedger h)
  held : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → AfterActivation h →
    (pid1FdLedger h 0).isSome = true

theorem nsm_after_activation (frame : Pid1FdsFrame) («slots» : ActivationSlots) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (active : AfterActivation h) :
    NsmAt0 (pid1FdLedger h) := by
  generalize len : h.length = n
  induction n using Nat.strongRecOn generalizing h s w with
  | ind n ih =>
    cases inv.reached with
    | boot => obtain ⟨_, mem, _⟩ := active; cases mem
    | @snoc hist t d _ es _ step =>
      let e : Edge := ⟨t,d,s,es⟩
      have cut : hist ++ [e] = hist ++ e :: [] := rfl
      obtain ⟨_, prior⟩ := inv_at inv cut
      have source := src_at src cut
      obtain ⟨x, mem, exec⟩ := active
      rcases List.mem_append.mp mem with before | last
      · have old := ih hist.length (by simp at len; omega) prior source ⟨x, before, exec⟩ rfl
        exact nsm_step frame prior source step old («slots».held inv src ⟨x, mem, exec⟩)
      · obtain rfl := List.mem_singleton.mp last
        obtain ⟨⟨i, dec⟩, on, pc⟩ := exec
        change d = .run i at dec
        have same : fdReply e = none := by simp [e, fdReply, dec]
        rw [pid1FdLedger_snoc_other same]
        exact «slots».atStore prior source on pc

/-- At the ioctl instruction the activation edge is among the measured predecessors. -/
theorem nsm_at_ioctl (frame : Pid1FdsFrame) («slots» : ActivationSlots) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x4000f6) : NsmAt0 (pid1FdLedger h) := by
  apply nsm_after_activation frame «slots» inv src
  let r := Sub.MTruncate.armPath
  have site : ∃ p ∈ r.live, Kept.onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4000e0,0x400117,[]⟩, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre,e,_,tail,i,cut,_,dec,on,anch,_⟩ :=
    Kept.Row.holds_of_regs r Sub.MTruncate.armPath_closed (by simp [r,Sub.MTruncate.armPath]) rfl
      (by simp [r,Sub.MTruncate.armPath]) inv (Pid1FdSources.parts_of_src src)
      (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (Kept.here_capture on) site
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,never,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨e, cut ▸ List.mem_append_right _ List.mem_cons_self, ⟨i,dec⟩, on,
      BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)⟩
  · cases never

end ProvableZdr.Gate.Proof.Sub.Pid1Table

import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.TransferRun
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelClear
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadWords
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.SessionSlots

/-! # A live model descriptor is in its word or in the measured handoff -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites Sub.MTruncate

private def Owned (h : List Edge) (s : KernelState) : Prop :=
  (ModelBytes s 2 ∧ Activated h) ∨ ModelTransfer s

private theorem activated_snoc {h : List Edge} {e : Edge} (old : Activated h) : Activated (h ++ [e]) := by
  obtain ⟨x,mem,act⟩ := old
  exact ⟨x,List.mem_append_left _ mem,act⟩

private theorem activated_store {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400ff3) : Activated h :=
  activated_on_arm inv src (here_capture on) ⟨⟨0x400e7a,0x401146,[]⟩,by decide +kernel,
    by change 0x400e7a ≤ s.RIP.toNat; rw [pc]; decide,
    by change s.RIP.toNat ≤ 0x401146; rw [pc]; decide,List.nil_prefix⟩

/-- A live regular file in slot 2 is accounted for until the terminal wipe.
A successful truncating open stays on the immediate close path. The creating
open publishes the fd in the session, where it remains until a measured clear. -/
theorem model_ownership_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (before : ¬ Wiped h)
    (held : SlotModel (pid1FdLedger h)) : (ModelBytes s 2 ∧ Activated h) ∨ ModelTransfer s := by
  let X := fun h s => ∀ v, Invariant installed h s v → ¬ Wiped h → SlotModel (pid1FdLedger h) → Owned h s
  refine SourceFacts.carried (X := X) ?_ ?_ inv src w inv before held
  · rintro _ _ _ _ _ _ _ ⟨f,slot,_⟩
    cases slot
  · intro hist t v d u es prior old ih step w after unwiped model
    let e : Edge := ⟨t,d,u,es⟩
    have keep (was : SlotModel (pid1FdLedger hist)) : Owned (hist ++ [e]) u := by
      rcases ih v prior (fun died => unwiped (died.mono [e])) was with ⟨bytes,activated⟩ | transfer
      · by_cases writer : ∃ i, d = .run i ∧ Control.selected t ∧
            t.RIP.toNat ∈ [0x4000a7,0x4006e8,0x400b20,0x400ff3,0x40329e]
        · obtain ⟨i,rfl,on,atPc⟩ := writer
          simp only [List.mem_cons,List.not_mem_nil,or_false] at atPc
          rcases atPc with wipe | stop | init | create | weight
          · exact (unwiped ⟨e,List.mem_append_right _ List.mem_cons_self,⟨i,rfl⟩,on,
              BitVec.eq_of_toNat_eq wipe⟩).elim
          · exact .inr ((model_clear bss prior old on step (.inl (BitVec.eq_of_toNat_eq stop))
              after.endpoint.refined.machine).2 bytes)
          · obtain ⟨f,slot,_⟩ := was
            have free := (sessionInit_block_slots_of_agreement agree prior old on (by omega) (by omega)).2 2 (by decide) (by decide)
            rw [slot] at free
            contradiction
          · exact .inl ⟨create_model_bytes_of_agreement agree prior old on (BitVec.eq_of_toNat_eq create) step
              after.endpoint.refined.machine,activated_snoc activated⟩
          · exact .inr ((model_clear bss prior old on step (.inr (BitVec.eq_of_toNat_eq weight))
              after.endpoint.refined.machine).2 bytes)
        · have same := model_bytes_keep bss prior old step after.endpoint.refined.machine
              (fun i eq on bad => writer ⟨i,eq,on,bad⟩)
          exact .inl ⟨fun j lt => (same j lt).trans (bytes j lt),activated_snoc activated⟩
      · by_cases own : ∃ i, d = .run i ∧ Control.selected t
        · obtain ⟨i,rfl,on⟩ := own
          rcases transfer_run_of_agreement agree prior old transfer on step after.endpoint.refined.machine with ⟨pc,bytes⟩ | next
          · exact .inl ⟨bytes,activated_snoc (activated_store prior old on pc)⟩
          · exact .inr next
        · exact .inr (transfer_idle_of_agreement agree prior old transfer step (fun i eq on => own ⟨i,eq,on⟩) model)
    cases hit : fdReply e with
    | none => exact keep (pid1FdLedger_snoc_other hit ▸ model)
    | some pair =>
      rcases slotModel_step_of_agreement agree prior old step model with was | new_
      · exact keep was
      · exact .inr (transfer_of_open_of_agreement agree prior old step new_ hit)

theorem model_ownership (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (before : ¬ Wiped h)
    (held : SlotModel (pid1FdLedger h)) : (ModelBytes s 2 ∧ Activated h) ∨ ModelTransfer s :=
  model_ownership_of_agreement (agreesAt frame) bss inv src before held

/-- At a source outside the transfer path, the live model file requires both
an activated session and a model dword that reads back as descriptor 2. -/
theorem model_at_word_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (outside : ∀ p : TransferPoint, s.RIP ≠ p.pc) (unwiped : s.RIP.toNat ∉ 0x4000a7 :: ReleasePC.pauseLoop)
    (model : SlotModel (pid1FdLedger h)) : Activated h ∧ memLoad s.external 0x5510dc 32 = 2 := by
  rcases model_ownership_of_agreement agree bss inv src (before_wipe inv src on unwiped) model with ⟨bytes,act⟩ | transfer
  · exact ⟨act,bytes.read on⟩
  · obtain ⟨p,pc,_⟩ := transfer _ (here_capture on)
    exact (outside p pc).elim

theorem model_at_word (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (outside : ∀ p : TransferPoint, s.RIP ≠ p.pc) (unwiped : s.RIP.toNat ∉ 0x4000a7 :: ReleasePC.pauseLoop)
    (model : SlotModel (pid1FdLedger h)) : Activated h ∧ memLoad s.external 0x5510dc 32 = 2 :=
  model_at_word_of_agreement (agreesAt frame) bss inv src on outside unwiped model

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen

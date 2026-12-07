import ProvableZdr.Gate.Contracts.Receive.LoadSlot

/-! LOAD's first P-256 call: the peer key from the received record, with the pointer
arguments discharged from block 46 (`load_peer_slot`). -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup

/-- Remaining premise for LOAD's pointer slot: RBX holds the session base 0x44e040 when PID 1
starts gate_phase block 46 (`lea r14,[rbx+0x3080]`). The same dispatcher fact is a hypothesis of
the WEIGHTS setup (`WeightsSetupSource.session`). -/
def LoadSession : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401dd2 →
    s.regValue .rbx = 0x44e040

/-- `LoadSession` at the prefixes of one history. -/
def LoadSessionIn (h : List Edge) : Prop :=
  ∀ {pre post s w}, h = pre ++ post → Invariant installed pre s w → Control.selected s → s.RIP = 0x401dd2 →
    s.regValue .rbx = 0x44e040

theorem LoadSession.into (session : LoadSession) (h : List Edge) : LoadSessionIn h :=
  fun _ inv sel pc => session inv sel pc

theorem LoadSessionIn.prefix {a b : List Edge} (session : LoadSessionIn (a ++ b)) : LoadSessionIn a :=
  fun {_ post _ _} split inv sel pc => session (post := post ++ b) (by rw [split, List.append_assoc]) inv sel pc

theorem LoadSessionIn.here {h s w} (session : LoadSessionIn h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401dd2) : s.regValue .rbx = 0x44e040 :=
  session (post := []) (List.append_nil h).symm inv sel pc

private def slotBytes : List UInt8 := [0xc0,0x10,0x45,0,0,0,0,0]

private theorem slot_word : littleBytes 8 0x4510c0 = octets slotBytes := by
  have fold : slotBytes.foldr (fun b acc => acc*256+b.toNat) 0 = 0x4510c0 := by decide
  rw [← fold]
  exact Crypto.littleBytes_of_fold slotBytes rfl

private theorem slot_stored : ∀ j : Fin 8,
    storedByte (0x4510c0 : BitVec 64) j.val = slotBytes[j.val]'(by simp [slotBytes]) := by
  decide

/-- At the CALL to p256_public_key_from_sec1_bytes, RDI points at the slot, and the slot
holds the received-body address. -/
theorem load_peer_pointers_on {h s w} (session : LoadSessionIn h) (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x401efb) :
    reg s .rdi = Control.phaseSP + 0xf8 ∧ wordAt s (Control.phaseSP + 0xf8) 0x4510c0 := by
  obtain ⟨pre,first,tail,split,ran,rdi,bytes⟩ :=
    load_peer_slot_on inv active pc (load_peer_incoming_on transfers inv)
  obtain ⟨cursor,atFirst⟩ := inv.prefix pre.length first (by simp [split])
  have origin : Invariant installed pre first.before cursor := by
    rw [split] at atFirst
    simpa using atFirst
  obtain ⟨_,selected,ip⟩ := parent_run ran
  have base := session split origin selected ip
  rw [base] at bytes
  refine ⟨rdi,?_⟩
  have m := inv.endpoint.refined.machine
  obtain ⟨ref,_,sid⟩ := m.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_,_,_,sp,_,vm,_⟩ := m.images.source
  have mapped : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  unfold wordAt
  rw [slot_word]
  apply bytesAt_of_observed_bytes task mapped
  intro i
  have len : i.val < 8 := by simpa [octets, slotBytes] using i.isLt
  have value := bytes i.val len
  rw [show (0x44e040 : BitVec 64) + 0x3080 = 0x4510c0 by decide, slot_stored ⟨i.val,len⟩] at value
  refine value.trans (congrArg some ?_)
  first
  | rfl
  | simp [octets]
  | (simp only [octets, List.toList_toArray]; rfl)

theorem load_peer_pointers (session : LoadSession) (coverage : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x401efb) :
    reg s .rdi = Control.phaseSP + 0xf8 ∧ wordAt s (Control.phaseSP + 0xf8) 0x4510c0 :=
  load_peer_pointers_on (session.into h) (coverage.prior inv) inv active pc

end ProvableZdr.Gate.Proof.Receive

import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.Outer.Serialize
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.CallFrame Common.Machine Common.SHA256 NewExpand NewExpand.Expand Finalize Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem serializeRegistered (phase : Bool) :
    _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? (Serialize.rows phase) := by
  cases phase <;> check_block_rows Serialize.rows

private theorem writeRow {pc} (row : moveAt pc = true) : StackBlockRow HkdfBody.table 216 pc := by
  obtain ⟨x,value,registered,ip,op⟩ := registeredMove row
  exact .move x value registered ip op

private theorem readWord (phase : Bool) {off len i reg}
    (row : (⟨Serialize.start phase+BitVec.ofNat 64 off,len,.sib 4 none 0 (.d32 (BitVec.ofNat 32 (Serialize.source phase+4*i))),
      32,reg⟩ : ScalarLoad).Registered HkdfBody.table) (index : i < 8) :
    StackBlockRow HkdfBody.table 216 (Serialize.start phase+BitVec.ofNat 64 off) := by
  let x : ScalarLoad := ⟨Serialize.start phase+BitVec.ofNat 64 off,len,.sib 4 none 0
    (.d32 (BitVec.ofNat 32 (Serialize.source phase+4*i))),32,reg⟩
  apply StackBlockRow.load x row rfl (Serialize.source phase+4*i)
  · have width : x.bits / 8 = 4 := by change 32 / 8 = 4; decide
    rw [width]
    cases phase <;> simp only [Serialize.source,ite_false,ite_true,Bool.false_eq_true] <;> omega
  · have disp : ∀ (p : Bool) (j : Fin 8), (BitVec.ofNat 32 (Serialize.source p+4*j.val)).signExtend 64 =
        BitVec.ofNat 64 (Serialize.source p+4*j.val) := by decide +kernel
    intro r
    exact congrArg (stackPtr r + ·) (disp phase ⟨i,index⟩)

private theorem serializeRows (phase : Bool) (pc) (member : pc ∈ (Serialize.rows phase).map _root_.Crypto.BlockRow.pc) :
    StackBlockRow HkdfBody.table 216 pc := by
  change pc ∈ [Serialize.start phase, Serialize.start phase+7, Serialize.start phase+14, Serialize.start phase+16, Serialize.start phase+18, Serialize.start phase+25, Serialize.start phase+27, Serialize.start phase+34, Serialize.start phase+36, Serialize.start phase+43, Serialize.start phase+45, Serialize.start phase+53, Serialize.start phase+56, Serialize.start phase+64, Serialize.start phase+67, Serialize.start phase+75, Serialize.start phase+78, Serialize.start phase+82, Serialize.start phase+86, Serialize.start phase+90, Serialize.start phase+94, Serialize.start phase+98, Serialize.start phase+103, Serialize.start phase+108] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← BitVec.add_zero (Serialize.start phase)]
    apply readWord phase (off := 0) (len := 7) (i := 0) (reg := 0) _ (by decide)
    cases phase <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · apply readWord phase (off := 7) (len := 7) (i := 1) (reg := 1) _ (by decide)
    cases phase <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · apply StackBlockRow.registers (next := Serialize.start phase+16) (action := .keep) _ (fun _ h => h)
    cases phase <;> check_register_row
  · apply StackBlockRow.registers (next := Serialize.start phase+18) (action := .keep) _ (fun _ h => h)
    cases phase <;> check_register_row
  · apply readWord phase (off := 18) (len := 7) (i := 2) (reg := 2) _ (by decide)
    cases phase <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · apply StackBlockRow.registers (next := Serialize.start phase+27) (action := .keep) _ (fun _ h => h)
    cases phase <;> check_register_row
  · apply readWord phase (off := 27) (len := 7) (i := 3) (reg := 6) _ (by decide)
    cases phase <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · apply StackBlockRow.registers (next := Serialize.start phase+36) (action := .keep) _ (fun _ h => h)
    cases phase <;> check_register_row
  · apply readWord phase (off := 36) (len := 7) (i := 4) (reg := 7) _ (by decide)
    cases phase <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · apply StackBlockRow.registers (next := Serialize.start phase+45) (action := .keep) _ (fun _ h => h)
    cases phase <;> check_register_row
  · apply readWord phase (off := 45) (len := 8) (i := 5) (reg := 8) _ (by decide)
    cases phase <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · apply StackBlockRow.registers (next := Serialize.start phase+56) (action := .keep) _ (fun _ h => h)
    cases phase <;> check_register_row
  · apply readWord phase (off := 56) (len := 8) (i := 6) (reg := 9) _ (by decide)
    cases phase <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · apply StackBlockRow.registers (next := Serialize.start phase+67) (action := .keep) _ (fun _ h => h)
    cases phase <;> check_register_row
  · apply readWord phase (off := 67) (len := 8) (i := 7) (reg := 10) _ (by decide)
    cases phase <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · apply StackBlockRow.registers (next := Serialize.start phase+78) (action := .keep) _ (fun _ h => h)
    cases phase <;> check_register_row
  · apply writeRow; cases phase <;> decide
  · apply writeRow; cases phase <;> decide
  · apply writeRow; cases phase <;> decide
  · apply writeRow; cases phase <;> decide
  · apply writeRow; cases phase <;> decide
  · apply writeRow; cases phase <;> decide
  · apply writeRow; cases phase <;> decide
  · apply writeRow; cases phase <;> decide

private theorem serializeStack (phase : Bool) (pc) (member : pc ∈ (Serialize.rows phase).map _root_.Crypto.BlockRow.pc) :
    RegisterEffect.PreservesStack HkdfBody.table pc := by
  change pc ∈ [Serialize.start phase, Serialize.start phase+7, Serialize.start phase+14, Serialize.start phase+16, Serialize.start phase+18, Serialize.start phase+25, Serialize.start phase+27, Serialize.start phase+34, Serialize.start phase+36, Serialize.start phase+43, Serialize.start phase+45, Serialize.start phase+53, Serialize.start phase+56, Serialize.start phase+64, Serialize.start phase+67, Serialize.start phase+75, Serialize.start phase+78, Serialize.start phase+82, Serialize.start phase+86, Serialize.start phase+90, Serialize.start phase+94, Serialize.start phase+98, Serialize.start phase+103, Serialize.start phase+108] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases phase <;> exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

/-- The two 24-instruction blocks serialize eight big-endian words into the inner buffer and output scratch. -/
theorem serialize {e : Edge} {h ret state initial args tick entry s key length hash} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (base : Covered v tick s) (frame : stackPtr s = stackPtr initial-920)
    (pre : BodyPre entry (returnBoundary initial) key length) (pos : 0 < length) (limit : length ≤ 8160)
    (saved : SavedFrame entry s (returnBoundary initial) length) (phase : Bool) (ip : s.RIP = Serialize.start phase)
    (words : HashStateAt s (stackPtr s+BitVec.ofNat 64 (Serialize.source phase)) hash) :
    ∃ t, Advances (returnBoundary initial) 24 s t ∧ SavedFrame entry t (returnBoundary initial) length ∧
      t.RIP = Serialize.finish phase ∧ stackPtr t = stackPtr s ∧ AgreesExcept (Outer.serializeComponents phase s) s t ∧
      (⟨(stackPtr s+BitVec.ofNat 64 (Serialize.destination phase)).toNat,32⟩ : MemoryRegion).HasBytes t.external
        (serializeHash hash) ∧ Covered v (tick+24) t := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  obtain ⟨t,run,sv,rip,sp,agree,bytes,trace⟩ := Outer.serializeAtChecked pre pos limit saved phase ip words _
    (serializeRegistered phase).restrict
  refine ⟨t,run,sv,rip,sp,agree,bytes,base.1.trans run,?_⟩
  apply stackBlockPrefix (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint src (Serialize.rows phase) (serializeRows phase) (serializeStack phase) base.1 _
    (depth := 920) frame (by decide) (by decide) base.2
  apply trace.mono
  intro a hit
  cases phase
  · apply stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := 840) (bytes := 32) (by decide) (by decide)
    have address : stackPtr s + BitVec.ofNat 64 (Serialize.destination false) = stackPtr initial-840 := by
      rw [frame]; change _ - 920 + 80 = _; bv_omega
    rwa [address] at hit
  · apply stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := 904) (bytes := 32) (by decide) (by decide)
    have address : stackPtr s + BitVec.ofNat 64 (Serialize.destination true) = stackPtr initial-904 := by
      rw [frame]; change _ - 920 + 16 = _; bv_omega
    rwa [address] at hit

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand

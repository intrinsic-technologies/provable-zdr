import Hkdf.Proofs.Common.SHA256.Entry.Save
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.LoopTrace

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec Hkdf.Spec.Program
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256 Hkdf.Proofs.Common.Encoding.Serialize
attribute [local instance] bodyBindings

private theorem noWritesAt {b s pc} {row : LinkedRule hkdfText} {allowed : BitVec 64 → Prop}
    (position : s.RIP = pc) (found : HkdfBody.table.lookup pc.toNat = some row) (rd : ReadyToStep s)
    (pre : row.ramGuard s) (empty : ∀ w ∈ (row.ramEffect s).writes, ∀ a, ¬ w.component.Covers a) :
    _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b s 1 allowed := by
  apply _root_.Crypto.StoreTrace.one (ws := (row.ramEffect s).writes)
  · simp [BodyTable.guardedRamWrites?, position, found, rd, pre]
  · rintro a ⟨w, hw, hit⟩
    exact (empty w hw a hit).elim

/-- The TEST and conditional jump have no memory destinations on either path. -/
theorem branchTrace {initial : RamState} {b hash input count} (pre : CompressionPre initial b hash input count) :
    ∃ t, Advances b 2 initial t ∧ ReadyToStep t ∧ t.RIP = (if count = 0 then 0x2000bdd8 else 0x200095c9) ∧
      AgreesExcept [.flags,.rip] initial t ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b initial 2 (fun _ => False) := by
  obtain ⟨u,t,test,ready,pc,jump,rd,atEnd,frame⟩ := entry_branch_observed pre
  refine ⟨t, test.trans jump, rd, atEnd, frame, ?_⟩
  apply _root_.Crypto.StoreTrace.append (m := 1) (n := 1) _ test
  · apply noWritesAt pc rfl ready
    · exact ⟨pc, fun _ => by crypto_decide_ram⟩
    · intro w hw; exact (List.not_mem_nil hw).elim
  · apply noWritesAt pre.rip rfl (supportedMachine_readyToStep pre.machine)
    · exact pre.rip
    · intro w hw; exact (List.not_mem_nil hw).elim

private def pushPC (j : Fin 6) := Extracted.textAddress + BitVec.ofNat 64 (0x95c9 + saveOffset j)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
private theorem pushRow {initial s r : RamState} {b hash input count} (j : Fin 6)
    (pre : CompressionPre initial b hash input count) (same : stackPtr s = stackPtr initial)
    (frame : AgreesExcept [.flags,.rip] initial s) (atSave : SaveAt s 0x95c9 j r) :
    ∃ ws, HkdfBody.table.guardedRamWrites? r = some ws ∧ ∀ a, _root_.Crypto.WritesByte ws a →
      (Stack.region initial 336).Contains a.toNat := by
  obtain ⟨ip, sp, rd, grown⟩ := atSave
  have dest : pushAddr r = stackPtr initial - BitVec.ofNat 64 (8*j.val+8) := by
    rw [pushAddr, sp, same, BitVec.sub_sub, BitVec.ofNat_add]
    rfl
  have writable : MemWritable r (pushAddr r) 8 := by
    rw [dest]
    apply writable_of_grow (stack_sub_writable8 pre.toCalleePre (by have := j.isLt; omega) (by omega))
    exact fun a h => grown a (frame.grow a h)
  have present : ∀ i : Fin 6, (HkdfBody.table.lookup (pushPC i).toNat).isSome := by decide +kernel
  let row := (HkdfBody.table.lookup (pushPC j).toNat).get (present j)
  have found : HkdfBody.table.lookup (pushPC j).toNat = some row := (Option.some_get _).symm
  have shape : row.ramGuard = DataPushPre (pushPC j) ∧
      ∃ len src, row.ramEffect = pushR64Effect (pushPC j) len src := by
    rcases j with ⟨j,hj⟩
    rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, 1, 5, rfl⟩
    · exact ⟨rfl, 2, 15, rfl⟩
    · exact ⟨rfl, 2, 14, rfl⟩
    · exact ⟨rfl, 2, 13, rfl⟩
    · exact ⟨rfl, 2, 12, rfl⟩
    · exact ⟨rfl, 1, 3, rfl⟩
  have pos : r.RIP = pushPC j := ip
  have guard : row.ramGuard r := shape.1 ▸ ⟨pos, writable.low, writable.mem, writable.tables⟩
  refine ⟨(row.ramEffect r).writes, by simp [BodyTable.guardedRamWrites?, pos, found, rd, guard], ?_⟩
  rintro a ⟨w, hw, hit⟩
  have mem : w.component ∈ (row.ramEffect r).components :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩))
  obtain ⟨len, src, effect⟩ := shape.2
  rw [effect, pushR64Effect_components] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with no | stored | no
  · rw [no] at hit; exact hit.elim
  · rw [stored, dest] at hit
    exact stackRegion_contains_sub pre.stack.2.2.1 (by have := j.isLt; omega) (by omega) hit
  · rw [no] at hit; exact hit.elim

/-- On a nonempty SHA call the first nine instructions test the count, save all
six callee-saved registers and allocate the 288-byte scratch area. -/
theorem prologueTrace {initial : RamState} {b hash input count}
    (pre : CompressionPre initial b hash input count) (positive : 0 < count) :
    ∃ t, Advances b 9 initial t ∧ t.RIP = 0x200095da ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b initial 9
        (fun a => (Stack.region initial 336).Contains a.toNat) := by
  obtain ⟨s, prior, ready, branch, frame, first⟩ := branchTrace pre
  have start : s.RIP = 0x200095c9 := by simpa [Nat.ne_of_gt positive] using branch
  have same : stackPtr s = stackPtr initial := frame.read (n := 64) (r := 4) (by simp)
  have cp := calleePre_after_flags pre.toCalleePre ready frame start
  have code : SaveCode 0x95c9 := by constructor <;> decide +kernel
  obtain ⟨atSave, v, saved, vReady, _, pc, _, _, _⟩ := save_registers_observed cp (by decide) rfl code
  have trace : _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b s 6
      (fun a => (Stack.region initial 336).Contains a.toNat) :=
    fun j hj => (atSave ⟨j,hj⟩).map (fun _ => pushRow ⟨j,hj⟩ pre same frame)
  have ip : v.RIP = 0x200095d3 := pc
  have alloc : _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b v 1
      (fun a => (Stack.region initial 336).Contains a.toNat) := by
    apply noWritesAt ip rfl vReady
    · exact ip
    · intro w hw a hit
      cases List.mem_singleton.mp hw
      exact hit.elim
  obtain ⟨t, run, _, _, atEnd, _⟩ := entry_save pre positive
  exact ⟨t, run, atEnd, ((first.mono (fun _ h => h.elim)).append prior trace).append (prior.trans saved) alloc⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression

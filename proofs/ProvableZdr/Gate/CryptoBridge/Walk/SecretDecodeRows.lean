import P256.Proofs.SecretKeyFromBytes.Scalar.Entry
import ProvableZdr.Gate.CryptoBridge.Walk.SecretInput
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.P256ScalarStores

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser
open P256.Proofs.Program P256.Proofs.SecretKeyWrapper P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

def decoderSetupRows := Entry.setupRows ++ Entry.zeroRows ++ Entry.argumentRows

private theorem setupRegistered : _root_.Crypto.BlockRow.Checked table.guardedRamWrites? Entry.setupRows := by
  check_block_rows Entry.setupRows

private theorem zeroRegistered : _root_.Crypto.BlockRow.Checked table.guardedRamWrites? Entry.zeroRows := by
  check_block_rows Entry.zeroRows

private theorem argRegistered : _root_.Crypto.BlockRow.Checked table.guardedRamWrites? Entry.argumentRows := by
  check_block_rows Entry.argumentRows

/-- The raw copy and the following ten scalar-decoder preparation instructions,
up to the CALL of ReadBe. The register values in the callee arguments and the
per-step write bound refer to the same invocation. -/
theorem secret_decoder_at_47 {initial input} (machine : MachineReady initial) (valid : secretOp.valid initial input) :
    ∃ start finish, Advances (returnBoundary initial) 37 initial start ∧ InlineEntry initial start input ∧
      Advances (returnBoundary initial) 10 start finish ∧ EntryState initial finish input ∧
      _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict decoderSetupRows table.guardedRamWrites?)
        (returnBoundary initial) start 10 (fun a => (inlineWorkRegion initial).Contains a.toNat) := by
  obtain ⟨slices, call⟩ := valid
  obtain ⟨s, first, guard⟩ := guards_exact machine.1 machine.2 call
  obtain ⟨start, copied, result⟩ := copy_correct_exact guard.ready guard.loaded
    (outer_boundary call machine.2 machine.1) (guarded_copy_pre call guard)
  have entry := decoder_entry_of_copy machine.1 machine.2 call guard result
  obtain ⟨finish, run, state, marked⟩ := scalar_entry_checked ⟨slices, call⟩ machine.1 machine.2 entry _
    (setupRegistered.restrictTo (allRows := decoderSetupRows) (fun _ mem => by simp [decoderSetupRows, mem]))
    (zeroRegistered.restrictTo (allRows := decoderSetupRows) (fun _ mem => by simp [decoderSetupRows, mem]))
    (argRegistered.restrictTo (allRows := decoderSetupRows) (fun _ mem => by simp [decoderSetupRows, mem]))
  exact ⟨start, finish, first.trans copied, entry, run, state, marked⟩

private def decodeAssignments : List (BitVec 64 × GuardOp) :=
  [(0x101ac6, .assign 0x101acb 7 (fun g => g 4 + 72)),
   (0x101acb, .assign 0x101ad0 2 (fun g => g 4 + 40)),
   (0x101ad0, .assign 0x101ad5 6 (fun _ => 32)),
   (0x101ad5, .assign 0x101ada 1 (fun _ => 4)),
   (0x101ada, .assign 0x101ae0 8 (fun _ => 256))]

theorem secret_decoder_cases {pc} (site : pc ∈ decoderSetupRows.map _root_.Crypto.BlockRow.pc) :
    (∃ (x : ScalarStore) (source : StoreSource x.bits), scalarStoreAt? pc = some x ∧ x.op = .move source) ∨
      ∃ op : GuardOp, op.Registered table pc := by
  have cover : (decoderSetupRows.map _root_.Crypto.BlockRow.pc).all (fun pc => decide
      (pc ∈ ([0x101a9a, 0x101aa2, 0x101aab, 0x101ab4, 0x101abd] : List (BitVec 64)) ∨
       pc ∈ decodeAssignments.map Prod.fst)) = true := rfl
  rcases of_decide_eq_true (List.all_eq_true.mp cover pc site) with store | assignment
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at store
    rcases store with rfl | rfl | rfl | rfl | rfl
    all_goals exact .inl ⟨_, _, rfl, rfl⟩
  · obtain ⟨⟨_, op⟩, member, rfl⟩ := List.mem_map.mp assignment
    refine .inr ⟨op, ?_⟩
    simp only [decodeAssignments, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals exact GuardOp.register rfl trivial rfl rfl

end ProvableZdr.Gate.CryptoBridge.P256Body

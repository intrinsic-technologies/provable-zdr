import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyReturn
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterEffect
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser
open Hkdf.Proofs Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Hkdf.Proofs.Key.Tail
attribute [local instance] bodyBindings

theorem keyOutputTrace {initial s b key} (ctx : Key.Context initial b key) (input : Key.Ready initial b key s) :
    ∃ last, Advances b 17 s last ∧ last.RIP = 0x20016682 ∧ stackPtr last = stackPtr s ∧
      _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict Copy.rows HkdfBody.table.guardedRamWrites?) b s 17
        (fun a => (Component.mem (initial.regValue .rdi) 64).Covers a) := by
  have reg : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Copy.rows := by check_block_rows Copy.rows
  obtain ⟨t,run,_,_,held,trace⟩ := Copy.run_checked b ctx.outerBoundary _ reg.restrict s
    (supportedMachine_readyToStep input.machine) (Copy.code input.loaded) (copy_pre ctx input)
  refine ⟨t,run,held.rip,(copy_frame input held).read (n := 64) (r := 4) (by simp [components]),trace.mono ?_⟩
  rintro a ⟨w,member,hit⟩
  have dst : X86Proofs.rbx.read s = initial.regValue .rdi := input.outputPointer
  rw [← dst]
  exact copy_memory w.component (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,member,rfl⟩))) a hit

private def outputLoads : List (Nat × ScalarLoad) :=
  [(56, ⟨0x20016639, 5, .sib 4 none 0 (.d8 56), 64, 0⟩),
   (48, ⟨0x20016642, 5, .sib 4 none 0 (.d8 48), 64, 0⟩),
   (40, ⟨0x2001664b, 5, .sib 4 none 0 (.d8 40), 64, 0⟩),
   (32, ⟨0x20016654, 5, .sib 4 none 0 (.d8 32), 64, 0⟩),
   (24, ⟨0x2001665d, 5, .sib 4 none 0 (.d8 24), 64, 0⟩),
   (16, ⟨0x20016666, 5, .sib 4 none 0 (.d8 16), 64, 0⟩),
   (0, ⟨0x2001666f, 4, .sib 4 none 0 .none, 64, 0⟩),
   (8, ⟨0x20016673, 5, .sib 4 none 0 (.d8 8), 64, 1⟩)]

private theorem loadRows {off x} (site : (off, x) ∈ outputLoads) :
    x.Registered HkdfBody.table ∧ off + x.bits/8 ≤ 64 ∧
      ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 off := by
  simp only [outputLoads, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at site
  rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals exact ⟨ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl, by decide, fun _ => rfl⟩

structure KeyOutputRows {text} (table : BodyTable text) : Prop where
  classify : ∀ pc ∈ Copy.rows.map _root_.Crypto.BlockRow.pc,
    (∃ (x : ScalarStore) (source : StoreSource x.bits), x.Registered table ∧ pc = x.pc ∧ x.op = .move source) ∨
    (∃ (off : Nat) (x : ScalarLoad), x.Registered table ∧ pc = x.pc ∧ off+x.bits/8 ≤ 64 ∧
      ∀ r : RamState, x.addr r = stackPtr r + BitVec.ofNat 64 off) ∨
    RegisterEffect.Registered table pc 0x20016682 .keep
  keepRSP : ∀ pc ∈ Copy.rows.map _root_.Crypto.BlockRow.pc,
    ∃ row, table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components

theorem keyOutputRows : KeyOutputRows HkdfBody.table := by
  constructor
  · intro pc site
    have allRows : (Copy.rows.map _root_.Crypto.BlockRow.pc).all (fun p => decide
        (moveAt p = true ∨ p ∈ outputLoads.map (·.2.pc) ∨ p = 0x2001667f)) = true := by decide +kernel
    rcases of_decide_eq_true (List.all_eq_true.mp allRows pc site) with store | load | rfl
    · exact .inl (registeredMove store)
    · obtain ⟨⟨off,x⟩,member,rfl⟩ := List.mem_map.mp load
      obtain ⟨reg,limit,addr⟩ := loadRows member
      exact .inr (.inl ⟨off,x,reg,rfl,limit,addr⟩)
    · exact .inr (.inr (by check_register_row))
  · intro pc site
    simp only [Copy.rows, List.map_cons, List.map_nil, _root_.Crypto.BlockRow.ofStep,
      List.mem_cons, List.not_mem_nil, or_false] at site
    rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows

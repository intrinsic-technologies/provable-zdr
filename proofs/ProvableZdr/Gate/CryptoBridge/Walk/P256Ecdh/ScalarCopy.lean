import P256.Proofs.EcdhWrapper.Copy.Compose
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import ProvableZdr.Gate.CryptoBridge.Walk.TracedMove
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

set_option maxHeartbeats 1600000 in
private theorem inputCopyRows : _root_.Crypto.BlockRow.Checked table.guardedRamWrites? Copy.runRows := by
  check_block_rows Copy.runRows

private theorem input_effect {s : RamState} {a : BitVec 64} (written : _root_.Crypto.WritesByte (Copy.effect s).writes a) :
    (Component.mem (stackPtr s + 112) 32).Covers a := by
  obtain ⟨w, member, hit⟩ := written
  simp only [Copy.effect, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Write.component_reg, Write.component_mem, Nat.reduceDiv] at hit
  all_goals try exact hit.elim
  · exact memWordWithin (off := 2) (width := 1) (by decide) hit
  · exact memWordWithin (off := 0) (width := 2) (by decide) hit
  · exact memWordWithin (off := 7) (width := 8) (by decide) hit
  · exact memWordWithin (off := 15) (width := 8) (by decide) hit
  · exact memWordWithin (off := 23) (width := 8) (by decide) hit
  · exact memWordWithin (off := 31) (width := 1) (by decide) hit
  · exact memWordWithin (off := 3) (width := 4) (by decide) hit

private theorem EcdhRead.slice {s r} {v : EntryView s r} {addr size} (read : EcdhRead v addr size)
    (off width : Nat) (fits : off + width ≤ size) : EcdhRead v (addr + BitVec.ofNat 64 off) width := by
  have small := read.1.low
  refine ⟨⟨?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64), Nat.mod_eq_of_lt (by omega)]
    omega
  · simpa only [BitVec.ofNat_add, BitVec.add_assoc] using read.1.mem (off+j) (by omega)
  · simpa only [BitVec.ofNat_add, BitVec.add_assoc] using read.2 (off+j) (by omega)

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

set_option maxHeartbeats 1600000 in
include v rc ep call machine valid fp src in
/-- Save the output pointer and capacity, then copy the 32 scalar bytes into the stack
slot at entry RSP minus 392, using the seven actual loads and seven actual stores. -/
theorem ecdh_scalar_copy {s} (obs : ecdhOp.observed e.after args) (at23 : EcdhAt v 23 0x106830)
    (path : Advances (returnBoundary initial) 23 initial s) (stage : GuardedEntry initial s args.1) :
    ∃ u t, (Copy.setupEffect s).Holds s u ∧ Copy.CopyResult (returnBoundary initial) args.1 u t 0x10687d ∧
      Advances (returnBoundary initial) 40 initial t ∧ EcdhAt v 40 0x10687d := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  obtain ⟨u,three,setup,ready,loaded,pre⟩ := copy_setup_from_guarded machine.1 machine.2 raw stage
  have kept : AgreesExcept [.reg 13,.mem (stackPtr s+32) 8,.mem (stackPtr s+40) 8,.rip] s u := by
    simpa [Copy.setupEffect,Effect.components,Write.component,Operand.component] using setup.agrees
  have sp : stackPtr u = stackPtr initial-504 := (kept.read (n := 64) (r := 4) (by simp)).trans stage.rsp
  have data : u.regValue .rax = memLoad initial.external (initial.regValue .rdi) 64 :=
    (kept.read (n := 64) (r := 0) (by simp)).trans stage.sourceAddress
  have at24 : EcdhAt v 24 0x106833 := at23.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have start : StackPush.Located table _ _ _ _ _ _ 23 GuardOp.live 0x106830 504 :=
    ⟨at23.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial 23
      (fun r => r.RIP = 0x106830 ∧ stackPtr r = stackPtr initial-504) from ⟨s,path,stage.rip,stage.rsp⟩).atState here.rawAdvances.1⟩
  have p24 := RegisterEffect.AtPC.withStack src start at24 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have pages : (Stack.region initial 4104).Avoids InPageTables :=
    fun a hit bad => call_stack_avoids raw a hit (.inr bad)
  have p25 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x106833,5,.sib 4 none 0 (.d8 32),64,.move (.reg 1)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p24
    (displacement := 32) (offset := 472) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have p26 := RegisterEffect.AtPC.stackMoveAtDepth key v rc ep call machine valid fp src
    ⟨0x106838,5,.sib 4 none 0 (.d8 40),64,.move (.reg 8)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) p25
    (displacement := 40) (offset := 464) (fun _ => rfl) rfl rfl rfl
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ pages (by decide) (by decide)
  have at26 : EcdhAt v 26 0x10683d := ⟨p26.paired, fun here => (p26.position here).1⟩
  have entry := path.trans three
  obtain ⟨t,fourteen,trace,copied⟩ := copy_correct_checked ready loaded outside pre _ inputCopyRows
  have target : stackPtr u + 112 = stackPtr initial - 392 := by
    rw [sp]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have bounds := trace.mono fun a written =>
    stackBytesInsideEntry (im := .p256) .ecdh v (stackOfValid .ecdh valid) (offset := 392) (bytes := 32)
      (by decide) (by decide) (target ▸ input_effect written)
  obtain ⟨_,_,input⟩ := ecdh_input_reads v fp valid obs 0 args.1 rfl
  have size := ((arguments_iff args.1 args.2).mp raw.argumentsValid).1
  simp only [Nat.mul_zero, BitVec.add_zero, size] at input
  let address := memLoad initial.external (initial.regValue .rdi) 64
  have source26 {r p k} (here : EcdhReach v 26 r p k) : r.regValue .rax = address :=
    (show _root_.Crypto.RawPrefix (returnBoundary initial) initial 26 (fun r => r.regValue .rax = address)
      from ⟨u,entry,data⟩).atState here.rawAdvances.1
  have at27 : EcdhAt v 27 0x106841 := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x10683d,4,.base 0 (.d8 2),8,1⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) at26
    (input.slice 2 1 (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 2) (source26 here))
  have source27 {r p k} (here : EcdhReach v 27 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at26 at27 0 source26 rfl (fun _ => of_decide_eq_true rfl) here
  have at28 : EcdhAt v 28 0x106845 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src
    entry bounds (j := 1) (by decide) ⟨0x106841, 4, (.sib 4 none 0 (.d8 0x72)), 8, .move (.reg 1)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl at27
  have source28 {r p k} (here : EcdhReach v 28 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at27 at28 0 source27 rfl (fun _ => of_decide_eq_true rfl) here
  have at29 : EcdhAt v 29 0x106848 := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x106845,3,.base 0 .none,16,1⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) at28
    (input.slice 0 2 (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 0) (source28 here))
  have source29 {r p k} (here : EcdhReach v 29 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at28 at29 0 source28 rfl (fun _ => of_decide_eq_true rfl) here
  have at30 : EcdhAt v 30 0x10684d := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src
    entry bounds (j := 3) (by decide) ⟨0x106848, 5, (.sib 4 none 0 (.d8 0x70)), 16, .move (.reg 1)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl at29
  have source30 {r p k} (here : EcdhReach v 30 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at29 at30 0 source29 rfl (fun _ => of_decide_eq_true rfl) here
  have at31 : EcdhAt v 31 0x106850 := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x10684d,3,.base 0 (.d8 3),32,1⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) at30
    (input.slice 3 4 (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 3) (source30 here))
  have source31 {r p k} (here : EcdhReach v 31 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at30 at31 0 source30 rfl (fun _ => of_decide_eq_true rfl) here
  have at32 : EcdhAt v 32 0x106854 := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x106850,4,.base 0 (.d8 7),64,2⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) at31
    (input.slice 7 8 (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 7) (source31 here))
  have source32 {r p k} (here : EcdhReach v 32 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at31 at32 0 source31 rfl (fun _ => of_decide_eq_true rfl) here
  have at33 : EcdhAt v 33 0x106859 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src
    entry bounds (j := 6) (by decide) ⟨0x106854, 5, (.sib 4 none 0 (.d8 0x77)), 64, .move (.reg 2)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl at32
  have source33 {r p k} (here : EcdhReach v 33 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at32 at33 0 source32 rfl (fun _ => of_decide_eq_true rfl) here
  have at34 : EcdhAt v 34 0x10685d := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x106859,4,.base 0 (.d8 15),64,2⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) at33
    (input.slice 15 8 (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 15) (source33 here))
  have source34 {r p k} (here : EcdhReach v 34 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at33 at34 0 source33 rfl (fun _ => of_decide_eq_true rfl) here
  have at35 : EcdhAt v 35 0x106862 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src
    entry bounds (j := 8) (by decide) ⟨0x10685d, 5, (.sib 4 none 0 (.d8 0x7f)), 64, .move (.reg 2)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl at34
  have source35 {r p k} (here : EcdhReach v 35 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at34 at35 0 source34 rfl (fun _ => of_decide_eq_true rfl) here
  have at36 : EcdhAt v 36 0x106866 := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x106862,4,.base 0 (.d8 23),64,2⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) at35
    (input.slice 23 8 (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 23) (source35 here))
  have source36 {r p k} (here : EcdhReach v 36 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at35 at36 0 source35 rfl (fun _ => of_decide_eq_true rfl) here
  have at37 : EcdhAt v 37 0x10686e := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src
    entry bounds (j := 10) (by decide) ⟨0x106866, 8, (.sib 4 none 0 (.d32 0x87)), 64, .move (.reg 2)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl at36
  have source37 {r p k} (here : EcdhReach v 37 r p k) : r.regValue .rax = address :=
    ecdh_keep_register v src at36 at37 0 source36 rfl (fun _ => of_decide_eq_true rfl) here
  have at38 : EcdhAt v 38 0x106872 := ecdh_load_at v rc ep call machine valid fp src
    ⟨0x10686e,4,.base 0 (.d8 31),8,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) at37
    (input.slice 31 1 (by decide)) (fun here => congrArg (· + BitVec.ofNat 64 31) (source37 here))
  have at39 : EcdhAt v 39 0x106879 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src
    entry bounds (j := 12) (by decide) ⟨0x106872, 7, (.sib 4 none 0 (.d32 0x8f)), 8, .move (.reg 0)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl at38
  have at40 : EcdhAt v 40 0x10687d := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src
    entry bounds (j := 13) (by decide) ⟨0x106879, 4, (.sib 4 none 0 (.d8 0x73)), 32, .move (.reg 1)⟩
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl at39
  exact ⟨u,t,setup,copied,entry.trans fourteen,at40⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body

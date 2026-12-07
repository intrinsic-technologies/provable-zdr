import ProvableZdr.Gate.CryptoBridge.Walk.PublicArguments
import ProvableZdr.Gate.CryptoBridge.Walk.P256Payload
import ProvableZdr.Gate.CryptoBridge.Walk.TracedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.TracedMove
import ProvableZdr.Gate.CryptoBridge.Walk.StackBounds
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import P256.Proofs.PublicKeyWrapper.Entry

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.PublicKeyWrapper P256.Proofs.PublicKeyWrapper.Entry
attribute [local instance] bodyBindings

private abbrev frame (e : Edge) := Wrapper.publicKey.writeFootprint (CryptoImage.p256.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem bufferWrites {s a} (hit : _root_.Crypto.WritesByte (Copy.effect s).writes a) :
    (Component.mem (stackPtr s + 136) 32).Covers a := by
  obtain ⟨wr,mem,h⟩ := hit
  simp only [Copy.effect,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Write.component_reg,Write.component_mem,Nat.reduceDiv] at h
  all_goals first | exact h.elim | exact memWordWithin (by decide) h

/-- The fourteen-instruction public-key copy pairs every unaligned input
load and every evaluated stack store before the scalar decoder starts. -/
theorem publicCopied {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ t, Advances (returnBoundary initial) 37 initial t ∧ DecoderEntry initial t input ∧ PublicAt v 37 0x101dcf := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  obtain ⟨s,path,entryState,p0⟩ := publicArguments v rc ep call entry machine valid obs fp src
  have raw := valid.choose_spec
  have pre := guarded_copy_pre raw entryState
  obtain ⟨_,_,_,_,_,rawTrace⟩ := Copy.run_checked _ (outer_boundary raw machine.2 machine.1) input _
    (by check_block_rows Copy.runRows : _root_.Crypto.BlockRow.Checked table.guardedRamWrites? Copy.runRows)
    s entryState.ready (programText_slice (programLoaded_codeIn entryState.loaded) 0x1d80 Copy.bytes
      (by decide) (by decide +kernel)) pre
  have addr : stackPtr s + 136 = stackPtr initial - 208 := by
    rw [entryState.rsp]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have trace := rawTrace.mono fun a hit =>
    stackBytesInsideEntry (im := .p256) .publicKey v (stackOfValid .publicKey valid) (offset := 208) (bytes := 32)
      (by decide) (by decide) (addr ▸ bufferWrites hit)
  have watched := singletonPayloadWatch v fp raw obs.1.2.1 entryState.sourceAddress entryState.sourceBounded
  let Origin (j : Nat) := ∀ {r p k}, KeyReach table (frame e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after j r p k → r.regValue .rcx = s.regValue .rcx
  have o0 : Origin 23 := by
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    rfl
  have keep {j pc next} (first : PublicAt v j pc) (last : PublicAt v (j+1) next) (old : Origin j)
      (kept : ∃ row, table.lookup pc.toNat = some row ∧ ∀ k, Component.reg 1 ∉ (row.effect k).components) :
      Origin (j+1) := fun here => RegisterEffect.AtPC.keepRegister (reg := 1) src first last old kept here
  have load {j off} (short : j < 14) (x : ScalarLoad) (row : x.Registered table)
      (whereAt : ∀ r : RamState, x.addr r = r.regValue .rcx + BitVec.ofNat 64 off)
      (fits : off + x.bits/8 ≤ 32) (first : PublicAt v (23+j) x.pc) (origin : Origin (23+j)) :
      PublicAt v (23+j+1) (x.pc + BitVec.ofNat 64 x.length) := by
    apply RegisterEffect.AtPC.loadFromTrace key v rc ep call machine valid fp src path trace short x row first
    intro r p k here i hi
    rw [whereAt,origin here,BitVec.add_assoc,← BitVec.ofNat_add]
    apply watched
    rw [obs.2.1]
    omega
  have p1 := load (j := 0) (off := 2) (by decide) ⟨0x101d80,4,.base 1 (.d8 2),8,0⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) (by decide) p0 o0
  have o1 : Origin 24 := keep p0 p1 o0 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p2 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 1) (by decide)
    ⟨0x101d84,7,.sib 4 none 0 (.d32 138),8,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p1
  have o2 : Origin 25 := keep p1 p2 o1 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p3 := load (j := 2) (off := 0) (by decide) ⟨0x101d8b,3,.base 1 .none,16,0⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) (by decide) p2 o2
  have o3 : Origin 26 := keep p2 p3 o2 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p4 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 3) (by decide)
    ⟨0x101d8e,8,.sib 4 none 0 (.d32 136),16,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p3
  have o4 : Origin 27 := keep p3 p4 o3 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p5 := load (j := 4) (off := 3) (by decide) ⟨0x101d96,3,.base 1 (.d8 3),32,0⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) (by decide) p4 o4
  have o5 : Origin 28 := keep p4 p5 o4 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p6 := load (j := 5) (off := 7) (by decide) ⟨0x101d99,4,.base 1 (.d8 7),64,2⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) (by decide) p5 o5
  have o6 : Origin 29 := keep p5 p6 o5 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p7 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 6) (by decide)
    ⟨0x101d9d,8,.sib 4 none 0 (.d32 143),64,.move (.reg 2)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p6
  have o7 : Origin 30 := keep p6 p7 o6 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p8 := load (j := 7) (off := 15) (by decide) ⟨0x101da5,4,.base 1 (.d8 15),64,2⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) (by decide) p7 o7
  have o8 : Origin 31 := keep p7 p8 o7 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p9 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 8) (by decide)
    ⟨0x101da9,8,.sib 4 none 0 (.d32 151),64,.move (.reg 2)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p8
  have o9 : Origin 32 := keep p8 p9 o8 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p10 := load (j := 9) (off := 23) (by decide) ⟨0x101db1,4,.base 1 (.d8 23),64,2⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) (by decide) p9 o9
  have o10 : Origin 33 := keep p9 p10 o9 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p11 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 10) (by decide)
    ⟨0x101db5,8,.sib 4 none 0 (.d32 159),64,.move (.reg 2)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p10
  have o11 : Origin 34 := keep p10 p11 o10 ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have p12 := load (j := 11) (off := 31) (by decide) ⟨0x101dbd,4,.base 1 (.d8 31),8,1⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl) (by decide) p11 o11
  have p13 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 12) (by decide)
    ⟨0x101dc1,7,.sib 4 none 0 (.d32 167),8,.move (.reg 1)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p12
  have p14 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 13) (by decide)
    ⟨0x101dc8,7,.sib 4 none 0 (.d32 139),32,.move (.reg 0)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl p13
  obtain ⟨t,toT,decoded⟩ := entry_correct_exact machine.1 machine.2 raw
  exact ⟨t,toT,decoded,p14⟩

end ProvableZdr.Gate.CryptoBridge.P256Body

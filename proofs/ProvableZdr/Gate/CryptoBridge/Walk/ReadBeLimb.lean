import P256.Proofs.ReadBe.Loop
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeEntry
import ProvableZdr.Gate.CryptoBridge.Walk.StackStore
import ProvableZdr.Gate.CryptoBridge.Walk.IndirectSites

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

abbrev SecretAt {e : Edge} {r} (v : EntryView e.after r) (tick : Nat) (pc : BitVec 64)
    (flags : StatusFlag → Prop := GuardOp.live) :=
  RegisterEffect.AtPC table (Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
    (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary r) v.watch r (runnerRAM v) e.after tick pc flags

private abbrev zeroSlot : ScalarStore := ⟨0x119161,9,.sib 4 none 0 (.d8 16),64,.move (.imm 0)⟩
private abbrev allFlags : StatusFlag → Prop := fun _ => True
theorem readBeArgumentRows : RegisterEffect.Sequence table 8 0x119110 GuardOp.live 0x11912b GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x119113) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x119116) (after := GuardOp.live) (action := .write allFlags)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x119119) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11911c) (after := GuardOp.live) (action := .write allFlags)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x11911f) (after := GuardOp.live) (action := .write allFlags)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x119124) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x119127) (after := GuardOp.live) (action := .write allFlags)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (target := 0x11912b) (after := GuardOp.live) (action := .write allFlags)
    (by check_register_row) (fun _ _ => trivial)
  exact .stop

/-- For each of the four limbs, execute the seven head instructions, eight
argument instructions, and the indirect memcpy CALL on all three machines. -/
theorem readBe_limb_call {h e ret state initial input b t tick limb}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (base : SecretAt v tick 0x11914e) (path : Advances (returnBoundary initial) tick initial t)
    (rsp : stackPtr b = stackPtr initial - 224)
    (marks : P256.Proofs.ReadBe.LimbCopyPath b t (returnBoundary initial) limb) :
    SecretAt v (tick+16) 0x11c930 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨_, _, run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_, _, src⟩ := keyCursorAtCall .secretKey input key v rc ep call machine valid fp run
  have stack := stackOfValid .secretKey valid
  have pages : (Stack.region initial 560).Avoids P256.Spec.Program.Routines.InPageTables := by
    obtain ⟨_, raw⟩ := valid
    exact fun a hit inTable => call_stack_avoids raw a hit (.inr inTable)
  have cmp : SecretAt v (tick+1) 0x119152 := base.step key v rc ep call machine valid fp src
    (action := .write allFlags) (by check_register_row) (fun _ _ => trivial)
  have mov : SecretAt v (tick+2) 0x119157 := cmp.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have cmov : SecretAt v (tick+3) 0x11915b := mov.guard key v rc ep call machine valid fp src
    (op := .cmov64 2 0 13) (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl) (fun _ => rfl)
  have size : SecretAt v (tick+4) 0x11915e := cmov.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have neg : SecretAt v (tick+5) 0x119161 := size.step key v rc ep call machine valid fp src
    (action := .write allFlags) (by check_register_row) (fun _ _ => trivial)
  have cleared : SecretAt v (tick+6) 0x11916a := by
    apply RegisterEffect.AtPC.stackMove64 key v rc ep call machine valid fp src zeroSlot neg
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl (offset := 280) _ pages (by decide) (by decide)
    obtain ⟨q, five, _, slot⟩ := marks.clear
    refine ⟨q, path.trans five, ?_⟩
    change stackPtr q + 16 = _
    rw [slot, P256.Proofs.ReadBe.frameBase_add16, rsp, BitVec.sub_sub]
    rfl
  have branch : SecretAt v (tick+7) 0x119110 := by
    apply cleared.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 5) 2 ((0xa4 : BitVec 8).signExtend 64))
      (GuardOp.register rfl ⟨by decide, by decide⟩ rfl rfl)
    obtain ⟨q, seven, ip⟩ := marks.arguments
    exact ⟨q, path.trans seven, ip⟩
  have arguments : SecretAt v (tick+15) 0x11912b :=
    RegisterEffect.Sequence.run (tick := tick+7) key v rc ep call machine valid fp src readBeArgumentRows branch
  obtain ⟨raw, fifteen, setup⟩ := marks.caller
  have actual := path.trans fifteen
  apply arguments.advance src
  intro r p k here i
  have eq : r = raw := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans actual))
  subst raw
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  have addr : pushAddr r = stackPtr initial - 304 := by
    rw [pushAddr, setup.frame.rsp, P256.Proofs.ReadBe.frameBase, rsp, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have write := stack_sub_writable8 stack pages (offset := 304) (by decide) (by decide)
  have mem := writable_of_grow write (fun a => (here.backed a).1)
  have data : DataWritable r (pushAddr r) 8 := addr ▸ ⟨mem.low,mem.mem,mem.tables⟩
  obtain ⟨row,word,_⟩ := IndirectCall.p256_checked (s := ⟨0x11912b,0xeb3c7,0x11c930⟩) (by decide)
  obtain ⟨t,q,u,owned,ready,ip,_⟩ := IndirectCall.reached key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (arguments.rip here)) word (arguments.paired.2 here) data
    (fun a hit => stackBytesInsideEntry (im := .p256) .secretKey v stack (offset := 304) (bytes := 8)
      (by decide) (by decide) (addr ▸ hit)) i
  exact ⟨t,q,u,owned,ready,ip⟩

end ProvableZdr.Gate.CryptoBridge.P256Body

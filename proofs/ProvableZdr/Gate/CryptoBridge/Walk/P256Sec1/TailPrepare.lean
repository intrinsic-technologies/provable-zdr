import P256.Proofs.Sec1.Wrapper.Success.Tail.Prepare
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.DiscardFlags
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SetCondition
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

private abbrev lengthLoad : ScalarLoad := ⟨0x1018af,8,.abs (some 1) 3 0x202460,64,15⟩

include v rc ep call machine valid fp src in
private theorem lengthLookup {tick a} (base : Sec1At v tick 0x1018af) (path : Advances (returnBoundary initial) tick initial a)
    (cx : a.regValue .rcx = 4) : Sec1At v (tick+1) 0x1018b7 := by
  have read := Success.Tail.length_table_readable valid.choose_spec.programLoaded 4 (.inr rfl)
  apply base.advance src
  intro r p k here i
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
  subst a
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have addr : lengthLoad.addr r = 0x202480 := by
    change (r.regValue .rcx <<< 3) + 0x202460 = _
    rw [cx]
    rfl
  have mem : MemReadable r (lengthLoad.addr r) 8 := addr ▸ readable_of_grow read (fun a => (here.backed a).1)
  have watch (j : Nat) (hj : j < 8) : v.watch (lengthLoad.addr r + BitVec.ofNat 64 j) := by
    rw [addr]
    have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    apply fp.ram
    · rw [BitVec.toNat_add_of_lt (by rw [small]; change 0x202480 + j < _; omega),small]
      change 0x202480+j < _; omega
    · right
      rw [BitVec.toNat_add_of_lt (by rw [small]; change 0x202480 + j < _; omega),small]
      change 0x3000 ≤ 0x202480+j; omega
    · exact read.mem j hj
  have rd := base.paired.2 here
  have reg : lengthLoad.Registered table := ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  obtain ⟨t,q,u,owned,rt,rq,ru,big,small,held⟩ := ScalarLoad.reached (w := .sec1) (by decide)
    v rc ep call machine valid fp src here reg (cur.fullCPU.rip.symm.trans (base.rip here)) mem watch rd.flags rd.shadowFlags
    rd.ram rd.shadow rd.kernel i
  exact ⟨t,q,u,owned,⟨rt,rq,ru,big,small⟩,held.rip⟩

include v rc ep call machine valid fp src in
/-- Dispatch on the encoded tag, read its measured length, check the caller
capacity and set up the output copy. -/
theorem sec1_tail_prepare {tick s live x y} (base : Sec1At v tick 0x101870 live)
    (path : Advances (returnBoundary initial) tick initial s) (st : ReturnState initial s)
    (model : P256.Spec.Points.decodePublicKey input = some (.affine x y))
    (ip : s.RIP = 0x101870) (output : s.regValue .rbx = initial.regValue .rcx)
    (capacity : s.regValue .r14 = initial.regValue .r8)
    (bytes : (MemoryRegion.mk (stackPtr initial - 232).toNat 65).HasBytes s.external
      (P256.Spec.Points.encode (.affine x y))) :
    ∃ t, Advances (returnBoundary initial) (tick+15) initial t ∧ Sec1At v (tick+15) 0x1018cd ∧
      ReturnState initial t ∧ t.RIP = 0x1018cd ∧ t.regValue .rdi = initial.regValue .rcx + 8 ∧
      t.regValue .rsi = stackPtr initial - 232 ∧ t.regValue .rdx = 65 ∧ t.regValue .r15 = 65 ∧
      AgreesExcept [.reg 0,.reg 1,.reg 2,.reg 6,.reg 7,.reg 15,.flags,.rip] s t := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  obtain ⟨⟨a,seven,pcA,cx⟩,⟨c,twelve,pcC⟩,t,fifteen,result⟩ := Success.Tail.prepare_exact raw model st
    (outer_boundary raw machine.2 machine.1) ip output capacity bytes
  have p1 : Sec1At v (tick+1) 0x101874 live := RegisterEffect.AtPC.stackLoad key v rc ep call machine valid fp src
    ⟨0x101870,4,.sib 4 none 0 .none,8,1⟩ base (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)
    ⟨s,path,(BitVec.add_zero _).trans st.rsp⟩ (by decide : 232 ≤ Wrapper.sec1.stackBudget) (by decide)
  have p2 : Sec1At v (tick+2) 0x101878 := p1.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have p3 : Sec1At v (tick+3) 0x10187b := p2.setConditionByte key v rc ep call machine valid fp src
    (cc := 2) (dst := 0) rfl rfl rfl rfl (by decide) rfl
  have p4 : Sec1At v (tick+4) 0x10187d := p3.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p5 : Sec1At v (tick+5) 0x10187f (fun _ => False) := p4.discardFlags key v rc ep call machine valid fp src
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
  have p6 : Sec1At v (tick+6) 0x101881 := p5.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ hf => hf)
  have p7 := p6.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 5) 2 0x2c)
    (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨a,path.trans seven,pcA⟩
  have p8 := lengthLookup v rc ep call machine valid fp src p7 (path.trans seven) cx
  have p9 : Sec1At v (tick+9) 0x1018ba := p8.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p10 : Sec1At v (tick+10) 0x1018be := p9.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have p11 : Sec1At v (tick+11) 0x1018c1 := p10.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have p12 := p11.guardTo key v rc ep call machine valid fp src (op := .branch (.conditional 7) 2 0x27)
    (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨c,path.trans twelve,pcC⟩
  have p13 : Sec1At v (tick+13) 0x1018c7 := p12.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p14 : Sec1At v (tick+14) 0x1018ca := p13.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have p15 : Sec1At v (tick+15) 0x1018cd := p14.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact ⟨t,path.trans fifteen,p15,result⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body

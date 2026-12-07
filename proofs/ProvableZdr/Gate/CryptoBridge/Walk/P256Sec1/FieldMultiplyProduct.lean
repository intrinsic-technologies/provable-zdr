import ProvableZdr.Gate.CryptoBridge.Walk.FieldMultiplyEntry
import ProvableZdr.Gate.CryptoBridge.Walk.SchoolbookMultiply
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import P256.Proofs.Field.Montgomery.Wrapper.Copy
import P256.Proofs.Field.Montgomery.Wrapper.Schoolbook

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Montgomery P256.Proofs.Field.Montgomery.Wrapper
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)
open scoped StackBlock
attribute [local instance] bodyBindings

local macro "product_copy " base:term : tactic => `(tactic| (
  stack_load ⟨($base + 0),5,.sib 4 none 0 (.d8 88),64,0⟩ at 88
  stack_store ⟨($base + 5),5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩ at 24
  stack_load ⟨($base + 10),5,.sib 4 none 0 (.d8 80),64,0⟩ at 80
  stack_store ⟨($base + 15),5,.sib 4 none 0 (.d8 16),64,.move (.reg 0)⟩ at 16
  stack_load ⟨($base + 20),5,.sib 4 none 0 (.d8 64),64,0⟩ at 64
  stack_load ⟨($base + 25),5,.sib 4 none 0 (.d8 72),64,1⟩ at 72
  stack_store ⟨($base + 30),5,.sib 4 none 0 (.d8 8),64,.move (.reg 1)⟩ at 8
  stack_store ⟨($base + 35),4,.sib 4 none 0 .none,64,.move (.reg 0)⟩ at 0
  stack_load ⟨($base + 39),5,.sib 4 none 0 (.d8 120),64,0⟩ at 120
  stack_store ⟨($base + 44),5,.sib 4 none 0 (.d8 56),64,.move (.reg 0)⟩ at 56
  stack_load ⟨($base + 49),5,.sib 4 none 0 (.d8 112),64,0⟩ at 112
  stack_store ⟨($base + 54),5,.sib 4 none 0 (.d8 48),64,.move (.reg 0)⟩ at 48
  stack_load ⟨($base + 59),5,.sib 4 none 0 (.d8 104),64,0⟩ at 104
  stack_store ⟨($base + 64),5,.sib 4 none 0 (.d8 40),64,.move (.reg 0)⟩ at 40
  stack_load ⟨($base + 69),5,.sib 4 none 0 (.d8 96),64,0⟩ at 96
  stack_store ⟨($base + 74),5,.sib 4 none 0 (.d8 32),64,.move (.reg 0)⟩ at 32
  stack_reg ($base + 82)
  stack_reg ($base + 87)
  stack_reg ($base + 90)
  exact .stop))

private theorem productCopy (square : Bool) : StackBlock table 136 280 19 (if square then 0x113823 else 0x1138b3) (if square then 0x11387d else 0x11390d) := by
  cases square
  · product_copy (0x1138b3 : BitVec 64)
  · product_copy (0x113823 : BitVec 64)

theorem productOfEntry (square : Bool) {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s child a b pc rightReg}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) pc 32 32 280)
    (stack : ∀ a, (Stack.region s 280).Contains a → p256Owned w e a)
    (eight : Advances (returnBoundary initial) 8 s child)
    (entry : SchoolbookEntry s child (returnBoundary initial) rightReg (if square then 0x113823 else 0x1138b3))
    (left : v.Covers (registerRegion child .rsi 32)) (right : v.Covers (registerRegion child .rcx 32))
    (ha : Nat256At child (child.regValue .rsi) a) (hb : Nat256At child (child.regValue .rcx) b)
    (atChild : P256At image v (tick+8) 0x11c960 (fun _ => False)) :
    ∃ u, Advances (returnBoundary initial) 182 s u ∧ FrameState s u ∧ u.RIP = (if square then 0x11387d else 0x11390d) ∧
      u.regValue .rsi = scratch s ∧ u.regValue .rdx = scratch s + 32 ∧ u.regValue .rdi = s.regValue .rdi ∧
      Bytes u.external (scratch s) 64 (fun i => UInt8.ofNat ((a*b)/256^i%256)) ∧
      P256At image v (tick+182) (if square then 0x11387d else 0x11390d) (fun _ => False) := by
  let key := p256Key image
  have atProduct := FieldWalk.schoolbookMultiply image v rc ep call machine valid fp src (entered.trans eight)
    entry.pre left right
    (fun a hit => stack a (nestedSubframe pre.stack (depth := 144) entry.rsp (by decide) hit))
    (fun a hit => stack a (nestedRegisterRegion pre.stack (offset := 72) entry.destination (by decide) (by decide) hit))
    atChild
  rw [entry.returnAddress] at atProduct
  obtain ⟨t,run,st,ip,bytes⟩ := schoolbook_of_entry_exact pre entry eight ha hb
  obtain ⟨u,nineteen,stU,effect⟩ := copy_stage_exact square pre st ip
  have copied := StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack stack
    (pre.avoids _ (by simp)) (by decide) (by decide)
    (forWrapper image (fun tbl => StackBlock tbl 136 280 19 (if square then 0x113823 else 0x1138b3) (if square then 0x11387d else 0x11390d)) (productCopy square)) (by omega)
    ⟨atProduct,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans run)); exact st.rsp⟩
  exact ⟨u,run.trans nineteen,stU,effect.rip,effect.writes.2.2.2.1.trans st.rsp,
    effect.writes.2.2.1.trans (congrArg (fun a : BitVec 64 => a+32) st.rsp),
    effect.writes.2.2.2.2.1.trans st.rbx,fun i hi => (copy_bytes_at pre st effect i hi).trans (bytes i hi),copied.atPC⟩

theorem fieldMultiplyProduct {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s a b}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s) (pre : MultiplyPre s (returnBoundary initial))
    (left : v.Covers (registerRegion s .rsi 32)) (right : v.Covers (registerRegion s .rdx 32))
    (stack : ∀ x, (Stack.region s 280).Contains x → p256Owned w e x)
    (ha : Nat256At s (s.regValue .rsi) a) (hb : Nat256At s (s.regValue .rdx) b)
    (base : P256At image v tick 0x113890 (fun _ => False)) :
    ∃ u, Advances (returnBoundary initial) 182 s u ∧ FrameState s u ∧ u.RIP = 0x11390d ∧
      u.regValue .rsi = scratch s ∧ u.regValue .rdx = scratch s + 32 ∧ u.regValue .rdi = s.regValue .rdi ∧
      Bytes u.external (scratch s) 64 (fun i => UInt8.ofNat ((a*b)/256^i%256)) ∧
      P256At image v (tick+182) 0x11390d (fun _ => False) := by
  obtain ⟨child,eight,entry,atChild⟩ := fieldMultiplyEntry image v rc ep call machine valid fp src entered pre stack base
  have lx : registerRegion child .rsi 32 = registerRegion s .rsi 32 := by
    unfold registerRegion; rw [entry.left]
  have ry : registerRegion child .rcx 32 = registerRegion s .rdx 32 := by
    unfold registerRegion; rw [entry.right]
  have saved := entered_state pre.toCalleePre entry
  exact productOfEntry false image v rc ep call machine valid fp src entered pre.toCalleePre stack eight entry
    (lx ▸ left) (ry ▸ right) (by rw [entry.left]; exact input_of_frame pre.toCalleePre saved.frame ha)
    (by rw [entry.right]; exact right_of_frame pre saved.frame hb) atChild

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1

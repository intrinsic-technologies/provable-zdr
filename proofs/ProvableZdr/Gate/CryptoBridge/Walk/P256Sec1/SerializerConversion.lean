import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerLimb
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerRounds
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedStore
import ProvableZdr.Gate.CryptoBridge.Walk.ArithmeticLoad
import P256.Proofs.Sec1Serialize.Conversion

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1Serialize P256.Proofs.Sec1Serialize.Conversion
attribute [local instance] bodyBindings

section
variable {h e ret state initial f g n m first s} {w : Wrapper} {args : (operation w).1}
variable (image : (operation w).2.image = .p256) (key : (operation w).2.image ≠ .aesGcm)
  (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
  (entered : Advances (returnBoundary initial) first initial s)
  (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328) (read : v.Covers (registerRegion s .rsi 72))

include image key v rc ep call machine valid fp src entered pre read in
private theorem addLimb {tick live pc dst} (off : Nat) (within : off+8 ≤ 72)
    (start : InputAt w key v tick pc live 14 (s.regValue .rsi)) (past : first ≤ tick)
    (measured : ArithmeticLoad.Registered table ⟨pc,4,.base 14 (.d8 (BitVec.ofNat 8 off)),64,dst⟩ .add)
    (address : ∀ r : RamState, (ScalarLoad.mk pc 4 (.base 14 (.d8 (BitVec.ofNat 8 off))) 64 dst).addr r =
      BitVec.add (r.GPR[gprIndex 14]) (BitVec.ofNat 64 off))
    (keep : KeepsLimbPointer table pc) : InputAt w key v (tick+1) (pc+4) Carry 14 (s.regValue .rsi) := by
  let op : ScalarLoad := ⟨pc,4,.base 14 (.d8 (BitVec.ofNat 8 off)),64,dst⟩
  have next : BodyAt w key v (tick+1) (pc+4) Carry := by
    apply ArithmeticLoad.step key v rc ep call machine valid fp src
      (forWrapper image (fun tbl => ArithmeticLoad.Registered tbl op .add) measured) (by intro h; cases h) start.base
    intro r p k here
    rw [address,start.source here]
    exact here.regionOperand entered past pre.inputBounded pre.inputAllocated read within
  exact ⟨next,RegisterEffect.AtPC.keepRegister (reg := 14) src start.base next start.source
    (forWrapper image (fun tbl => KeepsLimbPointer tbl pc) keep)⟩

include image key v rc ep call machine valid fp src in
private theorem registerLimbs {tick pc stop len pointer} (measured : CarryBlock table len pc stop)
    (start : InputAt w key v tick pc Carry 14 pointer) : InputAt w key v (tick+len) stop Carry 14 pointer := by
  exact CarryBlock.run key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => CarryBlock tbl len pc stop) measured) start

local macro "add_row" : tactic => `(tactic| exact ArithmeticLoad.register rfl rfl rfl rfl)
local macro "keep_limb" : tactic => `(tactic| exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)

include image key v rc ep call machine valid fp src entered pre read in
theorem serializerX {j start t x live} (past : first ≤ j) (toT : Advances (returnBoundary initial) j initial t)
    (stage : Stage s start t (returnBoundary initial)) (ip : t.RIP = 0x110d88)
    (raw : P256.Proofs.Field.MontgomeryAt t (s.regValue .rsi) x) (si : t.regValue .rsi = s.regValue .rsi)
    (r14 : t.regValue .r14 = s.regValue .rsi) (base : BodyAt w key v j 0x110d88 live) :
    ∃ u, Advances (returnBoundary initial) 83 t u ∧ Stage s start u (returnBoundary initial) ∧
      u.RIP = 0x110ea5 ∧ u.regValue .rbx = canonicalLimb x 0 ∧ u.regValue .r15 = canonicalLimb x 1 ∧
      u.regValue .r12 = canonicalLimb x 2 ∧ u.regValue .r13 = canonicalLimb x 3 ∧
      u.regValue .r9 = 0xffffffff00000001 ∧ u.regValue .r14 = s.regValue .rsi ∧
      u.regValue .rdi = t.regValue .rdi ∧ u.external = t.external ∧ BodyAt w key v (j+83) 0x110ea5 Carry := by
  obtain ⟨a,ten,_,_,_,_,_,kept,p10⟩ := serializerFirstLimb image key v rc ep call machine valid fp src entered past
    toT pre read stage ip si base
  have ptr : InputAt w key v (j+10) 0x110daf (fun _ => False) 14 (s.regValue .rsi) := ⟨p10,fun here => by
    cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans ten))
    exact (kept.read (n := 64) (r := 14) (by simp [xRegisters])).trans r14⟩
  have a1 := addLimb image key v rc ep call machine valid fp src entered pre read (dst := 6) 8 (by decide) ptr
    (by omega) (by add_row) (fun _ => rfl) (by keep_limb)
  have p34 := registerLimbs image key v rc ep call machine valid fp src serializerXRoundOne a1
  have p35 := registerLimbs image key v rc ep call machine valid fp src serializerXRoundTwoStart p34
  have a2 := addLimb image key v rc ep call machine valid fp src entered pre read (dst := 8) 16 (by decide) p35
    (by omega) (by add_row) (fun _ => rfl) (by keep_limb)
  have p59 := registerLimbs image key v rc ep call machine valid fp src serializerXRoundTwo a2
  have p60 := registerLimbs image key v rc ep call machine valid fp src serializerXRoundThreeStart p59
  have a3 := addLimb image key v rc ep call machine valid fp src entered pre read (dst := 9) 24 (by decide) p60
    (by omega) (by add_row) (fun _ => rfl) (by keep_limb)
  have p83 := registerLimbs image key v rc ep call machine valid fp src serializerXRoundThree a3
  obtain ⟨u,run,st,ipU,x0,x1,x2,x3,r9,source,di,mem⟩ := convert_x_correct_exact pre stage ip raw si r14
  exact ⟨u,run,st,ipU,x0,x1,x2,x3,r9,source,di,mem,p83.base⟩

private abbrev yLoad : ScalarLoad := ⟨0x110ea5,4,.base 14 (.d8 32),64,0⟩
private abbrev savePointer : ScalarStore := ⟨0x110f80,5,.sib 4 none 0 (.d8 120),64,.move (.reg 14)⟩

include image key v rc ep call machine valid fp src entered pre read in
theorem serializerY {j start t x y} (past : first ≤ j) (toT : Advances (returnBoundary initial) j initial t)
    (inside : ∀ a, (Stack.region s 328).Contains a → outerFrame w e a)
    (stage : Stage s start t (returnBoundary initial)) (ip : t.RIP = 0x110ea5)
    (raw : P256.Proofs.Field.MontgomeryAt t (s.regValue .rsi+32) y)
    (x0 : t.regValue .rbx = canonicalLimb x 0) (x1 : t.regValue .r15 = canonicalLimb x 1)
    (x2 : t.regValue .r12 = canonicalLimb x 2) (x3 : t.regValue .r13 = canonicalLimb x 3)
    (r9 : t.regValue .r9 = 0xffffffff00000001) (r14 : t.regValue .r14 = s.regValue .rsi)
    (rdi : t.regValue .rdi = s.regValue .rdi) (mode : compressionFlag s t) (base : BodyAt w key v j 0x110ea5 Carry) :
    ∃ u, Advances (returnBoundary initial) 85 t u ∧ Stage s start u (returnBoundary initial) ∧
      u.RIP = 0x110fdc ∧ Converted u x y ∧ u.regValue .rdi = s.regValue .rdi ∧ compressionFlag s u ∧
      (Operand.mem (stackPtr s-192) : Operand 64).read u = s.regValue .rsi ∧ BodyAt w key v (j+85) 0x110fdc Carry := by
  obtain ⟨u,⟨z,toStore,spZ⟩,run,st,ipU,values,di,flag,saved⟩ :=
    convert_y_mode_marked pre stage ip raw x0 x1 x2 x3 r9 r14 rdi mode
  have ptr : InputAt w key v j 0x110ea5 Carry 14 (s.regValue .rsi) := ⟨base,fun here => by
    cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
    exact r14⟩
  have p1 := InputAt.load key v rc ep call machine valid fp src yLoad
    (forWrapper image (fun tbl => yLoad.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) ptr
    entered past pre.inputBounded pre.inputAllocated read (offset := 32) (by decide) (fun _ => rfl) (by decide)
  have p9 := registerLimbs image key v rc ep call machine valid fp src serializerYInitial p1
  have a1 := addLimb image key v rc ep call machine valid fp src entered pre read (dst := 6) 40 (by decide) p9
    (by omega) (by add_row) (fun _ => rfl) (by keep_limb)
  have p35 := registerLimbs image key v rc ep call machine valid fp src serializerYRoundOne a1
  have a2 := addLimb image key v rc ep call machine valid fp src entered pre read (dst := 8) 48 (by decide) p35
    (by omega) (by add_row) (fun _ => rfl) (by keep_limb)
  have p61 := registerLimbs image key v rc ep call machine valid fp src serializerYRoundTwo a2
  have move := stackMove key v rc ep call machine valid fp src savePointer
    (forWrapper image (fun tbl => savePointer.Registered tbl) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl))
    rfl p61.base (toT.trans toStore) entered (by omega) pre.stack (pre.avoids _ (by simp)) inside
    (offset := 192) (ScalarFrame.scalar_stack_address (frameOffset := 312) spZ (offset := 120) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have p62 : InputAt w key v (j+62) 0x110f85 Carry 14 (s.regValue .rsi) :=
    ⟨move,RegisterEffect.AtPC.keepRegister (reg := 14) src p61.base move p61.source
      (forWrapper image (fun tbl => KeepsLimbPointer tbl 0x110f80) (by keep_limb))⟩
  have a3 := addLimb image key v rc ep call machine valid fp src entered pre read (dst := 9) 56 (by decide) p62
    (by omega) (by add_row) (fun _ => rfl) (by keep_limb)
  have p85 := registerLimbs image key v rc ep call machine valid fp src serializerYRoundThree a3
  exact ⟨u,run,st,ipU,values,di,flag,saved,p85.base⟩

include image key v rc ep call machine valid fp src entered pre read in
/-- The serializer's two Montgomery reductions leave the canonical limbs in
the measured registers and save the affine point pointer for the output tag. -/
theorem serializerCoordinates {j t x y live} (past : first ≤ j) (toT : Advances (returnBoundary initial) j initial t)
    (inside : ∀ a, (Stack.region s 328).Contains a → outerFrame w e a)
    (frame : ScalarFrame.FrameState s t 65 328 312) (ip : t.RIP = 0x110d88)
    (rawX : P256.Proofs.Field.MontgomeryAt t (s.regValue .rsi) x)
    (rawY : P256.Proofs.Field.MontgomeryAt t (s.regValue .rsi+32) y) (si : t.regValue .rsi = s.regValue .rsi)
    (r14 : t.regValue .r14 = s.regValue .rsi) (rdi : t.regValue .rdi = s.regValue .rdi)
    (flag : compressionFlag s t) (base : BodyAt w key v j 0x110d88 live) :
    ∃ u, Advances (returnBoundary initial) 168 t u ∧ ScalarFrame.FrameState s u 65 328 312 ∧
      u.RIP = 0x110fdc ∧ Converted u x y ∧ u.regValue .rdi = s.regValue .rdi ∧ compressionFlag s u ∧
      (Operand.mem (stackPtr s-192) : Operand 64).read u = s.regValue .rsi ∧ BodyAt w key v (j+168) 0x110fdc Carry := by
  have st : Stage s t t (returnBoundary initial) := ⟨frame,0,by simp⟩
  obtain ⟨a,firstX,stA,ipA,x0,x1,x2,x3,r9,ptr,di,mem,pA⟩ :=
    serializerX image key v rc ep call machine valid fp src entered pre read past toT st ip rawX si r14 base
  have yA := rawY.of_bytes_eq (t := a) (destination := s.regValue .rsi+32) (by intro i hi; rw [mem])
  have flagA : compressionFlag s a := by
    change memLoad a.external _ 32 = 0
    rw [mem]
    exact flag
  obtain ⟨u,second,stU,ipU,values,out,mode,saved,paired⟩ := serializerY image key v rc ep call machine valid fp src
    entered pre read (by omega) (toT.trans firstX) inside stA ipA yA x0 x1 x2 x3 r9 ptr (di.trans rdi) flagA pA
  exact ⟨u,firstX.trans second,stU.toFrameState,ipU,values,out,mode,saved,paired⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1

import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.InputLoad
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.CanonicalSlot
import P256.Proofs.Sec1Serialize.Conversion.X.Initial

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1Serialize.Conversion
open P256.Proofs.Common.Instructions (mulHigh64)
attribute [local instance] bodyBindings

private abbrev firstLimb : ScalarLoad := ⟨0x110d88,3,.base 6 .none,64,0⟩

local macro "limb_row" : tactic =>
  `(tactic| exact RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl)

local macro "limb_step " target:term : tactic =>
  `(tactic| apply RegisterEffect.DeadBlock.cons (next := $target) (by limb_row))

private theorem firstLimbRegisters : RegisterEffect.DeadBlock table 9 0x110d8b 0x110daf := by
  limb_step 0x110d8e
  limb_step 0x110d91
  limb_step 0x110d95
  limb_step 0x110d99
  limb_step 0x110da3
  limb_step 0x110da6
  limb_step 0x110da9
  limb_step 0x110dac
  exact .last (by limb_row)

/-- Load the affine point's first limb from watched memory and pair its first
ten serializer instructions through the Montgomery product's high word. -/
theorem serializerFirstLimb {h e ret state initial f g n m first j s start t live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328)
    (read : v.Covers (registerRegion s .rsi 72)) (stage : Stage s start t (returnBoundary initial))
    (ip : t.RIP = 0x110d88) (si : t.regValue .rsi = s.regValue .rsi) (base : BodyAt w key v j 0x110d88 live) :
    ∃ u, Advances (returnBoundary initial) 10 t u ∧ Stage s start u (returnBoundary initial) ∧ u.RIP = 0x110daf ∧
      (let a := (Operand.mem (s.regValue .rsi) : Operand 64).read t
       u.regValue .rsi = a <<< 32 ∧ u.regValue .rcx = a >>> 32 ∧
       u.regValue .r9 = a * 0xffffffff00000001 ∧ u.regValue .rbx = mulHigh64 a 0xffffffff00000001) ∧
      u.regValue .r13 = 0xffffffff00000001 ∧ u.regValue .r15 = 0 ∧
      AgreesExcept xRegisters t u ∧ BodyAt w key v (j+10) 0x110daf (fun _ => False) := by
  have source : InputAt w key v j 0x110d88 live 6 (s.regValue .rsi) := ⟨base,fun here => by
    cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
    exact si⟩
  have p1 := InputAt.load key v rc ep call machine valid fp src
    firstLimb (forWrapper image (fun tbl => firstLimb.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl))
    source entered past pre.inputBounded pre.inputAllocated read (offset := 0) (by decide) (fun _ => rfl) (by decide)
  have sp {r p k} (here : KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after j r p k) : stackPtr r = stackPtr s-312 := by
    cases Option.some.inj (here.rawAdvances.1.symm.trans toT)
    exact stage.rsp
  have loc : StackAt (w := w) (key := key) v s (j+1) 0x110d8b live 312 :=
    ⟨p1.base,RegisterEffect.AtPC.keepRegister (reg := 4) src base p1.base sp
      (forWrapper image (fun tbl => RegisterEffect.PreservesStack tbl 0x110d88) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)⟩
  have rows := StackAt.deadBlock key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.DeadBlock tbl 9 0x110d8b 0x110daf) firstLimbRegisters) loc
  obtain ⟨u,ten,st,ipU,limbs,constant,zero,kept⟩ := x_initial_exact pre stage ip si
  exact ⟨u,ten,st,ipU,limbs,constant,zero,kept,rows.atPC⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1

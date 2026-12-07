import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedPush
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import P256.Proofs.Sec1Serialize.Tail.Finish.Epilogue

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1Serialize
attribute [local instance] bodyBindings

/-- Restore the serializer's six saved registers and return through the
hardware word on its entry stack. -/
theorem serializerReturn {h e ret state initial f g n m first j s t live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328)
    (inside : ∀ a, (Stack.region s 328).Contains a → outerFrame w e a)
    (toT : Advances (returnBoundary initial) j initial t) (ran : ∃ fuel, Advances (returnBoundary initial) fuel s t)
    (frame : ScalarFrame.FrameState s t 65 328 312) (ip : t.RIP = 0x1111e1) (dest : t.regValue .rbp = s.regValue .rdi)
    (base : BodyAt w key v j 0x1111e1 live) :
    ∃ u, Advances (returnBoundary initial) 9 t u ∧ CalleeResult s u (returnBoundary initial) 65 328 ∧
      u.regValue .rax = s.regValue .rdi ∧ u.external = t.external ∧
      BodyAt w key v (j+9) (returnBoundary s).rip (fun _ => False) := by
  obtain ⟨⟨a,two,spA⟩,⟨z,eight,spZ,word⟩,u,nine,result,ax,mem⟩ := serialization_epilogue_exact pre frame ran ip dest
  have p1 : BodyAt w key v (j+1) 0x1111e4 live := base.step key v rc ep call machine valid fp src (action := .keep)
    (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row)) (fun _ h => h)
  have p2 : BodyAt w key v (j+2) 0x1111eb GuardOp.live := p1.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True))
    (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row)) (fun _ _ => trivial)
  obtain ⟨p3,s3⟩ := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside p2 (len := 1) (dst := 3) (depth := 40)
    (forWrapper image (fun tbl => StackPop.Registered tbl _ 1 3) (StackRow.register rfl rfl rfl))
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans two)); exact spA) (by decide)
  obtain ⟨p4,s4⟩ := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside p3 (len := 2) (dst := 12) (depth := 32)
    (forWrapper image (fun tbl => StackPop.Registered tbl _ 2 12) (StackRow.register rfl rfl rfl)) s3 (by decide)
  obtain ⟨p5,s5⟩ := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside p4 (len := 2) (dst := 13) (depth := 24)
    (forWrapper image (fun tbl => StackPop.Registered tbl _ 2 13) (StackRow.register rfl rfl rfl)) s4 (by decide)
  obtain ⟨p6,s6⟩ := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside p5 (len := 2) (dst := 14) (depth := 16)
    (forWrapper image (fun tbl => StackPop.Registered tbl _ 2 14) (StackRow.register rfl rfl rfl)) s5 (by decide)
  obtain ⟨p7,s7⟩ := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside p6 (len := 2) (dst := 15) (depth := 8)
    (forWrapper image (fun tbl => StackPop.Registered tbl _ 2 15) (StackRow.register rfl rfl rfl)) s6 (by decide)
  obtain ⟨p8,_⟩ := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega)
    pre.stack inside p7 (len := 1) (dst := 5) (depth := 0)
    (forWrapper image (fun tbl => StackPop.Registered tbl _ 1 5) (StackRow.register rfl rfl rfl)) s7 (by decide)
  have p9 := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack inside p8
    (target := (returnBoundary s).rip) (depth := 0)
    (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x1111f5 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans eight))
      exact ⟨by simpa using spZ,word⟩) (by decide) (inProgram_low pre.returnInProgram)
  exact ⟨u,nine,result,ax,mem,nestedEntry p9⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1

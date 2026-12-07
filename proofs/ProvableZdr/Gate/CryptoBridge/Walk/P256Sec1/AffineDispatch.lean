import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Prologues
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import P256.Proofs.Sec1.Affine.Dispatch
import P256.Proofs.Sec1.Affine.Dispatch.Entry

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Affine
attribute [local instance] bodyBindings

private abbrev tagLoad : ScalarLoad := ⟨0x1100e4,3,.base 6 .none,8,0⟩

private theorem maskRows : RegisterEffect.Sequence table 4 0x1100f6 GuardOp.live 0x110102 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x1100fa) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1100fc) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1100ff) (after := GuardOp.live) (action := .write GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

private theorem tagRows : RegisterEffect.Sequence table 3 0x1100e7 GuardOp.live 0x1100f0 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x1100ea) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1100ed) (after := GuardOp.live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

/-- Both physical clients pass a 04-tagged point. Pair the comparison,
mask and branch sequence that selects its two-coordinate path. -/
theorem affineDispatchExact {h e ret state initial f g n m j s bytes live} {w : Wrapper} {args : (operation w).1}
    (image : (operation w).2.image = .p256) (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) j initial s) (base : BodyAt w key v j 0x1100d0 live)
    (pre : P256.Proofs.Sec1.AffineDecodePre s (returnBoundary initial) bytes) (tag : bytes.data[0]? = some 4)
    (read : v.Covers (registerRegion s .rsi 65)) (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a) :
    ∃ t, Advances (returnBoundary initial) 20 s t ∧ Routed s t 4 ∧ t.RIP = 0x110635 ∧
      BodyAt w key v (j+20) 0x110635 GuardOp.live := by
  obtain ⟨p7,a,toA,saved⟩ := affinePrologue image key v rc ep call machine valid fp src path base pre inside
  have fA := saved.frame pre
  obtain ⟨b,one,_,held⟩ := (mov_r64_r64_effect_step 0x1100e1 0x48 0xfb (by simp [RexWPrefix]) rfl).advances
    saved.ready (programText_slice (programLoaded_codeIn saved.loaded) 0x100e1 _ (by decide) (by decide +kernel))
    saved.rip (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x100e4 (by decide)))
  have ag : AgreesExcept [.reg 3,.rip] a b := held.agrees
  have si : b.regValue .rsi = s.regValue .rsi := (ag.read (n := 64) (r := 6) (by simp)).trans
    (saved.agrees.read (n := 64) (r := 6) (by simp [saveComponents,saveFrame]))
  have addr : tagLoad.addr b = s.regValue .rsi := (BitVec.add_zero _).trans si
  have p8 : BodyAt w key v (j+8) 0x1100e4 GuardOp.live := p7.step key v rc ep call machine valid fp src
    (action := .keep) (inP256Table (F := fun t => RegisterEffect.Registered t _ _ _) image (by check_register_row)) (fun _ h => h)
  have p9 := load key v rc ep call machine valid fp src tagLoad
    (inP256Table (F := fun t => tagLoad.Registered t) image (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl))
    p8 (toA.trans one) (by
      rw [addr]
      have mem := readable_of_grow (input_readable pre fA) ag.grow
      exact ⟨by have := mem.low; change _ + 1 ≤ _; omega,fun i hi => mem.mem i (by change i < 1 at hi; omega)⟩) (by
      intro i hi
      obtain rfl : i = 0 := by change i < 1 at hi; omega
      rw [addr]
      simpa only [registerRegion,MemoryRegion.start,Nat.add_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq,
        BitVec.ofNat_eq_ofNat,BitVec.add_zero] using read ⟨0,by change 0 < 65; decide⟩)
  have p12 : BodyAt w key v (j+12) 0x1100f0 GuardOp.live := RegisterEffect.Sequence.run (tick := j+9) key v rc ep call machine valid fp src
    (inP256Table (F := fun t => RegisterEffect.Sequence t 3 0x1100e7 GuardOp.live 0x1100f0 GuardOp.live) image tagRows) p9
  obtain ⟨t,twelve,tagged,ipT⟩ := tag_entry_exact pre
  obtain ⟨u,oneU,tagU,ripU⟩ := range_branch pre tagged ipT
  have pcU : u.RIP = 0x1100f6 := by simpa [tag] using ripU
  have toU := (path.trans twelve).trans oneU
  have row1 : GuardOp.Registered table 0x1100f0 (.branch (.conditional 3) 6 0x51c) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  have p13 := p12.guardTo key v rc ep call machine valid fp src (inP256Table (F := fun t => GuardOp.Registered t _ _) image row1)
    ⟨u,toU,pcU⟩
  have p17 : BodyAt w key v (j+17) 0x110102 GuardOp.live := RegisterEffect.Sequence.run (tick := j+13) key v rc ep call machine valid fp src
    (inP256Table (F := fun t => RegisterEffect.Sequence t 4 0x1100f6 GuardOp.live 0x110102 GuardOp.live) image maskRows) p13
  obtain ⟨d,five,routeD,ripD⟩ := mask_route pre tagU pcU
  have pcD : d.RIP = 0x110207 := by simpa [tag] using ripD
  have toD := toU.trans five
  have row2 : GuardOp.Registered table 0x110102 (.branch (.conditional 5) 6 0xff) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  have p18 := p17.guardTo key v rc ep call machine valid fp src (inP256Table (F := fun t => GuardOp.Registered t _ _) image row2)
    ⟨d,toD,pcD⟩
  have p19 : BodyAt w key v (j+19) 0x110209 GuardOp.live := p18.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (inP256Table (F := fun t => RegisterEffect.Registered t _ _ _) image (by check_register_row)) (fun _ _ => trivial)
  obtain ⟨z,two,routeZ,ripZ⟩ := compact_route pre routeD pcD
  have pcZ : z.RIP = 0x110635 := by simpa [tag] using ripZ
  have toZ := toD.trans two
  have row3 : GuardOp.Registered table 0x110209 (.branch (.conditional 5) 6 0x426) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  exact ⟨z,((twelve.trans oneU).trans five).trans two,by simpa [tag] using routeZ,pcZ,p19.guardTo key v rc ep call machine valid fp src
    (inP256Table (F := fun t => GuardOp.Registered t _ _) image row3) ⟨z,toZ,pcZ⟩⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1

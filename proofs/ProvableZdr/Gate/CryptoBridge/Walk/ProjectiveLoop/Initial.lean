import ProvableZdr.Gate.CryptoBridge.Walk.NestedOperand
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Blocks
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Copies
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Call
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Prologue
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import P256.Proofs.Projective.Multiply.Machine.Loop.Initial.LookupCall

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Multiply.Machine.Loop
attribute [local instance] bodyBindings

private abbrev digit : ScalarLoad := ⟨0x1032c8,6,.sib 9 (some 13) 0 (.d8 64),8,2⟩

set_option maxRecDepth 8192 in
/-- Initialize the accumulator to the measured identity, copy it to the addition
buffer, then pass digit 64 and the eight-point table to the first lookup. -/
theorem initialLookupEntry {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) tick initial s) (pre : Pre s (returnBoundary initial))
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (digits : v.Covers (registerRegion s .rcx 65)) (base : P256At image v tick 0x103250 (fun _ => False)) :
    P256At image v (tick+58) 0x1044a0 (fun _ => False) := by
  let key := p256Key image
  obtain ⟨a,seven,frame,_,_,_,p7⟩ := prologue image v rc ep call machine valid fp cursor entry base pre.toCalleePre inside
  have p13 := frameBlock image v rc ep call machine valid fp cursor entry pre inside (by omega) (entry.trans seven)
    frame setupBlock p7
  obtain ⟨⟨u,thirteen,ip,ready,si,di⟩,_⟩ := Initial.initialize_identity_marked pre.toCalleePre
  have p25 := copyPoint image v rc ep call machine valid fp cursor (entry.trans thirteen) pre
    (off := 0x327d) (by decide) ip p13 ready (by rw [si]; exact identityWatched image v valid fp)
    (by intro j hj; rw [di]; exact inside _ (stack_contains pre.toCalleePre (by decide) (by decide) ⟨j,hj,rfl⟩))
  have p26 : P256At image v (tick+26) 0x103283 GuardOp.live := p25.step key v rc ep call machine valid fp cursor
    (action := .write GuardOp.live) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _)
      (by check_register_row)) (fun _ h => h)
  have p27 : P256At image v (tick+27) 0x103287 GuardOp.live := p26.guard key v rc ep call machine valid fp cursor
    (op := .cmov64 2 2 8) (forWrapper image (fun tbl => GuardOp.Registered tbl _ _)
      (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl)) (fun _ => rfl)
  have p28 : P256At image v (tick+28) 0x10328a GuardOp.live := p27.step key v rc ep call machine valid fp cursor
    (action := .write GuardOp.live) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _)
      (by check_register_row)) (fun _ h => h)
  obtain ⟨b,twentyNine,fb,ipB,_⟩ := Initial.initialize_one_exact pre.toCalleePre pre.tableCount pre.digitCount
  have p29 := p28.guardTo key v rc ep call machine valid fp cursor (op := .branch (.conditional 4) 6 0x15b)
    (forWrapper image (fun tbl => GuardOp.Registered tbl _ _) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl))
    ⟨b,entry.trans twentyNine,ipB⟩
  have p40 := frameBlock image v rc ep call machine valid fp cursor entry pre inside (by omega)
    (entry.trans twentyNine) fb counterBlock p29
  obtain ⟨⟨c,forty,ipC,readyC,siC,diC⟩,d,fiftyTwo,_,_,_,_,_,r9,_,r13,_⟩ :=
    Initial.initialize_copy_marked pre.toCalleePre pre.tableCount pre.digitCount
  have p52 := copyPoint image v rc ep call machine valid fp cursor (entry.trans forty) pre
    (off := 0x32c5) (by decide) ipC p40 readyC
    (by rw [siC]; exact stackWatched v rc ep call fp cursor pre.stack inside (by decide) (by decide))
    (by intro j hj; rw [diC]; exact inside _ (stack_contains pre.toCalleePre (by decide) (by decide) ⟨j,hj,rfl⟩))
  have p53 : P256At image v (tick+53) 0x1032ce (fun _ => False) := by
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp cursor digit
      (forWrapper image (fun tbl => digit.Registered tbl) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) p52
    intro r p k here
    have same := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (entry.trans fiftyTwo)))
    have addr : digit.addr r = s.regValue .rcx + BitVec.ofNat 64 64 := by
      change r.regValue .r9 + (r.regValue .r13 <<< 0) + 64 = _
      rw [same,r9,r13]
      change s.regValue .rcx + (0 : BitVec 64) + 64 = _
      exact congrArg (fun z : BitVec 64 => z+64) (BitVec.add_zero _)
    rw [addr]
    exact here.regionOperand entry (by omega) pre.digitsBounded pre.digitsAllocated digits (by decide)
  have p57 := RegisterEffect.Sequence.run key v rc ep call machine valid fp cursor
    (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 4 0x1032ce (fun _ => False) 0x1032df (fun _ => False))
      lookupArgs) p53
  obtain ⟨z,fiftySeven,fz,ipZ,_⟩ := Initial.initialize_lookup_exact pre
  let site : CallSite 0x1044a0 := ⟨0x32df,0x11bc,by decide,by decide +kernel,by decide +kernel⟩
  exact pushCall image v rc ep call machine valid fp cursor entry (by omega) (entry.trans fiftySeven) pre fz inside site
    (StackPush.register rfl rfl rfl) p57

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk

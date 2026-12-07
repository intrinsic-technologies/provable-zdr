import ProvableZdr.Gate.CryptoBridge.Walk.PublicSerialized
import ProvableZdr.Gate.CryptoBridge.Walk.MeasuredLoad
import P256.Proofs.PublicKeyWrapper.Finish.Tag

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicKeyWrapper
attribute [local instance] bodyBindings

private abbrev tagLookup : ScalarLoad := ⟨0x102003,8,.abs (some 1) 3 0x202460,64,15⟩

private theorem tagLengthWord : IndirectCall.MeasuredWord .p256 0x202480 65 :=
  IndirectCall.MeasuredWord.p256 (off := 0x20480) (by decide +kernel) (by decide) (by decide +kernel)

/-- The uncompressed point tag selects the read-only length word, and the output
capacity admits the success branch leading to the 65-byte copy. -/
theorem publicTag (point : PublicPointRows) (serializer : SerializerRows)
    {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ j t s, Advances (returnBoundary initial) j initial t ∧ Serialized initial s input ∧ State initial t 344 ∧
      t.RIP = 0x102025 ∧ t.regValue .rdi = initial.regValue .rcx+8 ∧ t.regValue .rsi = stackPtr initial-344 ∧
      t.regValue .rdx = 65 ∧ t.regValue .r15 = 65 ∧ t.external = s.external ∧ PublicAt v j 0x102025 := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  obtain ⟨j,s,path,serialized,atS⟩ := publicSerialized point serializer v rc ep call entry machine valid obs fp src
  have st := serialized.toState
  have loc : StackPush.Located table _ _ _ _ _ _ j (fun _ => False) 0x101fbe 344 :=
    ⟨atS.paired,fun here => by
      have same := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [same]
      exact ⟨serialized.rip,st.rsp⟩⟩
  have first := RegisterEffect.AtPC.stackLoadAtDepth key v rc ep call machine valid fp src
    ⟨0x101fbe,4,.sib 4 none 0 .none,8,1⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) loc
    (displacement := 0) (offset := 344) (fun _ => rfl) rfl (by decide) (by decide) (by decide)
  have atCmp : P256At (w := .publicKey) rfl v (j+1) 0x101fc2 (fun _ => False) :=
    ⟨first.paired,fun here => (first.position here).1⟩
  have cmp : PublicAt v (j+2) 0x101fc6 := atCmp.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have set : PublicAt v (j+3) 0x101fc9 := cmp.setCondition8 (cc := 2) (dst := 0)
    key v rc ep call machine valid fp src rfl rfl rfl rfl (by decide) rfl
  have byte : PublicAt v (j+4) 0x101fcb := set.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have shiftRow : RegisterEffect.DeadRow table 0x101fcb 0x101fcd := RegisterEffect.deadRow rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => of_decide_eq_true rfl) rfl
  have shift := shiftRow.atPC key v rc ep call machine valid fp src byte
  have test : PublicAt v (j+6) 0x101fcf := shift.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  obtain ⟨a,seven,readyA,ipA,tag,agA⟩ := Finish.Tag.tag_branch (readyToStep st.machine st.bindingsSupported)
    st.loaded outside serialized.rip (st.stack_readable raw (by decide)) (Finish.serializedWord raw serialized)
  have toA := path.trans seven
  have atA : PublicAt v (j+7) 0x102003 := test.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 2 0x32) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨a,toA,ipA⟩
  have atB : PublicAt v (j+8) 0x10200b := RegisterEffect.AtPC.measuredLoad64 key v rc ep call machine valid fp src
    tagLookup rfl (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) tagLengthWord atA (fun here => by
      have same := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans toA))
      rw [same]
      change (a.regValue .rcx <<< 3) + 0x202460 = _
      rw [tag]
      rfl)
  have memA := agA.external (by simp [Component.Covers])
  have loadedA : P256.Spec.Program.Routines.ProgramLoaded a := by simpa only [P256.Spec.Program.Routines.ProgramLoaded,memA] using st.loaded
  obtain ⟨b,one,readyB,ipB,length,agB⟩ := Finish.Tag.lookup readyA loadedA outside ipA tag
  have memB := (agA.trans agB).external (by simp [Component.Covers])
  have loadedB : P256.Spec.Program.Routines.ProgramLoaded b := by simpa only [P256.Spec.Program.Routines.ProgramLoaded,memB] using st.loaded
  have cap : b.regValue .r14 = initial.regValue .r8 := ((agA.trans agB).read (n := 64) (r := 14) (by simp)).trans st.capacity
  obtain ⟨_,⟨c,four,ipC⟩,_⟩ := Finish.Tag.prepare_with_branch readyB loadedB outside ipB length
    (by rw [cap]; exact (Finish.pre_of_call raw serialized.bytes.1).capacity)
  have mov : PublicAt v (j+9) 0x10200e := atB.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have size : PublicAt v (j+10) 0x102012 := mov.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have bounds : PublicAt v (j+11) 0x102015 := size.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have fits : PublicAt v (j+12) 0x10201b := bounds.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 7) 6 0xb3) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)
    ⟨c,(toA.trans one).trans four,ipC⟩
  have dst : PublicAt v (j+13) 0x10201f := fits.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have inputArg : PublicAt v (j+14) 0x102022 := dst.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have count : PublicAt v (j+15) 0x102025 := inputArg.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  obtain ⟨t,run,post,ip,di,si,dx,r15,mem⟩ := Finish.tag_correct_exact machine.1 machine.2 raw serialized
  exact ⟨j+15,t,s,path.trans run,serialized,post,ip,di,si,dx,r15,mem,count⟩

end ProvableZdr.Gate.CryptoBridge.P256Body

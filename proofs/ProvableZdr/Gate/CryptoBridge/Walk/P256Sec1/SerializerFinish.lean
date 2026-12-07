import ProvableZdr.Gate.CryptoBridge.Walk.IndirectSites
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Memcpy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.SerializerReturn
import P256.Proofs.Sec1Serialize.Tail.Finish.CopyResult

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1Serialize
attribute [local instance] bodyBindings

private theorem copyArguments (live : StatusFlag → Prop) :
    RegisterEffect.Sequence table 3 0x1111ce live 0x1111db live := by
  apply RegisterEffect.Sequence.cons (target := 0x1111d3) (after := live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x1111d8) (after := live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- Copy the selected 65 bytes from the local stack into the caller's
destination and restore the serializer frame through its hardware RET. -/
theorem serializerFinish {h e ret state initial f g n m first j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t)
    (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328)
    (inside : ∀ a, (registerRegion s .rdi 65).Contains a ∨ (Stack.region s 328).Contains a → outerFrame w e a)
    (selection : SelectionExit s t (returnBoundary initial) bytes)
    (base : BodyAt w key v j 0x1111ce live) :
    ∃ count u, Advances (returnBoundary initial) count t u ∧ CalleeResult s u (returnBoundary initial) 65 328 ∧
      u.regValue .rax = s.regValue .rdi ∧ (registerRegion s .rdi 65).HasBytes u.external bytes ∧
      BodyAt w key v (j+count) (returnBoundary s).rip (fun _ => False) := by
  obtain ⟨⟨a,three,frame⟩,c,four,setup⟩ := copy_setup_exact pre selection
  have p3 := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 3 0x1111ce live 0x1111db live) (copyArguments live)) base
  have checked : (IndirectCall.Site.mk 0x1111db 0xf3317 0x11c930).Checked table .p256 :=
    IndirectCall.p256_checked (by decide)
  have row := forWrapper (key := key) image (fun tbl => IndirectCall.Registered tbl 0x1111db 0xf3317) checked.1
  have word : IndirectCall.MeasuredWord (operation w).2.image (IndirectCall.slot 0x1111db 0xf3317) 0x11c930 := by
    rw [image]
    exact checked.2.1
  have push : pushAddr a = stackPtr s - 320 := by rw [pushAddr,frame.rsp,BitVec.sub_sub]; rfl
  have rawWrite := writable_of_grow (stack_sub_writable8 pre.stack
    (fun addr hit page => pre.avoids _ (by simp) addr hit (.inr page)) (offset := 320) (by decide) (by decide)) frame.allocated
  have p4 : BodyAt w key v (j+4) 0x11c930 live := by
    apply p3.advance src
    intro r q k here i
    cases Option.some.inj (here.rawAdvances.1.symm.trans (toT.trans three))
    obtain ⟨_,_,_,_,cursor⟩ := here.cursor src
    obtain ⟨u,z,l,owned,ready,ip,_⟩ := IndirectCall.reached key v rc ep call machine valid fp src here row
      (cursor.fullCPU.rip.symm.trans (p3.rip here)) word (p3.paired.2 here)
      (push ▸ ⟨rawWrite.low,rawWrite.mem,rawWrite.tables⟩)
      (fun addr hit => inside _ (.inr (ScalarFrame.stack_contains pre (offset := 320) (by decide) (by decide) (push ▸ hit)))) i
    exact ⟨u,z,l,owned,ready,ip⟩
  have srcInside (i : Nat) (hi : i < 65) :
      (Stack.region s 328).Contains (c.regValue .rsi + BitVec.ofNat 64 i).toNat := by
    rw [setup.source]
    exact ScalarFrame.stack_contains pre (offset := 296) (len := 65) (by decide) (by decide) ⟨i,hi,rfl⟩
  have stack (addr : Nat) (hit : (Stack.region c 8).Contains addr) : outerFrame w e addr := by
    apply inside _ ∘ Or.inr
    have sp : (stackPtr c).toNat = (stackPtr s).toNat - 320 := by
      rw [setup.state.rsp]; exact stack_sub_toNat pre.stack (by decide : 320 ≤ 328)
    change (stackPtr c).toNat - 8 ≤ addr ∧ addr < (Stack.region c 8).start + (Stack.region c 8).size at hit
    rw [stack_region_end,sp] at hit
    change (stackPtr s).toNat - 328 ≤ addr ∧ addr < (Stack.region s 328).start + (Stack.region s 328).size
    rw [stack_region_end]
    constructor <;> omega
  obtain ⟨z,ran,result,paired,copied,agrees⟩ := memcpyWithin image key v rc ep call machine valid fp src p4 (toT.trans four)
    setup.pre setup.count (by decide) (fun i hi => by
      have hit := srcInside i hi
      have limit := (stack_bounds pre.stack).2
      have upper := hit.2
      rw [stack_region_end] at upper
      exact ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp) (c.regValue .rsi + BitVec.ofNat 64 i) (by omega) (inside _ (.inr hit)))
    (fun i hi => by rw [setup.destination]; exact inside _ (.inl (memoryRegion_contains_add pre.outputBounded
      (Nat.le_refl _) (Nat.le_refl _) hi))) stack
  rw [setup.returnAddress] at paired
  obtain ⟨st,run,rip,dest,output⟩ := after_copy pre setup result copied agrees
  obtain ⟨u,nine,final,ax,mem,returned⟩ := serializerReturn image key v rc ep call machine valid fp src entered (by omega)
    pre (fun addr hit => inside addr (.inr hit)) ((toT.trans four).trans ran) run st rip dest paired
  exact ⟨_,u,(four.trans ran).trans nine,final,ax,mem ▸ output,by simpa only [Nat.add_assoc] using returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1

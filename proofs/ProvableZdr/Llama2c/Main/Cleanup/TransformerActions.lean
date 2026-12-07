import ProvableZdr.Llama2c.Main.Cleanup.TransformerNext

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def actionArgument (a : Free.Action) (m : KernelData) (base : BitVec 64) : BitVec 64 :=
  match a with
  | .classifier => transformerField m (base+80) 9
  | .mapping => modelBase m base
  | .fd => 3

/-- At the three guards after the nine weight frees, the classifier is
    distinct, the mapping is page-aligned and fd 3 is the model descriptor.
    The branch therefore executes the call in each case. -/
theorem actionGuard {l s H J base v m keep} (original : Cleanup.Transformer l H s base)
    (heap : HeapHere (heapEnv l) J 0x418078 keep m (base+968) 32712 56)
    (main : (base,976)∈keep) (words : BytesKept s.external m keep) (obj : word v 3=base+80)
    (a : Free.Action) :
    a.GuardRoom v m ∧ ¬a.Skip v m ∧ a.arg v m=actionArgument a s.external base ∧
      Readable m (word v 3+280) 8 ∧ memLoad m (word v 3+280) 64=BitVec.ofNat 64 Llama2c.ckptLen := by
  have rd : Readable m base 976 := heap.keepMapped _ main
  have address (off : Nat) : base+80+BitVec.ofNat 64 off=base+BitVec.ofNat 64 (80+off) := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have read (off len : Nat) (hi : 80+off+len≤976) (nonzero : 0<len) :
      Readable m (base+80+BitVec.ofNat 64 off) len := by
    rw [address off]
    have pos := toNat_add_ofNat rd.1 (show 80+off<976 by omega)
    apply rd.sub <;> rw [pos] <;> omega
  have same (off bits : Nat) (hi : 80+off+bits/8≤976) :
      memLoad m (base+80+BitVec.ofNat 64 off) bits=memLoad s.external (base+80+BitVec.ofNat 64 off) bits := by
    rw [address off]
    exact ByteFrame.keptLoad words main hi
  have tok := same 32 64 (by decide)
  have classifier := same 128 64 (by decide)
  have mapped := same 272 64 (by decide)
  have fd : memLoad m (base+80+264) 32=3 := (same 264 32 (by decide)).trans original.fd
  have length := (same 280 64 (by decide)).trans original.length
  have separate := original.distinct 9 (by decide) 0 (by decide) original.classifier
  have addr : modelBase s.external base≠0xffffffffffffffff := by
    intro eqn
    have align := original.mapping.1
    rw [eqn] at align
    exact (by decide : ((0xffffffffffffffff : BitVec 64).toNat % 4096) ≠ 0) align
  cases a
  · change (Readable m (word v 3+128) 8 ∧ Readable m (word v 3+32) 8) ∧ _ ∧ _ ∧ _ ∧ _
    simp only [Free.Action.Skip,Free.Action.arg,obj]
    exact ⟨⟨read 128 8 (by decide) (by decide),read 32 8 (by decide) (by decide)⟩,
      fun equal => separate (classifier.symm.trans (equal.trans tok)),classifier,read 280 8 (by decide) (by decide),length⟩
  · simp only [Free.Action.GuardRoom,Free.Action.Skip,Free.Action.arg,obj]
    exact ⟨read 272 8 (by decide) (by decide),fun equal => addr (mapped.symm.trans equal),mapped,
      read 280 8 (by decide) (by decide),length⟩
  · simp only [Free.Action.GuardRoom,Free.Action.Skip,Free.Action.arg,obj,fd]
    exact ⟨read 264 4 (by decide) (by decide),by decide,rfl,read 280 8 (by decide) (by decide),length⟩

/-- The actual dispatch block installs the retained value in RDI and enters
    the call block for the classifier, checkpoint unmap or close. -/
theorem takeAction {l s H J base v m keep} (original : Cleanup.Transformer l H s base)
    (heap : HeapHere (heapEnv l) J 0x418078 keep m (base+968) 32712 56)
    (main : (base,976)∈keep) (words : BytesKept s.external m keep) (obj : word v 3=base+80)
    (a : Free.Action) (stack : Free.Frames) :
    ∃ w, (Free.Owner.transformer.block a.label v m stack).blockStep Img.image=
      .next (Free.Owner.transformer.block (a.label+1) w m stack) ∧ Free.Action.Tested a v m w ∧
      word w 7=actionArgument a s.external base := by
  obtain ⟨room,called,arg,_,_⟩ := actionGuard original heap main words obj a
  obtain ⟨w,go,test⟩ := a.guard v m stack room
  exact ⟨w,by simpa only [ite_eq_right called] using go,test,test.value.trans arg⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer

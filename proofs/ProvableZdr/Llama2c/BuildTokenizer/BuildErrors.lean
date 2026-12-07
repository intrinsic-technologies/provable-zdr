import ProvableZdr.Llama2c.BuildTokenizer.BuildReads
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer
set_option maxRecDepth 8192

noncomputable def Field.afterBody : Field → Placement → Body KernelData
  | .header => b9 | .score => b13 | .length => b15 | .piece => b18

/-- Every short item count goes to the same diagnostic, with the FILE and loop state retained. -/
theorem shortRead (f : Field) (v : Regs) (m : KernelData) (s : Frames) (short : word v 0≠1) :
    ∃ w, (block (f.label+1) f.afterBody v m s).blockStep Img.image =
      .next (block 22 b22 w m s) ∧ RegistersKeptBut [19] v w := by
  have ne : (Value.get 64 v[0] == 1)=false := beq_eq_false_iff_ne.mpr short
  cases f <;> simp only [Field.label,Field.afterBody,Thread.blockStep_enter lookup,
    b9_eval,b13_eval,b15_eval,b18_eval,cmpSpec_ZF,ne,Bool.not_false,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    <;> exact ⟨_,rfl,by program_kept_but⟩

theorem openFailed (v : Regs) (m : KernelData) (s : Frames) (null : word v 0=0) :
    ∃ w, (block 7 b7 v m s).blockStep Img.image=.next (block 24 b24 w m s) ∧ RegistersKeptBut [19] v w := by
  change Value.get 64 v[0]=0 at null
  rw [Thread.blockStep_enter lookup,b7_eval]
  simp only [BitVec.and_self,Refine.testFlags_ZF,null,beq_self_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

/-- fwrite("failed read\n",1,12,stderr) after any short item. -/
theorem shortMessage (v : Regs) (m : KernelData) (s : Frames)
    (rd : Readable m 0x416fc0 8) (wr : Writable Img.image.code m (slot v) 8) :
    ∃ w, (block 22 b22 v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fwrite" w (pushed v m 0x404505) (frames 23 0x404505 s)) ∧
      word w 7=0x41306a ∧ word w 6=1 ∧ word w 2=12 ∧ word w 1=memLoad m 0x416fc0 64 ∧
      word w 4=slot v ∧ RegistersKeptBut [1,2,4,6,7] v w := by
  have err : Img.place_build_tokenizer.pc code 150+7+(Img.place_build_tokenizer.rel32 code 41).signExtend 64=0x416fc0 := by decide +kernel
  have ret : Img.place_build_tokenizer.pc code 152=0x404505 := by decide +kernel
  change Writable Img.image.code m (Value.get 64 v[4]-8) 8 at wr
  rw [Thread.blockStep_enter lookup,b22_eval]
  dsimp only
  rw [err,ite_eq_left rd,ite_eq_left wr,Thread.transfer_call_fn,ret]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

/-- fprintf(stderr, format, tokenizer_path) after fopen returns NULL. -/
theorem openMessage (v : Regs) (m : KernelData) (s : Frames)
    (rd : Readable m 0x416fc0 8) (wr : Writable Img.image.code m (slot v) 8) :
    ∃ w, (block 24 b24 v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fprintf" w (pushed v m 0x404525) (frames 25 0x404525 s)) ∧
      word w 7=memLoad m 0x416fc0 64 ∧ word w 6=0x413058 ∧ word w 2=word v 3 ∧ word w 0=0 ∧
      word w 4=slot v ∧ RegistersKeptBut [0,2,4,6,7] v w := by
  have err : Img.place_build_tokenizer.pc code 154+7+(Img.place_build_tokenizer.rel32 code 44).signExtend 64=0x416fc0 := by decide +kernel
  have ret : Img.place_build_tokenizer.pc code 159=0x404525 := by decide +kernel
  change Writable Img.image.code m (Value.get 64 v[4]-8) 8 at wr
  rw [Thread.blockStep_enter lookup,b24_eval]
  dsimp only
  rw [err,ite_eq_left rd,ite_eq_left wr,Thread.transfer_call_fn,ret]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩

inductive Failure where | short | openFile

def Failure.label : Failure → Nat | .short => 23 | .openFile => 25
noncomputable def Failure.body : Failure → Placement → Body KernelData | .short => b23 | .openFile => b25
def Failure.guard : Failure → BitVec 64 | .short => 0x40450f | .openFile => 0x40452f

theorem exitOne (d : Failure) (v : Regs) (m : KernelData) (s : Frames)
    (wr : Writable Img.image.code m (slot v) 8) :
    ∃ w, (block d.label d.body v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "exit" w (pushed v m d.guard) (frames (d.label+1) d.guard s)) ∧
      word w 7=1 ∧ word w 4=slot v ∧ RegistersKeptBut [4,7] v w := by
  have pc1 : Img.place_build_tokenizer.pc code 154=Failure.short.guard := by decide +kernel
  have pc2 : Img.place_build_tokenizer.pc code 161=Failure.openFile.guard := by decide +kernel
  change Writable Img.image.code m (Value.get 64 v[4]-8) 8 at wr
  cases d <;> simp only [Failure.label,Failure.body,Thread.blockStep_enter lookup,b23_eval,b25_eval,
    ite_eq_left wr,Thread.transfer_call_fn,pc1,pc2]
    <;> exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build

import ProvableZdr.Llama2c.Musl.Fmt.Print.ProgramSteps

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio Stdio.Formats

structure WriterChoice (s : FileSink) (writer : CallsSpec true) where
  context : ∀ kind : WriteAction, Call → (kind.spec s writer).Ctx
  limit : Nat

/-- Caller-supplied FILE facts for the actual writer call. The continuation
predicate states the memory fields required when that writer returns. -/
structure WriterUse {s : FileSink} {writer : CallsSpec true} (choice : WriterChoice s writer)
    (kind : WriteAction) (before : KernelData) (d : Call) (f : BitVec 64) (bs : Bytes)
    (after_ : Output → Prop) : Prop where
  quiet : SuccessfulBytes s f [] before d.mem
  pre : (kind.spec s writer).pre (choice.context kind d) d.args d.mem
  size : (kind.spec s writer).size (choice.context kind d)≤choice.limit
  returned : ∀ o rs, (kind.spec s writer).post (choice.context kind d) o rs →
    d.Returns o ∧ o.values[22]=d.args[22] ∧ SuccessfulBytes s f bs d.mem o.store ∧ after_ o

theorem WriterUse.issue {s writer} {choice : WriterChoice s writer} {kind} {t : Thread KernelData} {d f bs after_ a b frame finish rest}
    (use : WriterUse choice kind t.cursor.store d f bs after_)
    (path : ReachesChild t d kind frame a) (bytes : kind.bytes f bs d)
    (next : ∀ o, d.Returns o → o.values[22]=d.args[22] → after_ o →
      ∃ u : Thread KernelData, u.cursor.store=o.store ∧ (∀ stack, Thread.ret image (frame::stack) o=.next (u.withStack stack)) ∧
        WriteProgram s writer choice.limit b f finish rest u) :
    WriteProgram s writer choice.limit (max a b) f finish (bs::rest) t := by
  refine .inr ⟨kind,d,choice.context kind d,frame,⟨path.mono (Nat.le_max_left ..),bytes,use.quiet,use.pre,use.size⟩,?_⟩
  intro o rs post
  obtain ⟨abi,df,effect,ok⟩ := use.returned o rs post
  obtain ⟨u,store,back,tail_⟩ := next o abi df ok
  exact ⟨effect,u,store,back,tail_.mono (Nat.le_refl _) (Nat.le_max_right ..)⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

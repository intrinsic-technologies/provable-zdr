import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Output
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

set_option maxRecDepth 16000

structure Ordinary (a : Thread KernelData) : Prop where
  member : Certificates.ChatCode.RegisteredExt.chatAllocMember a.fn
  reach : Certificates.ChatCode.ReachExt.chatReach a.fn a.label
  stack : ChatStack a.stack
  inner : a.fn ≠ "main"
  pc : ∀ {base s}, ThreadAt Img.instrs base a s → MallocReach.ordinaryPC s.RIP = true

inductive Walk : Nat → Thread KernelData → Thread KernelData → Prop where
  | done (a) : Walk 0 a a
  | step {n a b c} (labels : Ordinary a) (body : BodyKeeps a.cursor.body)
      (go : a.step Img.image = .next b) (tail : Walk n b c) : Walk (n+1) a c

theorem Walk.steps {n a b} (walk : Walk n a b) : StepsN Img.image n a b := by
  induction walk with
  | done => exact .zero _
  | step _ _ go _ ih => exact .succ go ih

theorem Walk.trans {i j a b c} (one : Walk i a b) (two : Walk j b c) : Walk (i+j) a c := by
  induction one with
  | done => simpa using two
  | step labels body go _ ih =>
    simpa only [Nat.succ_add] using Walk.step labels body go (ih two)

theorem Walk.purePath {l n a b} (walk : Walk n a b) (sep : Basic.Space.FilesApart a.cursor.store) :
    PurePath l a n := by
  induction walk with
  | done => intro i u v short; omega
  | @step n a b c labels body go tail ih =>
    have frame : Files a.cursor.store b.cursor.store :=
      body.next ⟨sep,rfl,fun _ _ _ _ => rfl⟩ go
    intro i u v hi pre step
    cases pre with
    | zero =>
      cases Thread.Outcome.next.inj (step.symm.trans go)
      exact ⟨labels.member,labels.reach,labels.stack,labels.inner,labels.pc,frame.2⟩
    | succ first rest =>
      cases Thread.Outcome.next.inj (first.symm.trans go)
      exact ih frame.1 (by omega) rest step

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput

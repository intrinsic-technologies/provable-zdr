import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCall.Cursor

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeSortCall
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open NativeEncode

/-- Count one checked instruction before a half-open path. Determinism
    identifies its successor in every competing prefix of positive length. -/
private theorem prepend {t u v} (inst : Instruction t)
    (go : t.step Img.image = .next u) (tail : Path u v) : Path t v := by
  obtain ⟨n,steps,checked⟩ := tail
  refine ⟨n+1,.succ go steps,?_⟩
  intro i w lt prefixSteps
  cases prefixSteps with
  | zero => exact inst
  | succ first rest =>
    cases Thread.Outcome.next.inj (go.symm.trans first)
    exact checked _ _ (Nat.lt_of_succ_lt_succ lt) rest

/-- Carry the bare qsort execution under the actual labelled caller.
    The terminal bare instruction is still inside qsort's call graph and
    contributes one final checked source before the caller resumes. -/
private theorem underCaller (cert : Code names) {n t last o}
    (steps : StepsN Img.image n t last) (done_ : last.step Img.image = .done o)
    (start : CheckedCursor t) {outer resume} (stack : ChatStack outer)
    (ret : Thread.ret Img.image outer o = .next resume) :
    Path (t.withStack (t.stack ++ outer)) resume := by
  induction steps with
  | zero =>
    obtain ⟨empty,back⟩ := step_done_withStack done_ outer
    apply prepend (start.instruction cert stack)
    · rw [empty,List.nil_append]
      exact back.trans ret
    · exact ⟨0,.zero _,fun _ _ lt _ => (Nat.not_lt_zero _ lt).elim⟩
  | succ go rest ih =>
    exact prepend (start.instruction cert stack) (Thread.step_append_next go outer)
      (ih done_ (start.next cert go))

end ProvableZdr.Llama2c.Parts.Encode.EncodeSortCall

namespace ProvableZdr.Llama2c.Parts.Encode
open X86Proofs.VM LinuxUser LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open NativeEncode

/-- Follow the public qsort to its matching RET with every nested instruction covered. -/
theorem encodeSortCall (sort : Code sortNames) (search : Code searchNames) : SortCall := by
  intro c pre
  obtain ⟨t,o,entry,⟨n,last,_,steps,done_⟩,post⟩ := Qsort.publicWithin c c.args c.mem pre
  refine ⟨t,o,entry,post,?_⟩
  intro st u stack ret
  have cert := EncodeSortCall.combine sort search
  have start := EncodeSortCall.atFunction cert entry (by decide : "qsort" ∈ EncodeSortCall.names) True.intro
  have path := EncodeSortCall.underCaller cert steps done_ start stack ret
  simpa only [Thread.enterFn_stack_eq entry,List.nil_append] using path

end ProvableZdr.Llama2c.Parts.Encode

import ProvableZdr.Llama2c.Parts.Encode.EncodeSortCall.Edges

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeSortCall

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open NativeEncode Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Exit Img

/-- Dispatch each static or physical obligation to the certificate for its symbol. -/
theorem combine (sort : Code sortNames) (search : Code searchNames) : Code names := by
  constructor
  · intro fn e b body h entry reach block
    obtain hs | hs := List.mem_append.mp h
    · exact sort.bodies hs entry reach block
    · exact search.bodies hs entry reach block
  · intro l x t h reach ag run
    obtain hs | hs := List.mem_append.mp h
    · exact sort.observe hs reach ag run
    · exact search.observe hs reach ag run

/-- The pure execution starts with no frames. Each internal CALL saves a
    continuation in a member of the checked function set. -/
def Callers : List (Frame KernelData) → Prop
  | [] => True
  | .call f _ _ :: rest => f ∈ names ∧ Callers rest
  | _ => False

structure CheckedCursor (t : Thread KernelData) : Prop where
  member : t.fn ∈ names
  callers : Callers t.stack
  edges : Targets.targets count t.fn t.cursor.body = true
  writes : BodyKeeps t.cursor.body
  timers : ExpiryLocal Img.code t.cursor.body

theorem atBlock (cert : Code names) {f b v m stack t}
    (en : Thread.enter image f b v m stack = some t)
    (member : f ∈ names) (prior : Callers stack) : CheckedCursor t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enter_eq_some en
  obtain ⟨e,entry,rfl⟩ := Image.func_eq_some found
  obtain ⟨writes,timers⟩ := cert.bodies member entry ((chatFacts member).2.2 b) block
  exact ⟨member,prior,edges member entry block,writes,timers⟩

theorem atFunction (cert : Code names) {f v m stack t}
    (en : Thread.enterFn image f v m stack = some t)
    (member : f ∈ names) (prior : Callers stack) : CheckedCursor t := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some en
  exact atBlock cert (Thread.enter_of_blocks found block ..) member prior

private theorem transfer (cert : Code names) {f b frames u} (member : f ∈ names)
    (prior : Callers frames) (tr : Transfer Value KernelData Target Target.sig Reg.count)
    (safe : Targets.allowed count tr)
    (go : Thread.transfer image f b frames tr = .next u) : CheckedCursor u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases frames with
    | nil => contradiction
    | cons fr rest =>
      cases fr with
      | call caller label guard =>
        simp only [Thread.transfer_returned,Thread.ret_call] at go
        split at go
        · exact atBlock cert (Thread.Outcome.ofOption_eq_next.mp go) prior.1 prior.2
        · contradiction
      | restorer | signal => exact prior.elim
  | jump loc =>
    obtain ⟨target,args,k⟩ := loc
    cases target with
    | «local» _ => exact atBlock cert (Thread.Outcome.ofOption_eq_next.mp go) member prior
    | fn _ => exact atFunction cert (Thread.Outcome.ofOption_eq_next.mp go) (count_pos.mp safe) prior
    | dyn | sigreturn | sys | trap => exact False.elim safe
  | call loc ret =>
    obtain ⟨target,args,k⟩ := loc
    obtain @⟨_,dest,kept,arity,pc⟩ := ret
    cases dest with
    | «local» r =>
      cases target with
      | «local» _ => exact atBlock cert (Thread.Outcome.ofOption_eq_next.mp go) member ⟨member,prior⟩
      | fn _ => exact atFunction cert (Thread.Outcome.ofOption_eq_next.mp go) (count_pos.mp safe) ⟨member,prior⟩
      | dyn | sigreturn => exact False.elim safe
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

private theorem keepsAdvance {n} {body : Body KernelData n} (writes : BodyKeeps body)
    {count args m c} (go : body.advance (dialect image.code) count args m = some c) :
    BodyKeeps c.body := by
  induction count generalizing n m with
  | zero => cases go; exact writes
  | succ k ih =>
    cases body with
    | terminate => cases go; trivial
    | letOp op args tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · exact ih writes.2 go
      · contradiction

/-- A step inside a block drops checked operations. At a transfer the
    selected target and saved return labels select the next checked block. -/
theorem CheckedCursor.next {t u} (h : CheckedCursor t) (cert : Code names)
    (go : t.step image = .next u) : CheckedCursor u := by
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases inner : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go
    · rename_i cur advance
      cases go
      exact ⟨h.member,h.callers,Targets.advance h.edges advance,keepsAdvance h.writes advance,
        (h.timers.advance advance 0 {} ⟨.monotonic,0⟩ default).2.1⟩
    · contradiction
  · rw [Thread.step_last found inner] at go
    exact transfer cert h.member h.callers _ (Targets.evalAllowed _ h.edges _ _) go

private theorem chatFramesOfCallers {frames} (prior : Callers frames) : ChatFrames frames := by
  induction frames with
  | nil => intro fr mem; cases mem
  | cons fr rest ih =>
    cases fr with
    | call f k pc =>
      intro fr mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨f,k,pc,rfl,(chatFacts prior.1).1,(chatFacts prior.1).2.2 k⟩
      · exact ih prior.2 fr mem
    | restorer | signal => exact prior.elim

/-- Appending the original caller preserves every checked internal frame. -/
theorem CheckedCursor.instruction {t outer} (h : CheckedCursor t) (cert : Code names)
    (stack : ChatStack outer) : Instruction (t.withStack (t.stack ++ outer)) := by
  obtain ⟨fr,eqn,ok⟩ := stack
  have appended : ChatStack (t.stack ++ outer) := by
    refine ⟨t.stack ++ fr,by simp [eqn,List.append_assoc],?_⟩
    intro frame mem
    rcases List.mem_append.mp mem with inside | outside
    · exact chatFramesOfCallers h.callers frame inside
    · exact ok frame outside
  obtain ⟨member,inside,reach⟩ := chatFacts h.member
  refine ⟨member,reach _,appended,inside,h.writes,h.timers,?_⟩
  intro l x k ag run
  exact cert.observe (u := (t.withStack (t.stack ++ outer)).withStore k) h.member (reach _) ag run

end ProvableZdr.Llama2c.Parts.Encode.EncodeSortCall

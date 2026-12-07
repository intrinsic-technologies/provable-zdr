import ProvableZdr.Llama2c.ChatLoop.Prompt.LineRun
import ProvableZdr.Llama2c.ChatLoop.InputWindow
import ProvableZdr.Llama2c.Musl.Stdio.FgetsPrompt
import ProvableZdr.Llama2c.Calls.FileDirection

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio
open Fgets (LineRoom OutputApart Child allSpills promptSpec)
open X86Proofs.CFG X86Proofs.Lift

/-- Ordinary FILE budgets establish their public postconditions. The
    direction-preserving variant also reports the entry DF at return. -/
abbrev readerSpec := Calls.FileDirection.spec

theorem readerPost {directed core caller a o rs} (post : (readerSpec directed core caller).post a o rs) :
    core.post a o rs ∧ (directed=true → o.values[22]=(caller a).args[22]) := Calls.FileDirection.post post

/-- Caller memory geometry and the gateway phase supplied to the public stdio
    contract for a fitting system or user prompt. -/
structure Gateway (a : Fgets.Prompt) (body : List UInt8) (session : Session) (H : Mallocng.HeapState)
    (files : List OpenFileSlot) (old new : InputPhase) : Prop where
  ready : (promptSpec body).pre a a.caller.args a.caller.mem
  window : StdioInv session (FileHeap.owns H) files old a.caller.mem
  tty : a.id=session.pty
  step : ReadLine.PromptStep session old new body
  room : LineRoom a.caller a.caller.mem
  stack : StackApart a.caller.mem files (StackWords.ranges a.caller (allSpills a.caller))
  dest : OutputApart a files body
  nested : ∀ inner, Child a.caller inner →
    Apart inner.mem ReadLine.buffer 1024 (Uflow.slot inner 9) 1 ∧ Uflow.Retained inner files ∧
      ∀ v m, Uflow.AfterToread inner v m → ∀ reader, Uflow.Reader inner m reader → (a.op body).Retained reader files

theorem promptSpace {a : Fgets.Prompt} {body o rs} (pre : (promptSpec body).pre a a.caller.args a.caller.mem)
    (post : (promptSpec body).post a o rs) : Memory.space o.store=Memory.space a.caller.mem := by
  cases body with
  | nil =>
    obtain ⟨_,_,_,_,inner,out,child,returned,frame⟩ := post
    exact frame.space.trans (child.space (pre.2.2.2.2 inner child).ready returned)
  | cons h tail =>
    obtain ⟨inner,out,child,returned,r⟩ := post
    exact r.frame.space.trans (child.space ((pre.2.2.2.2.2.2 inner child).1.ready) returned)

/-- The real FILE postcondition supplies the complete prompt buffer, including
    the following LF and NUL, and advances stdin to its next drained phase. -/
theorem returnedLine {a body session H files old new o rs} (g : Gateway a body session H files old new)
    (post : (promptSpec body).post a o rs) :
    a.caller.Returns o ∧ word o.values 0=Fgets.dest a.caller ∧
    ChatLoop.Prompt.Line o.store (Fgets.dest a.caller) body ∧ InputWindow session H files new o.store := by
  have ok : Spec.Llama2c.PromptOk body := by
    cases body with
    | nil => decide
    | cons h tl => exact g.ready.2.2.2.2.2.1
  obtain ⟨abi,value,bytes⟩ := Fgets.prompt_bytes post
  have before : Musl.Fmt.Region a.caller.mem (Fgets.dest a.caller) 512 :=
    ⟨g.room.read .dst,g.room.write .dst,fun x y _ _ => g.room.inj x y trivial trivial⟩
  exact ⟨abi,value,⟨⟨ok.1,fun h => ok.2 0 h (by decide)⟩,before.ofSpace (promptSpace g.ready post),bytes⟩,
    Fgets.prompt_state post g.ready g.window g.tty g.step g.room g.stack g.dest g.nested⟩

end ProvableZdr.Llama2c.ChatLoop.Guide

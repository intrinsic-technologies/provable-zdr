import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Formatter
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Replay

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img Musl.Fmt Musl.Fmt.Print Musl.Stdio.Formats

abbrev renderStack (st : Public.Frames) :=
  Vfprintf.frame 19 Vfprintf.OutputSite.buffered.pc :: Print.frames false st

/-- The NULL-FILE pass, mode selection and emitting call belong to one
    ordinary prefix. The dry result controls the room and footer of this call. -/
structure RenderPrefix {dry body} (B : dry.Ctx → Nat) (first : Bool) (state : KernelState) (tid : Tid)
    (a : Print.Context (Vfprintf.bufferedSpecWithTimers (dry := dry) state tid B body first))
    (actual : Call) : Prop where
  route : ∃ t u n, Thread.enterFn image "printf" a.caller.args a.caller.mem [] = some t ∧
    Thread.enterFn image "printf_core" actual.args actual.mem (renderStack []) = some u ∧ StepsN image n t u
  active : Vfprintf.AtRender a.formatter actual first
  dryAndFooter : ∃ d checked, Vfprintf.CoreChild a.formatter.caller d 0 ∧
    d.mem = Vfprintf.dryMem a.formatter.caller ∧
    Vfprintf.Arrived a.formatter.caller d 2 Vfprintf.dryPC ∧ dry.post (a.formatter.inspect d) checked ∧
    actual.mem = Vfprintf.renderMem first a.formatter.caller checked.store ∧
    ∀ mid rs, body.post (a.formatter.render actual) mid rs →
      actual.Returns mid ∧ Vfprintf.OutputFooter a.formatter.caller mid.store ∧
      memLoad mid.store (Vfprintf.errSlot a.formatter.caller) 32 = Vfprintf.oldError a.formatter.caller checked.store ∧
      ReachableTimersQuiet {state with external := mid.store} tid
  ready : body.pre (a.formatter.render actual) actual.args actual.mem

theorem renderPrefix {dry : FnSpec KernelData} {B : dry.Ctx → Nat} {body : CallsSpec true}
    {state tid first} {a : Print.Context (Vfprintf.bufferedSpecWithTimers state tid B body first)}
    (arrived : Print.Arrived a.caller false a.inner) (held : a.formatter.caller.Holds a.inner.args a.inner.mem)
    (dryRun : SatisfiesWithin image "printf_core" dry B)
    (room : Vfprintf.TimedFormatRoom state tid B a.formatter first) :
    ∃ actual, RenderPrefix B first state tid a actual := by
  obtain ⟨start, vf, printfEn, vfEn, n, _, front⟩ := arrived.path
  obtain ⟨t, checked, d, w, en, child, memory, dryCall, parsed, regs, checkedPath⟩ :=
    Vfprintf.dryPhase dryRun room.inspect (Print.frames false [])
  obtain ⟨accepted, buf, _, _⟩ := room.checked d child memory dryCall checked parsed
  rw [accepted, ite_eq_right (by decide)] at checkedPath
  obtain ⟨actual, u, rendered, bp, outputMem, coreEn, emitPath⟩ :=
    Vfprintf.renderRoute regs buf (Print.frames false [])
  have whole := checkedPath.trans emitPath
  have reached : Vfprintf.Arrived a.formatter.caller actual 19 Vfprintf.OutputSite.buffered.pc :=
    ⟨_, t, u, _, en, coreEn, whole⟩
  obtain ⟨_, pre, footer⟩ := room.output d child memory dryCall checked parsed actual rendered bp outputMem reached
  rw [held.1, held.2] at vfEn
  obtain rfl := Option.some.inj (vfEn.symm.trans en)
  obtain ⟨k, _, steps⟩ := whole
  exact ⟨actual, ⟨start, u, n+k, printfEn, coreEn, front.trans steps⟩,
    ⟨d, checked, child, memory, parsed, rendered, bp, outputMem, reached⟩,
    ⟨d, checked, child, memory, dryCall, parsed, outputMem, footer⟩, pre⟩

/-- A caller-owned piece, including one containing LF, supplies its own real
    emitting program and a return contract rooted at the original printf. -/
theorem pieceRenderPrefix {l entry J c ptr bs phase}
    (h : PrintEntry l entry J c (.piece ptr bs) phase) :
    let first := decide (field c.mem stdout 32 64 = 0)
    ∃ (key : (piecePrintfSpec l first).Ctx) (actual : Call),
      key.caller = c ∧ RenderPrefix (fun _ => 1244) first l.initial l.tid key actual ∧
      (let a := key.formatter.render actual
       WriteProgram (Output.formatterSink l) Output.Fwritex.stdoutWriterSpecFull a.writes.limit
         (24 + itemCost a.items) a.file (fun o => EmitEnd a.caller (a.bytes .piece).length o ∧ a.result o.store)
         (a.items.flatMap Item.chunks) (block 0 Fn.printf_core.b0 a.caller.args a.caller.mem)) ∧
      ∀ o rs, (piecePrintfSpec l first).post key o rs → Printed l entry J c (.piece ptr bs) phase o rs := by
  obtain ⟨key, _, pre, post⟩ := pieceReady h
  obtain ⟨outer, _, arrived, inner, _⟩ := pre
  obtain ⟨actual, route⟩ := renderPrefix arrived inner.1 (Musl.Fmt.Print.dryWithin .piece) inner.2
  have same : key.caller = c := by
    cases c
    exact Call.mk.injEq .. |>.mpr ⟨outer.1.symm, outer.2.symm⟩
  exact ⟨key, actual, same, route, emitProgram alignedRead route.ready.2.1, post⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

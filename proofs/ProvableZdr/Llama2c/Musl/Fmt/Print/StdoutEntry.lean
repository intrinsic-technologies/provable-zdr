import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutPiece
import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutFormat

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

abbrev StdoutContext (s : Session) := EmitContext (fileSink s) (stdoutWriter s)

def chargedContext {s} (a : StdoutContext s) (t : StdoutFormat) : StdoutContext s :=
  {a with result := charged s (outputUsed s a.caller.mem+(renderTemplate t.template t.values).length) a.result}

private def itemsFor : List Segment → List Operand → List Item
  | .lit bs::ss, ops => .literal bs::itemsFor ss ops
  | .arg _::ss, op::ops => .arg op::itemsFor ss ops
  | _,_ => []

private theorem boundItems {ss ops items} (h : Binds ss ops items) : items=itemsFor ss ops := by
  induction h <;> simp_all [itemsFor]

theorem chargedEntry {s t} {a : StdoutContext s} (entry : EmitEntry t.template a)
    (args : a.operands=t.operands) (layout : MeterLayout a.caller.mem (coreBase a.caller) (word a.caller.args 2)) :
    EmitEntry t.template (chargedContext a t) := by
  refine ⟨entry.types,entry.bind,entry.ret,entry.room,?_⟩
  intro m saved kept file ap
  obtain ⟨quiet,ready⟩ := entry.body m saved kept file ap
  refine ⟨quiet,?_⟩
  have current := layout.move kept.space
  change KeptBytes a.caller.mem m [(coreBase a.caller,328)] at kept
  have used := layout.quiet (s:=s) kept (by meter_range)
  have bound := boundItems entry.bind
  rw [args] at bound
  cases t with
  | assistant =>
    have form : a.items=[.literal label] := bound
    rw [form] at ready
    change EmitReady _ _ _ _ _ (charged s _ a.result) a.items _ 0 0 m
    rw [form]
    exact chargeLiteral ready current (Nat.le_of_eq used)
  | piece p bs =>
    have form : a.items=[.arg (.str p bs)] := bound
    rw [form] at ready
    change EmitReady _ _ _ _ _ (charged s _ a.result) a.items _ 0 0 m
    rw [form]
    exact chargePiece ready current ap (Nat.le_of_eq used)

/-- On the clear-entry path, ordinary machine and writer premises suffice.
The error-entry path needs the parser and stack geometry through pop_arg. -/
def stdoutBoundSpec (s : Session) (t : StdoutFormat) : CallsSpec true where
  Ctx := StdoutContext s
  size a := (emitSpec (fileSink s) (stdoutWriter s) t.template).size a
  pre a v m := a.caller.Holds v m ∧ a.file=stdout ∧ a.operands=t.operands ∧
    ((EmitEntry t.template a ∧ MeterLayout m (coreBase a.caller) (word v 2) ∧ (∀ k, a.result k → NoArmedTimer k)) ∨
      (SuppressedEntry t a.caller ∧ NoArmedTimer m))
  post a o _ := a.caller.Returns o ∧ o.values[22]=a.caller.args[22] ∧ NoArmedTimer o.store ∧
    outputUsed s o.store≤outputUsed s a.caller.mem+(renderTemplate t.template t.values).length
  exit := (emitSpec (fileSink s) (stdoutWriter s) t.template).exit
  fault := (emitSpec (fileSink s) (stdoutWriter s) t.template).fault

end ProvableZdr.Llama2c.Musl.Fmt.Print

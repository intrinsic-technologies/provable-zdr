import ProvableZdr.Llama2c.Musl.Fmt.Print.Compile
import ProvableZdr.Llama2c.Musl.Fmt.Print.Dry

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

structure EmitContext (s : FileSink) (writer : CallsSpec true) where
  caller : Call
  operands : List Operand
  items : List Item
  result : KernelData → Prop
  writes : WriterChoice s writer

def EmitContext.values {s writer} (a : EmitContext s writer) := a.operands.map Operand.value
def EmitContext.bytes {s writer} (a : EmitContext s writer) (t : PrintTemplate) := renderTemplate t a.values
def EmitContext.file {s writer} (a : EmitContext s writer) := word a.caller.args 7

structure EmitEntry {s writer} (t : PrintTemplate) (a : EmitContext s writer) : Prop where
  types : a.operands.map Operand.kind=t.args
  bind : Binds (segments t) a.operands a.items
  ret : a.caller.Returnable
  room : Region a.caller.mem (coreBase a.caller) 336
  body : ∀ m, SavedFrame a.caller (coreBase a.caller) m → KeptBytes a.caller.mem m [(coreBase a.caller,328)] →
    memLoad m (coreBase a.caller+144#64) 64=a.file →
    memLoad m (coreBase a.caller+120#64) 64=word a.caller.args 2 →
    SuccessfulBytes s a.file [] a.caller.mem m ∧
    EmitReady a.writes a.caller (coreBase a.caller) a.file (a.bytes t).length a.result a.items (word a.caller.args 6) 0 0 m

theorem EmitEntry.output {s writer t} {a : EmitContext s writer} (h : EmitEntry t a) :
    (a.items.flatMap Item.chunks).flatten=a.bytes t := by
  have types : a.values.map ArgVal.kind=t.args := by
    simpa [EmitContext.values,List.map_map,Function.comp_def,Operand.matches] using h.types
  exact h.bind.outputs ▸ releaseWrites t a.values types

/-- From the real entry to the real return. The type of the program
indexes each writer by its literal, sign, zero pad or payload bytes. -/
theorem emitProgram {s writer t} {a : EmitContext s writer} (aligned : AlignedRead) (h : EmitEntry t a) :
    WriteProgram s writer a.writes.limit (24+itemCost a.items) a.file (fun o => EmitEnd a.caller (a.bytes t).length o ∧ a.result o.store)
      (a.items.flatMap Item.chunks) (block 0 Fn.printf_core.b0 a.caller.args a.caller.mem) := by
  have sp : a.caller.rsp=coreBase a.caller+328#64 := by unfold coreBase; bv_omega
  obtain ⟨v,m,steps,regs,frame,df,ctrl,kept,file,ap⟩ := loopStart a.caller h.room sp
  obtain ⟨quiet,ready⟩ := h.body m frame kept file ap
  exact (compileItems aligned h.ret a.items ready regs ⟨df,ctrl⟩).prefix (.core (by rfl)) steps quiet

def emitSpec (s : FileSink) (writer : CallsSpec true) (t : PrintTemplate) : CallsSpec true where
  Ctx := EmitContext s writer
  size a := a.writes.limit+(24+itemCost a.items)+(a.items.flatMap Item.chunks).length
  pre a v m := a.caller.Holds v m ∧ EmitEntry t a ∧ (∀ k, a.result k → NoArmedTimer k)
  post a o rs := (EmitEnd a.caller (a.bytes t).length o ∧ a.result o.store ∧ NoArmedTimer o.store) ∧
    (clearFile a.file o.store → FileFormatResult s t a.values a.file a.caller o) ∧
    ReturnTrace s writer a.file (a.items.flatMap Item.chunks) o rs
  exit a tid u rs := ∃ (kind : WriteAction) (ctx : (kind.spec s writer).Ctx) (d : Call) (bs : Bytes) (prior log : Transcript),
    BeforeWrite s writer a.file (a.items.flatMap Item.chunks) bs prior ∧ kind.bytes a.file bs d ∧
    (kind.spec s writer).pre ctx d.args d.mem ∧ (kind.spec s writer).exit ctx tid u log ∧ rs=prior++log
  faultMap := writer.faultMap
  fault K a tid u rs := ∃ (kind : WriteAction) (ctx : (kind.spec s writer).Ctx) (d : Call) (bs : Bytes) (prior log : Transcript),
    BeforeWrite s writer a.file (a.items.flatMap Item.chunks) bs prior ∧ kind.bytes a.file bs d ∧
    (kind.spec s writer).pre ctx d.args d.mem ∧ (kind.spec s writer).fault K ctx tid u log ∧ rs=prior++log

end ProvableZdr.Llama2c.Musl.Fmt.Print

import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutMeter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

/-- Only the two stdout calls in chat use this all-returns contract. -/
inductive StdoutFormat where
  | assistant
  | piece (ptr : BitVec 64) (bytes : Bytes)

def StdoutFormat.template : StdoutFormat → PrintTemplate
  | .assistant => .assistant
  | .piece .. => .piece

def StdoutFormat.operands : StdoutFormat → List Operand
  | .assistant => []
  | .piece p bs => [.str p bs]

abbrev StdoutFormat.values (t : StdoutFormat) := t.operands.map Operand.value

structure SuppressedEntry (t : StdoutFormat) (c : Call) : Prop where
  room : Region c.mem (coreBase c) 336
  ret : c.Returnable
  stdout : word c.args 7=Stdio.stdout
  read : Readable c.mem (word c.args 7) 1
  bad : memLoad c.mem (word c.args 7) 8 &&& 32#8 ≠ 0
  apart : Apart c.mem (word c.args 7) 1 (coreBase c) 328
  text : DryText c (coreBase c) (word c.args 6) t.template.bytes
  layout : MeterLayout c.mem (coreBase c) (word c.args 2)
  parse : ∀ ptr bs, t=.piece ptr bs → ∀ m, KeptBytes c.mem m [(coreBase c,328)] →
    memLoad m (coreBase c+144#64) 64=word c.args 7 → memLoad m (coreBase c+120#64) 64=word c.args 2 →
    ∃ i base, DirectiveInputWith (· ≠ 0) m (coreBase c) (word c.args 6) (word c.args 7) (word c.args 2) .pointer i base

end ProvableZdr.Llama2c.Musl.Fmt.Print

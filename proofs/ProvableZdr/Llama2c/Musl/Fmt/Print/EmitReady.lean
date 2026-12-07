import ProvableZdr.Llama2c.Musl.Fmt.Print.WriteOperand

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

structure Origin (c : Call) (v : Regs) : Prop where
  df : v[22]=c.args[22]
  ctrl : savedControls v=savedControls c.args

theorem Origin.afterStep {c v w} (h : Origin c v) (df : w[22]=v[22])
    (ctrl : savedControls w=savedControls v) : Origin c w := ⟨df.trans h.df,ctrl.trans h.ctrl⟩

structure EndMemory (c : Call) (B p : BitVec 64) (total n prev : Nat) (m : KernelData) : Prop where
  frame : SavedFrame c B m
  file : memLoad m (B+144#64) 64≠0#64
  fits : n+prev≤intMax
  count : n+prev=total
  read : Readable m p 1
  nul : memLoad m p 8=0

def EmitEnd (c : Call) (total : Nat) (o : Output) :=
  c.Returns o ∧ word o.values 0=u64 total ∧ o.values[22]=c.args[22]

def LiteralUse {s writer} (choice : WriterChoice s writer) (m : KernelData)
    (B f : BitVec 64) (n : Nat) (bs : Bytes) (d : Call) (tail_ : KernelData → Prop) :=
  WriterUse choice .direct m d f bs (fun o => LiteralFooter o.store B n ∧ tail_ o.store)

/-- The public boundary consists of live source, stack and FILE facts and
postconditions of the actual writer. Each tail starts in that writer's
returned store. All local machine execution is discharged by compileItems. -/
def EmitReady {s writer} (choice : WriterChoice s writer) (c : Call) (B f : BitVec 64)
    (total : Nat) (result : KernelData → Prop) : List Item → BitVec 64 → Nat → Nat → KernelData → Prop
  | [], p, n, prev, m => EndMemory c B p total n prev m ∧ result m
  | .literal bs::rest, p, n, prev, m =>
    LiteralInput m B p f bs (rest.flatMap Item.bytes) ∧ 0<bs.length ∧ n+prev+bs.length≤intMax ∧
    ∀ v, Origin c v → HeadRegs v B p n prev → ∀ d, LiteralSite v m B p f (n+prev) bs d →
      LiteralUse choice m B f (n+prev) bs d
        (EmitReady choice c B f total result rest (p+u64 bs.length) (n+prev) bs.length)
  | .arg op::rest, p, n, prev, m =>
    LiteralInput m B p f [] ((Item.arg op::rest).flatMap Item.bytes) ∧ n+prev≤intMax ∧
    ∀ v, Origin c v → HeadRegs v B p n prev → ∀ d, LiteralSite v m B p f (n+prev) [] d →
      LiteralUse choice m B f (n+prev) [] d (fun m' => ∀ w, Origin c w → BeforeDirective w B p (n+prev) →
        OperandReady choice w m' B p f (n+prev)
          (EmitReady choice c B f total result rest (p+1#64+1#64) (n+prev) op.output.count) op)

def itemCost : List Item → Nat
  | [] => 108
  | .literal bs::rest => 256+12*bs.length+itemCost rest
  | .arg op::rest => 1400+op.scanCost+itemCost rest

end ProvableZdr.Llama2c.Musl.Fmt.Print

import ProvableZdr.Llama2c.Musl.Fmt.Print.PadContract
import ProvableZdr.Llama2c.Musl.Fmt.Print.WriterBytes

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio Stdio.Formats

abbrev Output := CFG.Output Value KernelData Reg.count
abbrev Transcript := List (KernelState × Decision)

inductive WriteAction where | direct | padZero

def WriteAction.name : WriteAction → Sym
  | .direct => "__fwritex"
  | .padZero => "pad.part.0"

def WriteAction.spec (s : FileSink) (writer : CallsSpec true) : WriteAction → CallsSpec true
  | .direct => writer
  | .padZero => padSpec s writer

def WriteAction.bytes (f : BitVec 64) (bs : Bytes) (d : Call) : WriteAction → Prop
  | .direct => word d.args 2=f ∧ word d.args 6=u64 bs.length ∧ chunk d.mem (word d.args 7) bs.length=bs
  | .padZero => word d.args 7=f ∧ word d.args 6=48 ∧ word d.args 2=1 ∧ word d.args 1=0 ∧ bs=[48]

def clearFile (f : BitVec 64) (m : KernelData) := memLoad m f 32 &&& 32#32=0

/-- Conditional effects compose even when the stream acquires its sticky
error flag. A clear final flag implies the earlier flag was clear as well. -/
def SuccessfulBytes (s : FileSink) (f : BitVec 64) (bs : Bytes) (m m' : KernelData) :=
  clearFile f m' → clearFile f m ∧ s.Emits f bs m m'

theorem SuccessfulBytes.append {s f x y a b c} (h : SuccessfulBytes s f x a b) (k : SuccessfulBytes s f y b c) :
    SuccessfulBytes s f (x++y) a c := by
  intro clear
  obtain ⟨mid,wrote⟩ := k clear
  obtain ⟨start,sent⟩ := h mid
  exact ⟨start,s.append sent wrote⟩

structure LocalStart (t : Thread KernelData) : Prop where
  empty : t.stack=[]
  expiry : ExpiryLocalImage image → ExpiryLocal image.code t.cursor.body

/-- A checked piece of local code from the current core block to a real
child entry. Outer caller frames can be installed after the local proof. -/
structure ReachesChild (t : Thread KernelData) (d : Call) (action : WriteAction)
    (frame : Frame KernelData) (cost : Nat) : Prop where
  start : LocalStart t
  path : ∀ stack : List (Frame KernelData), ∃ u,
    Thread.enterFn image action.name d.args d.mem (frame::stack)=some u ∧
    StepsLe image cost (t.withStack stack) u

/-- All input and postcondition obligations at the reached child. Its
contract can issue syscalls and may terminate at a certified store fault. -/
structure WriteVisit (s : FileSink) (writer : CallsSpec true) (limit cost : Nat) (f : BitVec 64)
    (bs : Bytes) (t : Thread KernelData) (action : WriteAction) (d : Call)
    (context : (action.spec s writer).Ctx) (frame : Frame KernelData) : Prop where
  reached : ReachesChild t d action frame cost
  args : action.bytes f bs d
  quiet : SuccessfulBytes s f [] t.cursor.store d.mem
  admitted : (action.spec s writer).pre context d.args d.mem
  size : (action.spec s writer).size context≤limit

structure LocalEnd (s : FileSink) (f : BitVec 64) (finish : Output → Prop)
    (bs : List Bytes) (t : Thread KernelData) (cost : Nat) : Prop where
  start : LocalStart t
  execution : ∃ o, ExecWithin image cost t o ∧ finish o ∧ SuccessfulBytes s f bs.flatten t.cursor.store o.store ∧
    (bs=[] ∨ ¬clearFile f o.store) ∧ (NoArmedTimer o.store → NoArmedTimer t.cursor.store)

/-- Each successful path is indexed by its exact sequence of writer inputs.
A local return with outstanding writes is available only with a set FILE error. -/
def WriteProgram (s : FileSink) (writer : CallsSpec true) (limit cost : Nat) (f : BitVec 64)
    (finish : Output → Prop) : List Bytes → Thread KernelData → Prop
  | [], t => LocalEnd s f finish [] t cost
  | bs::rest,t => LocalEnd s f finish (bs::rest) t cost ∨
    ∃ action d context frame, WriteVisit s writer limit cost f bs t action d context frame ∧
      ∀ o rs, (action.spec s writer).post context o rs →
        SuccessfulBytes s f bs d.mem o.store ∧ ∃ u, u.cursor.store=o.store ∧
        (∀ stack, Thread.ret image (frame::stack) o=.next (u.withStack stack)) ∧
        WriteProgram s writer limit cost f finish rest u

end ProvableZdr.Llama2c.Musl.Fmt.Print

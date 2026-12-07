import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempSaved
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempWindow
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFields
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfRun

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev initialBuffer (c : Call) := field c.mem (stream c) 88 64

def TempAt {dry body} (a : FormatContext dry body) (d : Call) (checked : Out) (actual : Call) : Prop :=
  CoreChild a.caller d 0 ∧ d.mem=dryMem a.caller ∧ Arrived a.caller d 2 dryPC ∧ dry.post (a.inspect d) checked ∧
  CoreChild a.caller actual (stream a.caller) ∧ word actual.args 5=0 ∧ actual.mem=freshMem .temporary a.caller checked.store ∧
  Arrived a.caller actual 8 OutputSite.temporary.pc

structure TempChecked (c : Call) (o : Out) : Prop where
  accepted : ((word o.values 0).setWidth 32).msb=false
  room : FreshRoom .temporary c o.store
  saved : TempSlots c o.store
  buffer : field o.store (stream c) 88 64=initialBuffer c
  error : oldError c o.store=oldError c c.mem
  stderr : stream c=Stdio.stderr
  nonnull : initialBuffer c≠0
  current : o.store.current=c.mem.current
  tasks : o.store.tasks=c.mem.tasks

structure FlushRoom (c core : Call) (mid : Out) : Prop where
  abi : core.Returns mid
  file : FileAccess mid.store (stream c)
  old : Readable mid.store (oldBuffer c) 8
  target : field mid.store (stream c) 72 64=link "__stdio_write"
  window : TemporaryWindow c mid.store
  linkApart : Apart mid.store (coreSlot c) 8 (stream c) fileBytes
  push : Writable code mid.store (coreSlot c) 8
  savedBuffer : memLoad mid.store (oldBuffer c) 64=memLoad core.mem (oldBuffer c) 64
  savedError : memLoad mid.store (errSlot c) 32=memLoad core.mem (errSlot c) 32
  callback : ∀ inner, FlushAt c mid inner → ∃ a : WriteRequest.Activation, a.caller=inner ∧ a.fd=2 ∧
    WriteRequest.Ready a ∧ FlushFrame c a mid.store ∧
      ∀ q∈WriteRequest.errnoRanges a.caller, Apart a.caller.mem (stream c) fileBytes q.1 q.2

structure TempRoom {dry : FnSpec KernelData} (B : dry.Ctx → Nat) {body : CallsSpec true} (a : FormatContext dry body) : Prop where
  inspect : DryFacts dry a.inspect a.caller
  dryBound : ∀ inner, CoreChild a.caller inner 0 → inner.mem=dryMem a.caller → Arrived a.caller inner 2 dryPC → B (a.inspect inner)≤a.drySize
  checked : ∀ d, CoreChild a.caller d 0 → d.mem=dryMem a.caller → Arrived a.caller d 2 dryPC → ∀ o, dry.post (a.inspect d) o → TempChecked a.caller o
  output : ∀ d o core, TempAt a d o core → body.size (a.render core)≤a.outputSize ∧ body.pre (a.render core) core.args core.mem ∧
    ∀ mid rs, body.post (a.render core) mid rs → FlushRoom a.caller core mid

def TempPost {dry body} (a : FormatContext dry body) (o : Out) (rs : List (KernelState × Decision)) : Prop :=
  let c := a.caller
  c.Returns o ∧ Unbuffered o.store (stream c) (initialBuffer c) ∧ NoArmedTimer o.store ∧
    ∃ d checked core mid before, ∃ (w : WriteRequest.Activation) (after_ : Out) (tail : List (KernelState × Decision)), TempAt a d checked core ∧ body.post (a.render core) mid before ∧
      FlushAt c mid w.caller ∧ w.fd=2 ∧ WriteRequest.Post w after_ tail ∧ rs=before++tail ∧
      memLoad after_.store (oldBuffer c) 64=initialBuffer c ∧ memLoad (unbuffer c after_.store) (errSlot c) 32=oldError c c.mem ∧
      o.store=restored c (unbuffer c after_.store) ∧
      word o.values 0=(status c (unbuffer c after_.store) (flushValue c after_.store ((word mid.values 0).setWidth 32))).setWidth 64 ∧
      stream c=Stdio.stderr ∧ TemporaryWindow c w.caller.mem ∧ (∀ off∈[8,16], field o.store (stream c) off 64=0) ∧
      WriteRequest.Ready w ∧ FlushFrame c w mid.store ∧ (∀ q∈WriteRequest.errnoRanges w.caller, Apart w.caller.mem (stream c) fileBytes q.1 q.2)

def tempSpec {dry : FnSpec KernelData} (B : dry.Ctx → Nat) (body : CallsSpec true) : CallsSpec true where
  Ctx := FormatContext dry body
  size a := a.drySize+a.outputSize
  pre a v m := a.caller.Holds v m ∧ TempRoom B a
  post a := TempPost a
  exit a tid w rs := ∃ d checked core, TempAt a d checked core ∧ body.exit (a.render core) tid w rs
  faultMap := body.faultMap
  fault K a tid w rs := ∃ d checked core, TempAt a d checked core ∧ body.fault K (a.render core) tid w rs

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf

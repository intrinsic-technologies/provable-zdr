import ProvableZdr.Llama2c.Main.Exit.WriterSpans
import ProvableZdr.Llama2c.Main.Exit.FlushTurn
import ProvableZdr.Llama2c.Main.Exit.StreamSpan
import ProvableZdr.Llama2c.Main.Exit.WriterRoom

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Musl.Stdio WriteRequest WriterCorridors

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

private theorem writerPlaced : image.entry "__stdio_write" = some ⟨Fn.__stdio_write.fn,place___stdio_write⟩ :=
  Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__stdio_write.fn,place___stdio_write⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="__stdio_write")) rfl

private theorem writerPC (v m rs) : OrdinaryPC (WriteRequest.block 11 Fn.__stdio_write.b11 v m rs) := by
  refine ⟨0x40f0d3,?_,by decide,by decide,by shutdown_decoder,.inl (by decide)⟩
  change (image.entry "__stdio_write").map _ = _; rw [writerPlaced]; rfl

private theorem instruction {v m rs args} (step : (WriteRequest.block 11 Fn.__stdio_write.b11 v m rs).blockStep image =
    .kernel args m (.block "__stdio_write" 11 12 rs)) (k : KernelData) :
    (WriteRequest.block 11 Fn.__stdio_write.b11 v k rs).step image = .kernel args k (.block "__stdio_write" 11 12 rs) := by
  apply KernelStep.instruction WriteRequest.syscallSite
  rw [Thread.blockStep_enter WriteRequest.lookup] at step ⊢
  change Thread.Outcome.kernel _ _ _ = Thread.Outcome.kernel _ _ _ at step
  rw [←(Thread.Outcome.kernel.inj step).1]; rfl

def AfterWriter (l : Launch) (c : Call) (rs : List (Frame KernelData)) (suffix : Nat) : Prop :=
  ∀ {z : State image} {w o}, Agrees instrs.lifting z →
    Running z l.tid (WriteRequest.block 12 Fn.__stdio_write.b12 w z.machine.external rs) →
    TravelReady l z.machine → StreamKernel l (pipeBytes z.machine l.ports.sink).length z.machine →
    z.machine.external.currentSpace?=(prepared c).currentSpace? → z.machine.external.backing=(prepared c).backing →
    Loop c (iovAddr c) (iovCount c) (buffered c+count c) w →
    ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 w z.machine.external []) o →
    Returned c w z.machine.external o → word o.values 0=0 →
    ExitPath l z.machine (suffix+armedCount z.machine.external)

/-- From the physical regular writer entry, build the two iovecs, enter the
    kernel, observe every writev answer and resume the same invocation. -/
theorem writerSite {l : Launch} {used c sp t suffix} (wrapper : Bool)
    (device : PipeDevice l) (input : Input c 1) (source : Source c sp) (scratch : Scratch c)
    (low : c.ret.toNat<Memory.userLimit) (small : byteCount c ≤ 1024) (positive : 0<byteCount c)
    (zero : count c=0) (charge : used+byteCount c≤Llama2c.outMax)
    (err : field (prepared c) stderr 40 64 = field (prepared c) stderr 56 64)
    (en : Thread.enterFn image "__stdio_write" c.args c.mem (regularFrames wrapper)=some t)
    (resume : AfterWriter l c (regularFrames wrapper) suffix)
    {x : State image} (ag : Agrees instrs.lifting x) (running : Running x l.tid t)
    (ready : TravelReady l x.machine) (kernel : StreamKernel l used x.machine) :
    ExitPath l x.machine (32+suffix+armedCount x.machine.external) := by
  obtain ⟨_,v,args,entry,steps,syscall,req⟩ := WriteRequest.request c input (regularFrames wrapper)
  cases Option.some.inj (en.symm.trans entry)
  refine ((writeSpan wrapper en steps).stream (suffix:=2+suffix) ?_ ag running ready kernel).weaken (by omega)
  intro y agrees run travel pipe hs hb
  exact streamCall (u:=WriteRequest.block 11 Fn.__stdio_write.b11 v (prepared c) (regularFrames wrapper))
    WriteRequest.syscallSite (instruction syscall) (fun _ => writerPC ..) (suffix:=1+suffix)
    (fun regs num live => req.capture num live)
    (fun agree ready state pending captured sv sb => flushPending device input source scratch low small positive zero
      charge err captured (fun a b d e f g h i j k => resume a b d e f g h i j k) _ agree ready state pending sv sb (Nat.le_refl _))
    _ agrees run travel pipe hs hb (by omega)

end ProvableZdr.Llama2c.Main.Exit

import ProvableZdr.Llama2c.Main.Exit.CloseReturn
import ProvableZdr.Llama2c.Main.Exit.WriterUpper

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Musl.Stdio Exit.History Llama2c.Calls WriteRequest WriterCorridors
set_option maxRecDepth 20000
set_option maxHeartbeats 1100000

theorem enterOn {f args m rs t} (en : Thread.enterFn image f args m rs=some t) (k : KernelData) :
    Thread.enterFn image f args k rs=some (t.withStore k) := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some en
  rw [Thread.enterFn_of_func found]; exact Thread.enter_of_blocks found block _ _ _

theorem FileRep.memory {m k p kind} (f : FileRep m p kind) (hs : k.currentSpace?=m.currentSpace?) (hb : k.backing=m.backing) :
    FileRep k p kind := by
  refine f.ofFieldsWithFlags (congrArg (·.getD {}) hs) ?_ (fun _ _ _ => Musl.memLoad_of_memory hs hb _ _)
  change memLoad k _ 32 &&& _ = _; rw [Musl.memLoad_of_memory hs hb]; exact f.flags

/-- The parent and each of the callback activations agree on the pending byte
    window charged at the named exit cut. -/
theorem cutField {l : Launch} {s c parent} (here : Here Concrete.carry l .exit s) (site : HookAdmission s c)
    (start : StaticStart c parent) (off : Nat) (which : off=40 ∨ off=56) :
    field parent.mem stdout off 64=field s.external stdout off 64 := by
  have away := site.geometry.writesApart site.slots site.apart
  have low : stdout.toNat+Musl.Stdio.fileBytes≤Memory.userLimit := by decide
  have pos : off+8≤Musl.Stdio.fileBytes := by rcases which with rfl|rfl <;> decide
  have at_ := toNat_add_ofNat low (by omega : off<Musl.Stdio.fileBytes)
  rw [←site.mem]
  apply start.frame.load (by rw [at_]; omega)
  intro w member
  have no := away.streams stdout (by exact .inr (.inl rfl)) w member
  exact (no.symm.sub low (by rw [at_]; omega) (by rw [at_]; omega)).symm

/-- The ordinary writer takes its credit from the very FILE and sink charged
    at exit. The stored iovec is nonempty, fits one pipe page, and has no fresh bytes. -/
theorem regularEntry {l : Launch} {base c parent outer reg before w v t} (wrapper : Bool)
    (device : PipeDevice l) (here : Here Concrete.carry l .exit base) (site : HookAdmission base c)
    (start : StaticStart c parent) (old : OutputMemory parent before) (parentLive : Musl.Stdio.Exit.Live parent w)
    (child : Musl.Stdio.Exit.Child parent .output w before stdout outer) (osp : outer.rsp=c.rsp-32)
    (fp : ExitFile.fp outer=stdout) (live : ExitFile.Live outer v) (initial : CloseSaved c parent outer reg.mem)
    (sp : reg.rsp=c.rsp-BitVec.ofNat 64 (writerDepth wrapper)) (link : reg.ret=writerLink wrapper)
    (callee : CalleeSavedKept v reg.args) (out : file reg=stdout) (rep : FileRep reg.mem stdout .stdout)
    (fs : word reg.args 53=0x418078) (null : bytes reg=0) (zero : count reg=0) (dirty : pos reg ≠ WriteRequest.base reg)
    (posAt : pos reg=field parent.mem stdout 40 64) (baseAt : WriteRequest.base reg=field parent.mem stdout 56 64)
    (en : Thread.enterFn image "__stdio_write" reg.args reg.mem (regularFrames wrapper)=some t)
    {x : State image} (ag : Agrees instrs.lifting x) (running : Running x l.tid t) (same : reg.mem=x.machine.external)
    (ready : TravelReady l x.machine) (kernel : StreamKernel l (pipeBytes base l.ports.sink).length x.machine) :
    ExitPath l x.machine (112+armedCount x.machine.external) := by
  let used := (pipeBytes base l.ports.sink).length
  have shallow : writerDepth wrapper≤80 := by cases wrapper <;> decide
  have geom := writerRoom initial.area sp shallow fs
  have frep : FileRep reg.mem (file reg) .stdout := out ▸ rep
  have input := geom.input out frep
  have scratch := geom.scratch
  obtain ⟨space,selected⟩ := kernel.space
  have upper := writerUserAtCut here site
  have spNat : reg.rsp.toNat = c.rsp.toNat-writerDepth wrapper := by
    rw [sp]; exact initial.area.window.at_ (by omega)
  have source := geom.source (same ▸ selected) (same ▸ kernel.allocated) (by omega) frep null zero dirty
  have sz := flushSize (s:={base with external:=reg.mem}) out rfl rep zero
  have amount : byteCount reg=stdoutPending base := by
    rw [sz.1]; change (field reg.mem stdout 40 64).toNat-(field reg.mem stdout 56 64).toNat =
      (field base.external stdout 40 64).toNat-(field base.external stdout 56 64).toNat
    unfold pos at posAt; unfold WriteRequest.base at baseAt
    rw [out] at posAt baseAt
    rw [posAt,baseAt,cutField here site start 40 (.inl rfl),cutField here site start 56 (.inr rfl)]
  have positive : 0<byteCount reg := by
    have ne : (buffered reg).toNat ≠ 0 := by
      intro h; apply dirty
      have eq : buffered reg=0 := BitVec.eq_of_toNat_eq h
      unfold buffered at eq; bv_omega
    unfold byteCount; omega
  have paid : used+byteCount reg ≤ Llama2c.outMax := by have all := here.2.2.2; rw [amount]; unfold CutCharge at all; dsimp [used]; omega
  have prep := preparedKept initial.area sp (by cases wrapper <;> decide) shallow
  have keep := initial.kept start osp fp prep
  have drained := (Llama2c.ReadCheckpoint.stderrBounds keep.stderr).1
  have low : reg.ret.toNat < Memory.userLimit := by rw [link]; cases wrapper <;> decide
  exact writerSite wrapper device input source scratch low sz.2 positive zero paid drained en
    (regularAfter wrapper start site.zero old parentLive child osp fp live initial sp link callee out fs scratch)
    ag running ready kernel

end ProvableZdr.Llama2c.Main.Exit

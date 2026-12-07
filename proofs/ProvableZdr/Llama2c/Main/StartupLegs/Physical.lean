import ProvableZdr.Llama2c.Main.StartupLegs.Transport
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Carry
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry
import ProvableZdr.Llama2c.Main.Startup.StatusKernel
import ProvableZdr.Linux.OffSpace

namespace ProvableZdr.Llama2c.Composition.Startup

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main Spec Concrete CallLegs

/-- Startup has not mapped either input inode. These facts suffice to
    preserve the file bytes across arbitrary lifted userspace stores. -/
structure Physical (l : Launch) (s : KernelState) : Prop where
  safe : Llama2c.Safe l.initial s l.tid l.ports
  pipes : PipeFrame l s
  kernel : KernelFacts l s
  inode : Llama2c.ReadCheckpoint.InodesUnmapped s.external
  space : Memory.space s.external = Memory.space l.initial.external
  single : Llama2c.ReadCheckpoint.SingleSpaceId s.external

private theorem offSpaceOps (initial : KernelData) :
    OpsKeep (fun m => Linux.OffSpace initial m ∧ Memory.space m = Memory.space initial) Img.code := by
  intro n op args k k' val go h
  have off := Linux.op_eval_offSpace Img.code op args k k' val go
  have store := op_eval_backing Img.code op args k k' val go
  exact ⟨h.1.trans off h.2, (show Memory.space k' = Memory.space k by rw [store]; rfl).trans h.2⟩

theorem Physical.next {l : Launch} {x y : State Img.image} {t u}
    (h : Physical l x.machine)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (next : t.step Img.image = .next u)
    (ay : Agrees Img.instrs.lifting y) (ru : Running y l.tid u) : Physical l y.machine := by
  have old := (ProvableZdr.Llama2c.Main.Startup.Status.runningRel ag run).store
  have last := (ProvableZdr.Llama2c.Main.Startup.Status.runningRel ay ru).store
  have written := thread_step_store next
  rw [old,last] at written
  have start : Linux.OffSpace x.machine.external t.cursor.store ∧
      Memory.space t.cursor.store = Memory.space x.machine.external := old ▸ ⟨.refl _,rfl⟩
  obtain ⟨off,view⟩ := step_store (offSpaceOps _) next start
  rw [last] at off view
  refine ⟨BuildTokenizerSampler.safeBacking h.safe written (fun p member i hi =>
    off.2 p i hi (fun a => h.inode a p i member)), BuildTokenizerSampler.pipeFrameBacking h.pipes written,
    BuildTokenizerSampler.kernelOnMain h.kernel written off.1, h.inode.of_view view (by rw [written]),
    view.trans h.space, ?_⟩
  rw [written]
  exact h.single

theorem Physical.expire {l : Launch} {s : KernelState} {file timer st} (dl tm)
    (h : Physical l s) (found : s.external.openFiles.openFiles.get? file = some timer)
    (target : timer.target = .timerfd st) (armed : st.timer = .armed dl) :
    Physical l {s with external := expiredKernel s.external file st dl tm} :=
  ⟨BuildTokenizerSampler.safeAfterExpiry dl tm h.safe found target, BuildTokenizerSampler.pipeFrameAfterExpiry dl tm h.pipes found target,
    kernelAfterExpiry dl tm h.kernel h.safe found target armed, h.inode, h.space, h.single⟩

end ProvableZdr.Llama2c.Composition.Startup

import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry
import ProvableZdr.Llama2c.Musl.Stdio.PipeInv
import ProvableZdr.Llama2c.Musl.Stdio.WriteEntry
import ProvableZdr.Llama2c.Pipe.SinkTransfer

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite

open X86 X86Proofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Composition Spec Spec.Llama2c WriteRequest

/-- Physical sink at the native callback. Capacity is charged for the full vector count,
including the FILE's buffered bytes, before a reply is selected. -/
structure Sink (k : KernelData) (fd : Nat) (id : PipeId) (n : Nat) : Prop where
  target : ∃ table, k.currentFileTable? = some table ∧
    ∃ d : DescriptorContext k table, d.descriptor = fd ∧ d.openFile = pipeFile id 1
  queue : ∃ q, k.pipe? id = some q ∧ Pipe.Packed q ∧ Pipe.queued q + n ≤ Spec.Llama2c.outMax
  reader : k.pipeHasReader id = true

theorem Sink.ofFrame {l s fd n} (frame : PipeFrame l s) (current : s.external.current = some l.tid)
    (descriptor : fd = 1 ∨ fd = 2) (charge : (pipeBytes s l.ports.sink).length + n ≤ Spec.Llama2c.outMax) :
    Sink s.external fd l.ports.sink n := by
  have target : descriptorFile? s l.tid fd = some (pipeFile l.ports.sink 1) := by
    rcases descriptor with rfl | rfl
    · exact frame.stdout
    · exact frame.stderr
  obtain ⟨q,found,packed⟩ := frame.sink
  exact ⟨Pipe.resolve_fd current target,⟨q,found,packed,by simpa [pipeBytes,found,Pipe.queued] using charge⟩,
    frame.reader⟩

/-- Kernel assumptions of the counterpart of WriteRequest.Environment. -/
structure Environment (c : Call) (fd : BitVec 32) (id : PipeId) : Prop where
  sink : Sink c.mem fd.toNat id (byteCount c)
  short : byteCount c ≤ 4096
  quiet : CurrentQuiet c.mem
  handler : ∀ tid, c.mem.current = some tid → ¬ HandlerAt c.mem tid 0x40f0d5
  kvm : NoKvm c.mem

theorem Environment.ofStdio {c fd l s owns files} (stdio : PipeStdioInv l owns files s)
    (store : c.mem = s.external) (current : s.external.current = some l.tid)
    (descriptor : fd = 1 ∨ fd = 2) (quiet : PipeQuiet s) (short : byteCount c ≤ 4096)
    (charge : (pipeBytes s l.ports.sink).length + (if fd = 1 then stderrPending s else stdoutPending s) +
      byteCount c ≤ Spec.Llama2c.outMax)
    (handler : ∀ tid, s.external.current = some tid → ¬ HandlerAt s.external tid 0x40f0d5)
    : Environment c fd l.ports.sink := by
  have allowed : fd.toNat = 1 ∨ fd.toNat = 2 := by rcases descriptor with rfl | rfl <;> decide
  exact ⟨store ▸ Sink.ofFrame stdio.pipes current allowed (by omega), short,store ▸ quiet.1.current,
    store ▸ handler,store ▸ quiet.2⟩

private theorem Sink.transport {k u fd id n} (h : Sink k fd id n)
    (table : u.currentFileTable? = k.currentFileTable?) (opened : u.openFiles = k.openFiles)
    (pipes : u.pipes = k.pipes) : Sink u fd id n := by
  obtain ⟨⟨t,sel,d,num,original⟩,⟨q,found,packed,budget⟩,reader⟩ := h
  let next : DescriptorContext u t := {d with openFilePresent := by rw [opened]; exact d.openFilePresent}
  exact ⟨⟨t,table.trans sel,next,num,original⟩,⟨q,by simpa only [KernelData.pipe?,pipes] using found,
    packed,budget⟩,by simpa only [KernelData.pipeHasReader,opened,KernelData.pipe?,pipes] using reader⟩

theorem Environment.afterSpills {c fd id} (h : Environment c fd id) :
    Sink (prepared c) fd.toNat id (byteCount c) ∧ CurrentQuiet (prepared c) ∧
    (∀ tid, (prepared c).current = some tid → ¬ HandlerAt (prepared c) tid 0x40f0d5) ∧
    NoKvm (prepared c) := by
  obtain ⟨b,eqn⟩ := (frame c).eq
  rw [eqn]
  exact ⟨h.sink.transport rfl rfl rfl,h.quiet,h.handler,⟨h.kvm.files,h.kvm.vms⟩⟩

private theorem Sink.phase {k u fd id n tid} (sink : Sink k fd id n) (ph : PhaseChanged k u tid)
    (current : k.current = some tid) : Sink u fd id n := by
  obtain ⟨task,p,found,_,_,rfl⟩ := ph
  refine sink.transport ?_ ?_ ?_
  · simp [KernelData.currentFileTable?,KernelData.currentTask?,current,task?_setTask,found,KernelData.fileTable?]
    rfl
  · rfl
  · rfl

private theorem Sink.expired {a b fd id n} (times : TimersExpired a b) (sink : Sink a fd id n) :
    Sink b fd id n := by
  induction times with
  | refl => exact sink
  | @expire k _ file timer st dl tm found target _ _ ih =>
    apply ih
    obtain ⟨⟨table, selected, d, num, original⟩, queue, reader⟩ := sink
    have distinct : d.entry.openFileId ≠ file := by
      intro eq
      have same := Option.some.inj ((eq ▸ d.openFilePresent).symm.trans found)
      rw [← same, original] at target
      cases target
    have kept : (expiredKernel k file st dl tm).openFiles.openFiles.get? d.entry.openFileId =
        some d.openFile := by
      rw [expiredKernel_openFile d.openFilePresent, original]
      simp [expiredOpenTarget, distinct, pipeFile]
    let next : DescriptorContext (expiredKernel k file st dl tm) table := {d with openFilePresent := kept}
    exact ⟨⟨table, selected, next, num, original⟩, queue,
      (Llama2c.Main.BuildTokenizerSampler.readersAfterExpiry dl tm found target id).trans reader⟩

theorem Environment.pending {c fd sp id v k prior tid} (h : Environment c fd id)
    (source : Source c sp) (input : Input c fd) (times : TimersExpired (prepared c) prior)
    (phase : PhaseChanged prior k tid)
    (now : k.current = some tid)
    (req : Request c fd (iovAddr c) (iovCount c) (buffered c+count c) v) :
    Buffers c k sp (outputBytes c) ∧ Sink k ((callArguments v).arg1.setWidth 32).toNat id (byteCount c) ∧
      CurrentQuiet k ∧ ¬ HandlerAt k tid 0x40f0d5 ∧ NoKvm k := by
  have cur := phase.current.symm.trans now
  obtain ⟨space,backing⟩ := phase.memory cur
  obtain ⟨sink,quiet,handler,kvm⟩ := h.afterSpills
  have ready : ExpiryKeeps (fun u => CurrentQuiet u ∧
      (∀ t, u.current = some t → ¬ HandlerAt u t 0x40f0d5) ∧ NoKvm u) := by
    intro u file opened st dl tm _ _ _ h
    exact ⟨currentQuiet_expiredKernel h.1 _ _ _ _, fun t present bad =>
      h.2.1 t present ((handlerAt_expiredKernel file st dl tm).mp bad),
      noKvm_expiredKernel h.2.2 _ _ _ _⟩
  obtain ⟨quiet',handler',kvm'⟩ := ready.along times ⟨quiet,handler,kvm⟩
  have fdEq : (callArguments v).arg1.setWidth 32 = fd := by
    rw [req.descriptor]; rcases input.allowed with rfl | rfl <;> rfl
  rw [fdEq]
  refine ⟨source.pending input (space.trans times.memory.1) (backing.trans times.memory.2.1),?_,phase.currentQuiet quiet',
    fun bad => handler' tid cur (phase.handlerAt.mp bad),phase.noKvm kvm'⟩
  exact (sink.expired times).phase phase cur

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite

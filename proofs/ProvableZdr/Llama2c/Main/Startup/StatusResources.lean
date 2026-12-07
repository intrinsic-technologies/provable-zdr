import ProvableZdr.Llama2c.Main.Startup.StatusTranscript
import ProvableZdr.Llama2c.Main.Startup.ExitKernelFrame
import ProvableZdr.Llama2c.Main.Startup.KernelLookup
import ProvableZdr.Linux.OffSpace

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl LinuxUser.Syscalls Mallocng Llama2c.Calls

/-- Kernel facts needed by the first checkpoint and allocator calls. -/
structure Resources (base m : KernelData) : Prop where
  heap : HeapSys m
  process : m.currentProcess? = base.currentProcess?
  files : m.fileSystem = base.fileSystem
  unarmed : NoArmedTimer m
  lookup : KernelLookup base m
  offSpace : Linux.OffSpace base m
  exitKeep : Musl.Stdio.ExitKeep base m
  processId : m.currentTask?.map Task.process=base.currentTask?.map Task.process
  /-- The current TID is one Linux can assign (the pin's TLS replies ask it). -/
  tidBound : ∀ t, m.current = some t → t.val ≤ pidMaxLimit

theorem Resources.backing {base m} (h : Resources base m) (b : BackingStore)
    (off : Linux.OffSpace m {m with backing := b}) : Resources base {m with backing := b} := by
  have cursor : b.nextPage=m.backing.nextPage := off.1
  have sys := h.heap
  exact ⟨⟨⟨sys.ready.quiet,⟨sys.ready.kvm.files,sys.ready.kvm.vms⟩,sys.ready.noHandler⟩,sys.space,
    ⟨fun p member => cursor ▸ sys.allocated.files p member,fun x p off loc => cursor ▸ sys.allocated.mapped x p off loc⟩,
    sys.files,sys.process⟩,h.process,h.files,h.unarmed,h.lookup.backing b,h.offSpace.trans off (congrArg (fun sp : Option AddressSpace => sp.getD {}) h.lookup.selected),h.exitKeep.trans (Musl.Stdio.ExitKeep.backing _ _),h.processId,h.tidBound⟩

theorem Resources.ops (base : KernelData) : OpsKeep (Resources base) Img.code := by
  intro n op values k k' v eval h
  have eq := op_eval_backing Img.code op values k k' v eval
  have off := Linux.op_eval_offSpace Img.code op values k k' v eval
  exact eq ▸ h.backing k'.backing (eq ▸ off)

theorem Resources.phase {base m m' tid} (h : Resources base m) (ph : PhaseChanged m m' tid)
    (cur : m.current = some tid) : Resources base m' := by
  obtain ⟨same,ready,proc⟩ := phaseSame ph cur
  have idKept : m'.currentTask?.map Task.process=m.currentTask?.map Task.process := by
    obtain ⟨task,phase,found,_,_,rfl⟩ := ph
    simp [KernelData.currentTask?,cur,found,task?_setTask]
  exact ⟨same.heapSys h.heap (ready h.heap.ready) proc,proc.trans h.process,same.files.trans h.files,ph.noArmedTimer h.unarmed,h.lookup.phase ph cur,
    h.offSpace.trans (Linux.OffSpace.of_backing (ph.memory cur).2) (congrArg (fun sp : Option AddressSpace => sp.getD {}) h.lookup.selected),h.exitKeep.trans (Musl.Stdio.ExitKeep.phase ph),idKept.trans h.processId,
    fun t c => h.tidBound t (ph.current ▸ c)⟩

theorem Resources.clearTid {base m m' tid p} (h : Resources base m) (set : ClearChildTidSet m m' tid p)
    (cur : m.current = some tid) : Resources base m' := by
  have update := set
  obtain ⟨task,found,eq⟩ := update
  let changed := {task with clearChildTid := p}
  have before : m.currentTask? = some task := by simp [KernelData.currentTask?,cur,found]
  have after : m'.currentTask? = some changed := by rw [eq]; simp [KernelData.currentTask?,cur,task?_setTask,changed]
  have space : m'.currentSpace? = m.currentSpace? := by rw [KernelData.currentSpace?,after,KernelData.currentSpace?,before,eq]; rfl
  have proc : m'.currentProcess? = m.currentProcess? := by rw [KernelData.currentProcess?,after,KernelData.currentProcess?,before,eq]; rfl
  have same : SameMem m m' := ⟨space,eq ▸ rfl,eq ▸ rfl⟩
  have ready := h.heap.ready
  refine ⟨same.heapSys h.heap ⟨set.currentQuiet ready.quiet,set.noKvm ready.kvm,
    fun t a handle => ready.noHandler t a (set.handlerAt.mp handle)⟩ proc,proc.trans h.process,
    same.files.trans h.files,set.noArmedTimer h.unarmed,h.lookup.clearTid set cur,
    h.offSpace.trans (Linux.OffSpace.of_backing (eq ▸ rfl)) (congrArg (fun sp : Option AddressSpace => sp.getD {}) h.lookup.selected),h.exitKeep.trans (exitKeepClearTid set),?_,fun t c => h.tidBound t (set.current ▸ c)⟩
  exact Eq.trans (by rw [after,before]; rfl) h.processId

/-- The exact phase and clear-child-TID updates from the two TLS syscalls
    preserve page allocation, process limits and the filesystem catalog. -/
theorem resourcesReply {base} {x y : MachineState} {tid f F site cont stack regs ans}
    (ag : Agrees Img.instrs.lifting x) (hp : PendingCall x tid f site cont stack regs) (res : Resources base x.machine.external)
    (fn : Img.image.func f = some F) (hb : ∃ b, F.blocks cont = some b) (ha : ∃ a, Img.image.blockAddr f cont = some a)
    (valid : tlsReply (x.machine,.reply ans)) (actual : vm.step x (.reply ans) = .next y []) : Resources base y.machine.external := by
  obtain ⟨empty,kind⟩ := valid
  cases empty
  obtain ⟨a,addr⟩ := ha
  obtain ⟨b,block⟩ := hb
  have ready := res.heap.ready
  have finish {k scope' z} (h : Resources base k) (cur : k.current = some tid)
      (ret : CallReturns Img.instrs.lifting x [] tid f cont stack b k scope' z) : Resources base y.machine.external := by
    obtain rfl := (StepResult.next.inj (ret.step.symm.trans actual)).1
    exact h.phase ret.store cur
  rcases kind with arch | setTid
  · obtain ⟨num,cmd,pointer⟩ := pendingRegisters hp arch
    have fs : (callArguments regs).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS := by rw [cmd]; rfl
    have low : (callArguments regs).arg2.toNat < Syscalls.Memory.Range.taskSize := by rw [pointer]; decide
    obtain ⟨_,_,_,ph,_,ret⟩ := hp.reply_archPrctl ag ready.quiet num fs low ready.kvm.allKvmReferenced
      fn block addr (ready.noHandler tid a)
    exact finish (res.phase ph hp.current) (ph.current.trans hp.current) ret
  · obtain ⟨num,_⟩ := pendingRegisters hp setTid
    obtain ⟨_,_,_,set,_,ret⟩ := hp.reply_setTidAddress ag ready.quiet num ready.kvm.allKvmReferenced
      (res.tidBound tid hp.current) fn block addr (ready.noHandler tid a)
    exact finish (res.clearTid set hp.current) (set.current.trans hp.current) ret

end ProvableZdr.Llama2c.Main.Startup.Status

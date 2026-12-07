import ProvableZdr.Llama2c.Musl.Fn.ExitFootprint
import ProvableZdr.Llama2c.Musl.Fn.FiniArray.Launch
import ProvableZdr.Llama2c.Calls.SlotLayout

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng
open ProvableZdr.Llama2c.Exit.History

theorem exitLockAddress : lockAddr=(0x417328 : Ptr) := by
  change X86Proofs.VM.Placement.symOfKeys Img.linkKeys "exit_lock.0" = _
  decide +kernel

/-- Runtime observations used by setup's drained exit. The fini-array
    callback and weak GOT word are the words installed by the loader. -/
structure ExitCells (m : KernelData) : Prop where
  globals : Crt.FiniArray.Globals m
  lock : Readable m lockAddr 4 ∧ Writable code m lockAddr 4 ∧ memLoad m lockAddr 32=0
  tid : Readable m (0x418078+0x30) 4 ∧ memLoad m (0x418078+0x30) 32≠0
  process : ∀ t, CallsTaskEntry m t → LinuxUserProofs.VM.ExitReady m t

/-- Words inspected by drained shutdown before its first external effect.
    The four FILE words are the two cursor equalities required at setup exit. -/
def exitWords : List (Ptr × Nat) :=
  [(Crt.FiniArray.first,64),(Crt.Dtor.weakSlot,64),(0x417328,32),(0x4180a8,32),
   (stdin+8,64),(stdin+16,64),(stdout+40,64),(stdout+56,64)]

theorem exitWordBounds : ∀ r∈exitWords, 0x416fa0≤r.1.toNat ∧ r.1.toNat+r.2/8≤0x4180ac := by
  unfold exitWords; decide +kernel

/-- The preserved memory observations are independent of the process-side
    exit condition, which may be supplied at the returned store. -/
structure ExitMemoryFrame (m k : KernelData) : Prop where
  read : ∀ p n, (p,n)∈exitWords → Readable m p (n/8) → Readable k p (n/8)
  lock : Writable code m 0x417328 4 → Writable code k 0x417328 4
  flag : Readable m Crt.Dtor.completed 1 → Readable k Crt.Dtor.completed 1
  flagWrite : Writable code m Crt.Dtor.completed 1 → Writable code k Crt.Dtor.completed 1
  words : ∀ p n, (p,n)∈exitWords → Readable m p (n/8) → memLoad k p n=memLoad m p n

theorem ExitMemoryFrame.trans {m k dst} (a : ExitMemoryFrame m k) (b : ExitMemoryFrame k dst) :
    ExitMemoryFrame m dst :=
  ⟨fun p n h rd => b.read p n h (a.read p n h rd),fun wr => b.lock (a.lock wr),
    fun rd => b.flag (a.flag rd),fun wr => b.flagWrite (a.flagWrite wr),
    fun p n h rd => (b.words p n h (a.read p n h rd)).trans (a.words p n h rd)⟩

/-- Exit eligibility at a call is conditional on entering as the sole current task. -/
abbrev ExitProcess (m : KernelData) := ∀ t, CallsTaskEntry m t → LinuxUserProofs.VM.ExitReady m t

namespace ExitProcess

theorem tables {a b : KernelData} (tasks : b.tasks=a.tasks) (cur : b.current=a.current)
    (procs : b.processes=a.processes) (notify : b.notifyingChild=a.notifyingChild)
    (ns : b.hostFacts.nestedPidNamespace=a.hostFacts.nestedPidNamespace)
    (sockets : b.sockets=a.sockets) (h : ExitProcess a) : ExitProcess b := by
  intro tid active
  obtain ⟨quiet,positive,t,p,only,fresh⟩ := h tid (active.of_tasks cur.symm tasks.symm)
  have lookup (id : Tid) : b.task? id=a.task? id := congrArg (fun table => table.get? id) tasks
  refine ⟨quiet.of_tasks cur tasks,positive,t,p,⟨(lookup _).trans only.found,?_,
    tasks ▸ only.alone,only.robust,?_,?_,only.modeled,notify.trans only.notifying,only.zombies.of_processes procs⟩,fresh⟩
  · unfold KernelData.process?; rw [procs]; exact only.group
  · simpa only [ExitNamespaceReady,KernelData.process?,ns,procs] using only.namespaceReady
  · unfold KernelData.childrenOf; rw [procs]; exact only.children

end ExitProcess

structure ExitFrame (m k : KernelData) : Prop where
  memory : ExitMemoryFrame m k
  process : ExitProcess m → ExitProcess k

theorem ExitFrame.trans {m k out} (p : ExitFrame m k) (q : ExitFrame k out) : ExitFrame m out :=
  ⟨p.memory.trans q.memory,fun h => q.process (p.process h)⟩

theorem ExitMemoryFrame.same {m k} (view : Memory.space k=Memory.space m)
    (load : ∀ p bits, memLoad k p bits=memLoad m p bits) : ExitMemoryFrame m k := by
  have read {p n} (h : Readable m p n) : Readable k p n :=
    ⟨h.1, Accessible.of_space' view h.2⟩
  have write {p n} (h : Writable code m p n) : Writable code k p n :=
    ⟨h.1, Accessible.of_space' view h.2.1, fun x hx => Apart.of_space' view (h.2.2 x hx)⟩
  exact ⟨fun _ _ _ => read, write, read, write, fun p n _ _ => load p n⟩

end ProvableZdr.Llama2c.ReadCheckpoint

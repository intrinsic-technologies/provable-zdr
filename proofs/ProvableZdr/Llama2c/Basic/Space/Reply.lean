import LinuxUserProofs.VM.ReplyCurrent

/-!
# Replies to calls that change the caller's address space

`PendingCall.reply_memory_ok` and `replyEvery_of_memory` (lean-x86-proofs) need a call to keep
every address space. `mmap`, `mprotect` and `brk` change the caller's. What the VM needs of such a
call is that the code stays in the caller's address space (`CodeInSpace`), so these versions take
exactly that, and keep the current task, the tasks and the processes.

- `reply_space_ok`: an accepted answer list returns to block `cont` with the registers the call
  returned (`ReturnedRegs`, `CallReturns`).
- `replyEvery_space`: every reply is answered (`ReplyEvery`), from a lemma over every answer list
  (R3's `mmapAnon_every`, `mprotect_every`, `brk_grow_every`) and one answer list that returns.
-/

namespace ProvableZdr.Llama2c.Basic.Space

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Syscall

variable {img : Image KernelData} {K : Knows} {L : Lifting img K} {x : State img}
  {t : Tid} {f : Sym} {site cont : Nat} {s : List (Frame KernelData)} {regs : Values Value Reg.count}

/-- **What a call that changes only address spaces leaves for the VM**, from the kernel data `k`
it is made at, for task `t`, to the kernel data `k'`: the current task, the tasks and the processes
kept, and the code still in `t`'s address space. -/
structure SpaceReturn (img : Image KernelData) (k k' : KernelData) (t : Tid) : Prop where
  current : k'.current = k.current
  tasks : k'.tasks = k.tasks
  processes : k'.processes = k.processes
  code : ∀ task, k.task? t = some task → CodeInSpace img k task.space → CodeInSpace img k' task.space

/-- **A reply that returns, for a call that changes address spaces.** As
`PendingCall.reply_memory_ok`, for a call whose kernel data keeps the current task, the tasks and
the processes and keeps the code in the caller's address space (`SpaceReturn`). -/
theorem reply_space_ok (h : Agrees L x) {n a : BitVec 64} {F : Func KernelData}
    {body : Body KernelData} (hp : PendingCall x t f site cont s regs)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = n)
    {answers : List Syscalls.Answer} {value : BitVec 64} {k' : KernelData}
    (hok : Syscalls.execute x.machine.external n (callArguments regs) answers profileCpu =
      .ok ⟨.returns value, k', []⟩)
    (hrestart : Syscalls.Errno.restartCode? value = none)
    (hspace : SpaceReturn img x.machine.external k' t)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a) :
    ∃ scope z, ReturnedRegs regs value scope ∧
      CallReturns L x answers t f cont s body k' scope z := by
  obtain ⟨task, e, htask, hphase, hnum, hargs, hcont⟩ := hp.entry
  have hrip : (e.complete value).RIP = a := by
    have := (hcont value).1
    rw [haddr, Option.some.injEq] at this
    exact this.symm
  have hq := hquiet.task hp.current htask
  have look (u : Tid) : k'.task? u = x.machine.external.task? u := by
    unfold KernelData.task?
    rw [hspace.tasks]
  have current := hspace.current.trans hp.current
  have found := (look t).trans htask
  let out := k'.setTask t {task with phase := .user}
  have engine := engine_reply_returns x.machine t task task e e answers ⟨.returns value,k',[]⟩ value
    hp.current htask hphase hq.filters (by rw [hnum,hargs,hnumber]; exact hok)
    rfl hrestart current found hphase hq.signals hq.notify (hq.noRseq.of_tasks hspace.tasks).areasKept
  have noHandler : ¬HandlerAt k' t a :=
    fun bad => hhandler ((HandlerAt.congr (k₀ := x.machine.external) (k := k') (by rw [look])
      hspace.processes).mp bad)
  have step : ReplyReturns L x answers t f cont s body task e value k' := by
    refine h.reply_returns_currentSpace (task' := {task with phase := .user}) hp.current
      hp.position htask engine current (by rw [task?_setTask]; simp) rfl rfl ?_ ?_
      (hcont value).1 (hcont value).2.1 hF hb (hrip ▸ hhandler) ?_
    · intro u other
      rw [task?_setTask, ite_eq_right (Ne.symm other), look]
    · intro hc
      obtain ⟨space, selected, code⟩ := hspace.code task htask hc
      refine ⟨space, ?_, code⟩
      change (k'.setTask t _).space? task.space = some space
      unfold KernelData.space? at selected ⊢
      exact selected
    · rw [hrip]
      exact fun hh => noHandler ((HandlerAt.congr (k₀ := k') (k := out)
        (by rw [task?_setTask, found]; simp) rfl).mp hh)
  obtain ⟨z, hz⟩ := step.callReturns current found hphase
  exact ⟨_,z,(hcont value).2.2,hz⟩

/-- **Every reply to a call that changes address spaces.** As `replyEvery_of_memory`, for a call
each of whose results `R` allows changes only address spaces (`SpaceReturn`) and raises no armed
count, with an answer list on which it returns. -/
theorem replyEvery_space (h : Agrees L x) {n a : BitVec 64} {F : Func KernelData}
    {body : Body KernelData} (hp : PendingCall x t f site cont s regs)
    (halone : OnlyTask x.machine t) (R : BitVec 64 → KernelData → Prop)
    (hquiet : CurrentQuiet x.machine.external) (hnumber : callNumber regs = n)
    (hexec : ∀ answers, (∃ err, Syscalls.execute x.machine.external n (callArguments regs) answers
        profileCpu = .error (.input err)) ∨
      ∃ value k', R value k' ∧ Syscalls.execute x.machine.external n (callArguments regs) answers
        profileCpu = .ok ⟨.returns value, k', []⟩)
    (hspace : ∀ value k', R value k' → SpaceReturn img x.machine.external k' t)
    (hrestart : ∀ value k', R value k' → Syscalls.Errno.restartCode? value = none)
    (harmed : ∀ value k', R value k' → armedCount k' ≤ armedCount x.machine.external)
    (hsome : ∃ answers value k', R value k' ∧ Syscalls.execute x.machine.external n
      (callArguments regs) answers profileCpu = .ok ⟨.returns value, k', []⟩)
    (hF : img.func f = some F) (hb : F.blocks cont = some body)
    (haddr : img.blockAddr f cont = some a) (hhandler : ¬HandlerAt x.machine.external t a) :
    ReplyEvery K t x where
  some := by
    obtain ⟨answers, value, k', hR, hok⟩ := hsome
    obtain ⟨scope, z, -, hret⟩ := reply_space_ok h hp hquiet hnumber hok (hrestart value k' hR) (hspace value k' hR)
      hF hb haddr hhandler
    exact ⟨answers, z, hret.step⟩
  every answers := by
    rcases hexec answers with ⟨err, hrej⟩ | ⟨value, k', hR, hok⟩
    · exact .inl (hp.reply_input hquiet (by rw [hnumber]; exact hrej))
    · obtain ⟨scope, z, -, hret⟩ := reply_space_ok h hp hquiet hnumber hok (hrestart value k' hR) (hspace value k' hR)
        hF hb haddr hhandler
      refine .inr ⟨z, _, hret.step, hret.running,
        hret.onlyTask (hspace value k' hR).tasks halone, ?_, ?_⟩
      · rw [hret.store.armedCount]
        exact harmed value k' hR
      · rw [hret.store.processes]
        exact (hspace value k' hR).processes

end ProvableZdr.Llama2c.Basic.Space

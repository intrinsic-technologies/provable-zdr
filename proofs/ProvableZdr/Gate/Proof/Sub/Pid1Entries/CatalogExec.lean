import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextGroup
import ProvableZdr.Gate.Proof.Machine.ProcessExec

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs Walk Execs

/-- On the measured task layout the caller is its group's only thread. The loader
may install a new image or release a departing task's filesystem context. -/
private theorem execBody {q : FsContext → Prop} {k : KernelData} {tid task raw child}
    (all : All q k) (sockets : OnlyVsockSockets k) (current : k.current = some tid)
    (found : k.task? tid = some task) (facts : Facts k child) :
    Outcomes (fun g => g = k) (fun _ g => All q g) (Execve.execute raw) := by
  let cleared := k.setTask tid (LinuxLemmas.Execve.limitCleared task)
  let refreshed := k.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have ret0 : ∀ g, g = k → All q g := fun _ eq => eq ▸ all
  have ret1 : ∀ g, g = refreshed → All q g := fun _ eq => eq ▸ of_table_eq rfl all
  have retL : ∀ g, g = cleared → All q g := fun _ eq => eq ▸ of_table_eq rfl all
  have task0 : ∀ g, g = k → g.currentTask? = some task := by
    rintro g rfl
    simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = refreshed → g.current = some tid := by rintro g rfl; exact current
  have leaf (work : PendingExec) : Outcomes (fun g => g = refreshed)
      (fun _ g => All q g) (Execve.complete work) := by
    intro ctx last out eq accepted
    have edit := FsContextExit.execComplete ctx.kernel work (.tables rfl) accepted
    exact (edit.retained (ret1 _ eq) (by rw [eq]; exact sockets)).1
  have peersEmpty : ((k.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [ExitGroupCall.members facts.leaders found]
    simp
  intro ctx last out start ran
  exact Outcomes.execute (T := fun _ g => All q g) (raw := raw) current found peersEmpty
    (fun _ => ret0) (fun _ _ => retL) (fun _ => ret1) leaf start ran

theorem execve (q : FsContext → Prop) : RawRows q [59] := by
  intro h s w tid answers r call _ src _ member ran old
  have nr : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨child, facts⟩ := src.machine.procs
  rw [nr] at ran
  refine (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextGroup
    ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.dispatch) (q := q)
    (handler := fun a => growingStacks (Execve.execute a)) rfl ?_ ran
  intro last out wrapped
  apply KernelFrame.stack_retries (Q := fun _ k => All q k) _ wrapped
  intro ctx final value grows accepted
  apply execBody (of_table_eq (grows_table grows) old) _ (grows.quiet.current.trans current)
    (by simpa only [KernelData.task?, grows.quiet.tasks] using found)
    (grows.induct_state (A := fun k => Facts k child) facts (fun _ _ _ _ _ _ prior => prior.grow ..)) rfl accepted
  exact grows.induct_state (A := OnlyVsockSockets) src.machine.sockets (by
    intro k id start n region _ before
    unfold StackGrowth.grow
    split <;> exact before)

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog

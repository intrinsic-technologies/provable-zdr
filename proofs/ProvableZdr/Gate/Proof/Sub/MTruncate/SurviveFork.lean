import ProvableZdr.Gate.Contracts.Launch.ForkCreated
import ProvableZdr.Gate.Contracts.Launch.ForkReplyAnswer
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Sub.MTruncate.ChildPresent
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitResult

/-! `ForkPresent`: a positive PID-1 fork leaves the returned child's process in the table.

The fork handler inserts the process led by the PID it returns (`fork_created_task_and_process`),
and the completion keeps every process row (`ScheduleRows.Kept.groups`). A blocked PID-1 call is
never a fork (`SavedCtx`), so the call is a reply. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Contracts.Attempt

private theorem isSome_of_map {α β : Type} {f : α → β} {a b : Option α} (eq : a.map f = b.map f)
    (present : b.isSome = true) : a.isSome = true := by
  cases a <;> cases b <;> simp_all

/-- A positive return from the fork handler names a process the handler inserted. -/
theorem fork_positive_process {k : KernelData} {answers : List Answer} {cpu : CpuInfo}
    {value : BitVec 64} {last : Context} (selected : k.current = some pid1)
    (ran : Fork.execute.run {kernel := k, answers, cpu} = .ok (value, last)) (pos : 0 < value.toInt) :
    (last.kernel.process? (⟨value.toInt.toNat⟩ : Tid).toProcessId).isSome = true := by
  rcases fork_result_bounds _ _ _ ran with err | ⟨lo, hi⟩
  · omega
  obtain ⟨rest, packet, fresh⟩ := fork_answer_of_positive selected pos ran
  obtain ⟨parent, entry, proc, space, files, fs, task, phase, process, vm, table, context, spec⟩ :=
    fork_success_lookups ran
  have converted : BitVec.ofNat 64 value.toInt.toNat = value := by
    change BitVec.ofInt 64 (Int.ofNat value.toInt.toNat) = value
    simp [Int.toNat_of_nonneg (show 0 ≤ value.toInt by omega)]
  have raw : Fork.execute.run {kernel := k, answers := .value value.toInt.toNat :: rest, cpu} =
      .ok (BitVec.ofNat 64 value.toInt.toNat, last) := by
    rw [converted, ← packet]; exact ran
  obtain ⟨_, _, _, _, _, group, found, _⟩ := fork_created_task_and_process selected task phase process
    vm table context spec value.toInt.toNat (by omega) (by omega) fresh rest cpu raw
  simp only [found, Option.isSome_some]

/-- A reply to PID 1's fork that records a positive value leaves that PID's process in the table. -/
theorem reply_fork_present {h s w u es answers c} {n : Int}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 57) (res : c.result = some n) (pos : 0 < n) :
    (u.external.process? (⟨n.toNat⟩ : Tid).toProcessId).isSome = true := by
  obtain ⟨actor,num,raw,rval⟩ := c
  change actor = pid1 at pid
  subst actor
  obtain ⟨ref,_,_,_,_⟩ := call_reply (e := ⟨s,.reply answers,u,es⟩) rfl call
  obtain ⟨found,_,selected⟩ := ref_task ref
  obtain ⟨r,dispatch,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call rfl
  change num = 57 at nr
  subst num
  obtain ⟨frame,v,last,ran,same,out⟩ := ForkRows.result_raw mi selected dispatch
  have quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false := by
    intro t get
    -- The fork handler settles PID 1's row (`forkSettled`), which keeps its signal state.
    have q := inv.endpoint.pid1Quiet.not_pending found
    obtain ⟨t0, was, settled⟩ := frame.pid1_of get
    rw [found] at was
    cases was
    exact (congrArg Task.signalPending settled).trans q
  obtain ⟨value,_⟩ := Cleanup.completed_reply_observation call out quiet complete
  change rval = some v.toInt at value
  change rval = some n at res
  rw [res] at value
  obtain rfl : n = v.toInt := Option.some.inj value
  have born := fork_positive_process selected ran pos
  rw [← same] at born
  have ready := frame.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  have after := KernelFrame.completion ready (fun ctx fp eq => by rw [out] at eq; cases eq) complete
  exact isSome_of_map (after.rows.groups _) born

/-- `ForkPresent` for any source record that carries the machine invariant. -/
theorem forkPresent {Src : List Edge → KernelState → Prop}
    (srcMachine : ∀ {h : List Edge} {s : KernelState}, Src h s → MachineInv s) : ForkPresent Src := by
  intro h s w d u es c n inv src step call pid nr res pos
  have mi := srcMachine src
  rcases call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    exact reply_fork_present inv mi step call pid nr res pos
  · exfalso
    rw [pid] at dec
    obtain ⟨_,task,entry,wt,found,phase,number,_⟩ := call_resume dec call
    have saved := mi.pid1Ctx.2 task found
    rw [phase] at saved
    exact saved.2.1 (number.symm.trans nr)

end ProvableZdr.Gate.Proof.Sub.MTruncate

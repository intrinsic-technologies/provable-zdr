import ProvableZdr.Llama2c.MapWeights.ImmediateNotify
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.MapWeights.FaultExit
open X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition

private theorem immediateKernel {k : KernelData} {tid task proc} (h : StagedKillAlone k tid task proc)
    (user : task.phase = .user) (quiet : task.signalPending = false)
    (fresh : proc.groupExit = none) (clear : task.clearChildTid = 0) (addr : BitVec 64) :
    let base := pushTrappedAt k tid task addr
    ∃ final, Syscalls.runOutcome base [] (Syscalls.Exit.fatal task.process (.killed Signal.SIGSEGV true)) =
      .ok ⟨.exits,final,[.exit task.process (.killed Signal.SIGSEGV true)]⟩ ∧
      (∀ id,final.task? id = none) ∧ observed final = observed k := by
  intro base
  let trapped := {task with phase := .trapped (pushTrapAt addr)}
  let status := ExitStatus.killed Signal.SIGSEGV true
  have single : StagedKillAlone base tid trapped proc :=
    ⟨by change (k.setTask tid trapped).task? tid = _; rw [task?_setTask,ite_eq_left rfl],
      h.group,toList_setTask_alone h.alone,h.robust,h.outsideInit,h.children,h.modeled,h.external,
      h.notifying,h.zombies.of_processes rfl⟩
  obtain ⟨exiting,_,_,found⟩ := ExitingAlone.trapped single.exitAlone (trap:=pushTrapAt addr) rfl status
  obtain ⟨final,steps,empty,same⟩ := immediateStages exiting rfl rfl found h.outsideInit
  obtain ⟨_,_,_,list,_⟩ := exiting.task
  have members : base.threadsInOrder trapped.process = [(tid,trapped)] := by
    change ((base.tasks.toList.filter _).mergeSort _) = _
    simp [single.alone]
  have ran := fatal_group_alone_runs base tid trapped proc status (pushTrapAt addr) single.group members
    rfl single.robust clear single.exitAlone.namespaceReady.notGlobal
    (by rw [← Std.TreeMap.length_toList,list]; rfl) final _ steps
  rw [startGroupExit_user_trapped base tid task proc status _ user] at same
  exact ⟨final,by simpa only [stagedWork,fresh,Option.getD_none] using ran,empty,same.trans (observedAtStart user quiet)⟩

/-- When clear-child-TID is zero, this very run decision delivers the trap
    and publishes the process's termination, preserving all observations. -/
theorem immediateStore {l : Launch} {x : State Img.image} {t}
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (h : StoreFaultThread Img.instrs.knows Img.image l.tid t)
    (safe : Safe l.initial x.machine l.tid l.ports)
    (user : h.task.phase = .user) (quiet : h.task.signalPending = false)
    (clear : h.task.clearChildTid = 0) (i : StepInputs) :
    ∃ y, (linuxUserVM Img.image Img.instrs.knows).step x (.run i) =
        .next y [.trap l.tid (pushTrapAt h.form.addr),.exit h.task.process (.killed Signal.SIGSEGV true)] ∧
      Safe l.initial y.machine l.tid l.ports ∧ armedCount y.machine.external = armedCount x.machine.external ∧
      ∀ id, y.machine.external.task? id = none := by
  have memory := (ag.running run).1
  have alone := memory ▸ h.alone
  obtain ⟨final,ran,gone,same⟩ := immediateKernel alone user quiet h.uncommitted clear h.form.addr
  obtain ⟨_,engine⟩ := h.site.unrepaired ag run alone.group h.fatal (memory ▸ h.noGrowth i)
  rw [show (pushTrappedAt x.machine.external l.tid h.task h.form.addr).clearUnkillable h.task.process =
      pushTrappedAt x.machine.external l.tid h.task h.form.addr by simp [KernelData.clearUnkillable,alone.outsideInit],
    ran] at engine
  obtain ⟨y,go,_⟩ := h.retired ag run clear i
  have reached := (step_next go).1
  rw [engine] at reached
  have store : y.machine.external = final := (congrArg (fun z : KernelState => z.external) (Step.Result.next.inj reached).1).symm
  exact ⟨y,go,safeOfGone safe (store ▸ same) (store ▸ gone),store ▸ observedCount same,store ▸ gone⟩

end ProvableZdr.Llama2c.MapWeights.FaultExit

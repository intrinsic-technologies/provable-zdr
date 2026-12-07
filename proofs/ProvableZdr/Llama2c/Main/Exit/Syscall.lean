import ProvableZdr.Llama2c.Main.Exit.SiteAddress
import ProvableZdr.Llama2c.Main.Exit.Pending
import ProvableZdr.Llama2c.Main.Startup.InstructionFetch

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.CallLegs

set_option maxHeartbeats 700000

private theorem syscallClean : Startup.Instruction.ordinary 0x40cb28 = true := by
  delta Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

/-- A clean decode certificate at the linked PC supplies both frozen observations of a run. -/
theorem ordinaryObserved {l : Launch} {x : State Img.image} {u pc} (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid u) (at_ : Thread.pc Img.image u = some pc)
    (lo : 0x401000 ≤ pc.toNat) (hi : pc.toNat+15 ≤ 0x401000+69718)
    (clean : Startup.Instruction.ordinary pc = true) (inputs : StepInputs) : Observed l x.machine (.run inputs) := by
  obtain ⟨actual,window⟩ := Startup.Instruction.fetch ag run
  rw [Option.some.inj (actual.symm.trans at_)] at window
  change Startup.Instruction.cleanForm (X86.Decode.selectForm features64 (Startup.Instruction.window pc)) = true at clean
  rw [←window lo hi] at clean
  cases selected : X86.Decode.selectForm features64 (fetchBytes x.machine) with
  | error _ => rw [selected] at clean; contradiction
  | ok form =>
    rw [selected] at clean
    have allowed : (!Forbidden form) = true := clean
    refine ⟨by simp [Composition.callAt],?_⟩
    intro q mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨form,selected,by simp only [AllowedIn,allowedAt,allowed,Bool.true_or]⟩

/-- At the linked exit_group instruction every accepted decision is safe and a productive
continuation is enabled. The rank counts productive decisions until termination.
An expiry leaves the instruction and its argument intact and consumes one timer. -/
theorem finishSiteOfStatus {l : Launch} {status : BitVec 32} (allowed : status=0 ∨ status=1) (budget : Nat) {x : State Img.image} {u : Thread KernelData}
    (agree : Agrees Img.instrs.lifting x) (run : Running x l.tid u) (site : Exit.Raw.AtSyscall status u)
    (safe : Safe l.initial x.machine l.tid l.ports) (ready : ExitReady x.machine.external l.tid)
    (only : OnlyTask x.machine l.tid)
    (owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, x.machine.external.socket? id = none)
    (room : 6 + armedCount x.machine.external ≤ budget) : ExitPath l x.machine budget := by
  induction budget generalizing x u with
  | zero => omega
  | succ b ih =>
    obtain ⟨t, found, user⟩ := run.user
    have store := ((agree.tasks l.tid _ run.position).user found user).2.2.2.2.2
    obtain ⟨raw, args, _, _, _, _, _, _, inst, syscall, argLive, nr, _, _⟩ := site.endpoint (store ▸ ready)
    obtain ⟨_, enabled, _⟩ := agree.run_call Img.instrs run inst syscall {}
    apply ExitPath.turn (SiteState.running agree run site.pc (.inl (by decide)))
      (StateFacts.of_running agree run) safe (advanceOfProductive (step_next enabled).1 rfl)
    intro d passive
    rcases agree.lone_call Img.instrs run only inst syscall d with reject | ⟨rfl,sched⟩ |
        ⟨inputs,y,rfl,go,ag,one,phase,regs,pending,num,live⟩ | ⟨file,answers,rfl,_⟩ |
        ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl (.inl (step_reject.mp reject))
    · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
    · have captured : (callArguments regs).arg1 = status.signExtend 64 := by
        change regs[7].get 64 = _
        rw [live 7 (by decide) argLive]
        exact raw.argument _ _ _ inst
      obtain ⟨task, entry, selected, hp, _⟩ := pending.entry
      have valid : (callArguments regs).arg1 = 0 ∨ (callArguments regs).arg1 = 1 := by
        rw [captured]
        rcases allowed with rfl | rfl <;> decide
      have observations := ordinaryObserved agree run site.pc (by decide) (by decide) syscallClean inputs
      have owner' : ∀ t, y.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId := by
        obtain ⟨old,now,was,isNow,same,_⟩ := phase.task?
        intro t hit
        obtain rfl := Option.some.inj (hit.symm.trans isNow)
        exact same.trans (owner old was)
      have absent' : ∀ id, y.machine.external.socket? id = none := by
        obtain ⟨_,_,_,_,_,kernel⟩ := phase
        intro id
        rw [kernel]
        exact absent id
      have transferred := pendingSafe (s := x.machine) phase safe selected hp
      have pendingSafe' := safeAtKernel (s := {x.machine with external := y.machine.external}) (t := y.machine) rfl transferred
      refine .inr ⟨_,(step_next go).1,observations,?_⟩
      apply (exitGroupSitesOfStatus ag pending (num.trans nr) valid (ready.phaseChanged phase) pendingSafe'
          one owner' absent').weaken
      rw [phase.armedCount]
      omega
    · rcases agree.trigger_every file answers with reject | ⟨_,st,dl,tm,found,target,_,go,spent⟩
      · exact .inl (.inl (step_reject.mp reject))
      · exact .inr ⟨_,(step_next go).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
          ih (agree.expired ..) (run.expired ..) (site.withStore _)
            (BuildTokenizerSampler.safeAfterExpiry dl tm safe found target) ready.expired
            (onlyTask_expiredKernel only file st dl tm) owner absent (by omega)⟩
    · obtain ⟨_,_,alone,_⟩ := ready.alone
      exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
    · exact .inl (.inl (engine_network_absent id event (absent id)))
    · exact passive.elim

theorem finishSite {l : Launch} (budget : Nat) {x : State Img.image} {u : Thread KernelData}
    (agree : Agrees Img.instrs.lifting x) (run : Running x l.tid u) (site : Exit.Raw.AtSyscall 0 u)
    (safe : Safe l.initial x.machine l.tid l.ports) (ready : ExitReady x.machine.external l.tid)
    (only : OnlyTask x.machine l.tid)
    (owner : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId)
    (absent : ∀ id, x.machine.external.socket? id = none)
    (room : 6 + armedCount x.machine.external ≤ budget) : ExitPath l x.machine budget :=
  finishSiteOfStatus (.inl rfl) budget agree run site safe ready only owner absent room

end ProvableZdr.Llama2c.Main.Exit

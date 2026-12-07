import ProvableZdr.Llama2c.Main.Startup.InstructionSites
import ProvableZdr.Mallocng.Contracts
import LinuxUserProofs.Step.Growth.Kill

namespace ProvableZdr.Llama2c.Main.Startup.Instruction
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open X86.Runtime X86.Machine X86.Helpers X86.UserProcess LinuxUser.Machine LinuxUserProofs.Platform
set_option maxRecDepth 12000

/-- Three fatal fallback instructions in __init_libc and __init_tls. -/
def haltSites : List (BitVec 64) := [0x405e6b,0x405e89,0x40cace]

theorem linkedByte (j : Nat) (bound : j<69718) :
    (Img.load1Section.address+BitVec.ofNat 64 j,Img.load1Section.bytes.getD j)∈Img.code := by
  apply Prelude.ImageSections.mem_toCodeMap.mpr
  refine ⟨Img.load1Section,List.mem_singleton_self _,?_⟩
  have inside : j<Img.load1Section.bytes.toList.length := by rw [chunked_toList_length]; exact bound
  exact (mem_codeRange_iff ..).mpr ⟨⟨j,inside⟩,by rw [chunked_getElem_toList]⟩

private theorem halted {pc : BitVec 64} (member : pc∈haltSites) : KernelAt Img.code pc .hlt := by
  intro b hb
  have one : b=(pc,0xf4) := List.mem_singleton.mp hb
  rw [one]
  simp only [haltSites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact linkedByte 0x4e6b (by decide)
  · exact linkedByte 0x4e89 (by decide)
  · exact linkedByte 0xbace (by decide)

/-- A user HLT raises #GP. Any accepted handling of that trap contributes a
    trap event, including delivery to a registered signal handler. -/
private theorem haltHasEvent (s : KernelState) (tid : Tid) (task : Task) (inputs : StepInputs)
    (current : s.external.current=some tid) (found : s.external.task? tid=some task) (user : task.phase=.user)
    (space : (s.external.space? task.space).isSome=true) (ready : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s)
    (code : CodeAt s.external s.RIP [0xf4]) (low : s.RIP.toNat+1≤Memory.userLimit) (y : KernelState) :
    Engine.step Spec.P s (.run inputs)≠.next y [] := by
  obtain ⟨ref,selected,_⟩ := userExecution?_of current found user space
  have cpl : s.CPL=3 :=
    letI : Bindings := Profile.bindings inputs.tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨Platform.translate (pageFaultPresent:=inputs.pageFaultPresent)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
    letI := memoryModel inputs.tsc inputs.pageFaultPresent
    (ReadyToStep.model (s:=s) ready).cpl
  let after_ := Hlt.afterHlt (attemptState s inputs.bits) tid task
  have step := Hlt.hlt_step inputs.tsc inputs.pageFaultPresent (attemptState s inputs.bits) tid task
    (ReadyToStepAt.attemptState ready inputs.bits) current found user code low
  have ok := refusal_of_codeAt s [0xf4] (by decide) code low
  have trapped : after_.external.task? tid=some {task with phase:=.trapped (Hlt.gpTrap s 0)} := by
    change (s.external.setTask tid {task with phase:=.trapped (Hlt.gpTrap s 0)}).task? tid=_
    rw [task?_setTask]
    simp
  have selected' : after_.external.current=some tid := current
  have classify : Attempt.classify tid after_=.trap (Hlt.gpTrap s 0) after_ := by
    simp [Attempt.classify,selected',trapped]
  have repair : Attempt.repairWrite? after_.external tid (Hlt.gpTrap s 0)=none := rfl
  have grow : Attempt.growStack? after_.external tid (Hlt.gpTrap s 0) (inputs.failingStackGrowth==some 0)=none := by
    simp [Attempt.growStack?,Trap.is,Hlt.gpTrap,PF_Exception,guard,failure]
  obtain ⟨caller,located,_⟩ := taskAt?_of_task? trapped
  simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,↓reduceIte,selected]
  unfold Attempt.run
  simp only [cpl,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  unfold Attempt.runRestarting
  simp only [ok]
  erw [step]
  dsimp only [after_] at classify repair grow
  simp only [classify,repair,grow]
  erw [located]
  exact trapped_ne_next_nil _ _ _ _ _ y

theorem runningNotHalted {x : State Img.image} {tid t y inputs}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t)
    (bytes : KernelAt Img.code (Machine.ThreadContext.capture x.machine).RIP .hlt)
    (actual : Engine.step Spec.P x.machine (.run inputs)=.next y []) : False := by
  obtain ⟨task,found,user⟩ := run.user
  have rel := ag.instrRel run.current run.position found user
  obtain ⟨code,low⟩ := codeAt_of_codeIn (rel.code.mono bytes) (by decide) (by decide)
  obtain ⟨t',task',cur,found',_,space⟩ := rel.user
  cases Option.some.inj (run.current.symm.trans cur)
  cases Option.some.inj (found.symm.trans found')
  exact haltHasEvent x.machine tid task inputs run.current found user space
    (ReadyToStepAt.of_inputs (rel.readyOf code low (by decide))) code low y actual

theorem avoidsHalt {x : State Img.image} {tid t y inputs}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t) (_sys : Mallocng.HeapSys x.machine.external)
    (actual : Engine.step Spec.P x.machine (.run inputs)=.next y []) :
    (Machine.ThreadContext.capture x.machine).RIP∉haltSites := fun member => runningNotHalted ag run (halted member) actual

end ProvableZdr.Llama2c.Main.Startup.Instruction

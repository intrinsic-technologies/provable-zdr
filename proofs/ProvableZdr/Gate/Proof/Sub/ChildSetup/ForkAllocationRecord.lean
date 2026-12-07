import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkAllocation
import ProvableZdr.Gate.Contracts.Launch.ForkReply

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Pid1Prov Pid1OpenSites.Marker LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The successful reply pushes the kernel's fresh pipe on the same attempt and
retains its preparation flag. -/
theorem successfulAllocation_record {h s w a u es v} (which : Launch.Pipe2Which)
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after : Invariant installed (h ++ [⟨s,.reply a,u,es⟩]) u v)
    (next : SourceFacts (h ++ [⟨s,.reply a,u,es⟩]) u)
    (pend : Launch.PendingPipe2 which.fildes which.retPC s)
    (step : Engine.step P s (.reply a) = .next u es) (zero : u.regValue .rax = 0) :
    ∃ keys i old new, (monAt installed h).session.phase = .starting keys i ∧
      (monAt installed h).attempts[i]? = some old ∧
      (monAt installed (h ++ [⟨s,.reply a,u,es⟩])).session.phase = .starting keys i ∧
      (monAt installed (h ++ [⟨s,.reply a,u,es⟩])).attempts[i]? = some new ∧
      new.pipes = old.pipes.push s.external.freshPipe ∧ new.setupFailed = old.setupFailed := by
  let e : Edge := ⟨s,.reply a,u,es⟩
  obtain ⟨_,_,_,_,_,_,_,_,keys,i,old,phase,row,_,phase',outcome⟩ :=
    Launch.pipe2_reply_step inv src.machine after next.machine which.fildes_cases pend step
  rw [zero] at outcome
  obtain ⟨_,id,new,atNew,pushed,flag,_⟩ := outcome.resolve_left (fun bad => by cases bad.1)
  obtain ⟨other,atOther,same | ⟨_,c,actual,seen,who,nr,created,extended⟩⟩ :=
    active_pipes (e := e) inv after phase row
  · cases Option.some.inj (atOther.symm.trans atNew)
    have size := congrArg Array.size (same.symm.trans pushed)
    simp at size
  · cases Option.some.inj (atOther.symm.trans atNew)
    have origin : PipeAllocationAt h e i old.pipes.size old actual :=
      ⟨old,c,(Launch.monAt_starting_invariants inv.endpoint.monitor phase).2.1,row,rfl,rfl,
        fun _ _ => rfl,seen,who,nr,created,_,atNew,extended⟩
    have fresh := (allocation_pipe after next (tail := []) rfl origin).1
    exact ⟨keys,i,old,new,phase,row,phase',atNew,fresh ▸ extended,flag⟩

/-- A successful allocation changes precisely one entry of the pipe table. -/
theorem successfulAllocation_pipes {h s w a u es} (which : Launch.Pipe2Which)
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (pend : Launch.PendingPipe2 which.fildes which.retPC s)
    (step : Engine.step P s (.reply a) = .next u es) (zero : u.regValue .rax = 0) :
    u.external.pipes = s.external.pipes.insert s.external.freshPipe {} := by
  obtain ⟨c,hit,nr,addr,flags,_⟩ := pend.call
  obtain ⟨r,ran,done_⟩ := launch_reply_dispatch inv hit step
  rw [nr] at ran
  have bounds : (Engine.syscallArguments c.entry.context).arg1.toNat ∈ [0x451080,0x451088,0x451090] := by
    rw [addr]; cases which <;> decide
  have mode : (Engine.syscallArguments c.entry.context).arg2.setWidth 32 = OpenFlags.O_CLOEXEC := by
    rw [flags]; decide
  obtain ⟨⟨n,out⟩,tasks,_⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeReply
    ProvableZdr.Gate.Proof.Pid1Prov.prepPipeHandler) inv c bounds mode ran
  have old : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have found : r.kernel.task? pid1 = some c.task := by
    simpa only [KernelData.task?,tasks] using old
  obtain ⟨ref,ret⟩ := Contracts.Attempt.complete_returns out (fun t lookup => by
    cases Option.some.inj (lookup.symm.trans found)
    exact ⟨(Cleanup.pid1_signals_quiet inv).not_pending old,Launch.noNotify_of_machineInv mi old⟩) done_
  have val : u.regValue .rax = n := ret ▸ Contracts.Attempt.complete_rax ref.entry n
  obtain rfl := val.symm.trans zero
  obtain ⟨_,_,_,_,_,_,_,_,_,installed⟩ :=
    forkPipeChoice_after_install inv c (addr ▸ which.fildes_cases) mode ran out
  rw [ret]
  change r.kernel.pipes = _
  rw [installed]

end ProvableZdr.Gate.Proof.Sub.ChildSetup

import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeOrigins
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.FreshPipe

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls.Files
open Sub.Pid1OpenSites Pid1Prov

/-- The monitor's allocated pipe ID identifies the exact empty kernel pipe, including its page cache. -/
theorem freshAtAllocation {pre : List Edge} {e : Edge} {i n q id w v}
    (origin : PipeAllocationAt pre e i n q id)
    (before : Invariant installed pre e.before w) (src : SourceFacts pre e.before)
    (after : Invariant installed (pre ++ [e]) e.after v) (machine : MachineInv e.after)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    e.after.external.pipe? id = some {} := by
  obtain ⟨s,d,u,events⟩ := e
  obtain ⟨c,bytes,f,seen,who,nr,value,read,file,target⟩ := origin.descriptor
  cases d with
  | resume tid ans =>
    obtain ⟨actor,t,en,wait,found,phase,numb,_,_⟩ := Contracts.Attempt.call_resume rfl seen
    obtain rfl := actor.symm.trans who
    have waiting := KernelStop.pid1_blocked_number src.extra.stop found phase
    have number : Engine.syscallNumber en.context = 293 := BitVec.eq_of_toNat_eq (numb.symm.trans nr)
    rw [number] at waiting
    exact (by decide : (293 : BitVec 64) ∉ [0,1,20,34,42,61,230]) waiting |>.elim
  | reply ans =>
    obtain ⟨call,pending,numb,args,_⟩ := Contracts.Attempt.call_reply rfl seen
    rcases c with ⟨caller,cnum,raw,result⟩
    dsimp only at who nr value
    subst caller
    have number : Engine.syscallNumber call.entry.context = 293 := BitVec.eq_of_toNat_eq (numb.symm.trans nr)
    obtain ⟨_,which,_,pend,_⟩ := Sub.Pid1FdSources.PipeSlots.pending_allocation before src call number
    obtain ⟨other,otherAt,_,buffer,flag,_⟩ := pend.call
    cases Option.some.inj (otherAt.symm.trans pending)
    have placed := Launch.pipe2_reply_step before src.machine after machine which.fildes_cases pend step
    have val := NoChild.reply_result placed.1 call.selected seen
    rw [value] at val
    have zero : u.regValue .rax = 0 := BitVec.eq_of_toInt_eq (by simpa using (Option.some.inj val).symm)
    obtain ⟨rd,wr,pair⟩ := forkPair_at_reply before src.machine machine.fds.1 pending number
      (buffer ▸ which.fildes_cases) (by rw [flag]; rfl) step zero
    change memory u pid1 raw.arg1.toNat 4 = some bytes at read
    change raw = Engine.syscallArguments call.entry.context at args
    rw [args] at read
    have word := Marker.memory_of_taskBytes pair.words read
    obtain ⟨_,_,_,_,pairRows⟩ := pair.tables
    have order := pairRows.choice.ordered
    have small := pair.range.2
    rw [word,Marker.little_leBytes4 (by omega),pair.files rd,ite_eq_right (Nat.ne_of_lt order),ite_eq_left rfl] at file
    cases Option.some.inj file
    cases target
    exact pair.pipe
  | run _ | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => simp [Edge.call] at seen

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

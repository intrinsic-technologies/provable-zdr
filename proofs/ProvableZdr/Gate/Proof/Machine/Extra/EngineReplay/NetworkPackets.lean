import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage
import ProvableZdr.Gate.Proof.Sub.KfChild.SigQuiet

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

/-- A live task in the current projection is before its delivery cut. Its group
has no committed fatal status, so the signal queue cannot interrupt its syscall. -/
theorem currentEngineQuiet {h s w i q run joint t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (found : s.external.task? run.tid = some t) (live : t.exitWork = none)
    (engine : childExecutable s run.tid = some 4) : t.signalPending = false := by
  have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
  have other : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt lo) (congrArg Tid.val eq)
  obtain ⟨j,a,r,_,_,_,_,_,tid,atRow,active,_,uncut,_⟩ :=
    src.extra.replay.locate run.tid t other found live engine
  cases Option.some.inj (active.symm.trans cur.1)
  cases Option.some.inj (atRow.attempt.symm.trans rec.attempt)
  have alive : Unkilled s run.tid := uncut.mpr (tid ▸ cur.2.2)
  obtain ⟨_,facts⟩ := src.machine.procs
  cases atP : s.external.process? run.tid.toProcessId with
  | none => simp [Unkilled,atP] at alive
  | some p =>
    have clean : p.groupExit = none := by simp [Unkilled,atP] at alive; exact alive.1.1
    exact Sub.KfChild.source_engine_quiet src.machine other engine found
      ((facts.leaders _ _ found) ▸ atP) live clean

theorem maskedSyscallNumber (entry : SyscallEntry) :
    entry.context.get .rax &&& 0xffffffff = Engine.syscallNumber entry.context := by
  apply BitVec.eq_of_toNat_eq
  simp only [Engine.syscallNumber,BitVec.toNat_and,BitVec.toNat_setWidth]
  rw [show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The rules restrict arch_prctl to ARCH_SET_FS. Its success and refusal,
and the set_tid_address call, are exactly the startup cases already replayed. -/
private theorem outsideStartup {entry : SyscallEntry} (rule : ChildEngineEntry entry)
    (other : ¬ Nonempty (StartupCall entry)) :
    (Engine.syscallNumber entry.context).toNat ∈ [0,1,2,3,8,9,10,11,12,16,19,20,231] := by
  have mask := maskedSyscallNumber entry
  have excludeTid (nr : (Engine.syscallNumber entry.context).toNat = 218) : False :=
    other ⟨.setTid (mask.trans (BitVec.eq_of_toNat_eq nr))⟩
  have excludeFS (nr : (Engine.syscallNumber entry.context).toNat = 158) : False := by
    have option := rule.args
    rw [nr] at option
    have opt : (Engine.syscallArguments entry.context).arg1 = Llama2c.ARCH_SET_FS := beq_iff_eq.mp option
    have flag : (Engine.syscallArguments entry.context).arg1.setWidth 32 = Syscalls.ArchPrctl.ARCH_SET_FS := by
      rw [opt]; rfl
    by_cases small : (Engine.syscallArguments entry.context).arg2.toNat < Syscalls.Memory.Range.taskSize
    · exact other ⟨.setFS (mask.trans (BitVec.eq_of_toNat_eq nr)) flag small⟩
    · exact other ⟨.refusedFS (mask.trans (BitVec.eq_of_toNat_eq nr)) flag (Nat.le_of_not_gt small)⟩
  have allowed : (Engine.syscallNumber entry.context).toNat ∈ [0,1,2,3,8,9,10,11,12,16,19,20,158,218,231] :=
    rule.allowed
  change (Engine.syscallNumber entry.context).toNat ≠ 218 at excludeTid
  change (Engine.syscallNumber entry.context).toNat ≠ 158 at excludeFS
  simpa only [List.mem_cons,List.not_mem_nil,or_false,excludeTid,excludeFS,false_or] using allowed

/-- A reply packet accepted after the network edge is also enabled before it at
a quiet engine call satisfying the specified register condition. -/
def NetworkPacketsAt (calls : SyscallEntry → Prop) : Prop :=
  ∀ {h s w id event u log tid t entry}, Invariant installed h s w → SourceFacts h s →
    EngineAt s tid → s.external.current = some tid → s.external.task? tid = some t →
    t.phase = .syscall entry → t.signalPending = false → ChildEngineEntry entry →
    calls entry →
    Engine.step P s (.network id event) = .next u log →
    ∀ answers next events, Engine.step P u (.reply answers) = .next next events →
      ∃ old es, Engine.step P s (.reply answers) = .next old es

abbrev NetworkCallPackets := NetworkPacketsAt fun entry =>
  (Engine.syscallNumber entry.context).toNat ∈ [0,1,2,3,8,9,10,11,12,16,19,20,231]

theorem advanceNetworkOfPacketsFromSource (frame : SourceImageFrame) (packets : NetworkCallPackets) : AdvanceNetwork := by
  intro h s w id event u log tid t inv src child selected row pending step
  obtain ⟨entry,phase,other⟩ := pending
  apply networkStepOfSources src.machine src.extra.replay step (fun record => recordedChild inv record)
  · intro i q run joint past solo _ _ rec cur source _ _ _ answers next events reply
    have who := Option.some.inj (cur.2.1.symm.trans child)
    subst tid
    have live : t.exitWork = none := by simp [Task.exitWork,phase]
    have image := currentImageFromSource frame inv src rec cur row live
    have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
    have ne : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt lo) (congrArg Tid.val eq)
    have quiet := currentEngineQuiet inv src rec cur row live image
    obtain ⟨call,_,_,sameEntry⟩ := pendingSyscall?_of selected row phase
    have rule : ChildEngineEntry entry := sameEntry ▸ (src.machine.childCalls.engine.pending _ ne call image).1
    have nr := outsideStartup rule (fun startup => other ⟨quiet,startup⟩)
    obtain ⟨old,es,enabled⟩ := packets inv src ⟨ne,image⟩ selected row phase quiet rule nr step answers next events reply
    exact source.reply call answers old es enabled
  · intro i q run joint past solo t' work _ cur _ found ph
    rw [Option.some.inj (cur.2.1.symm.trans child),row] at found
    cases Option.some.inj found
    rw [phase] at ph
    contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay

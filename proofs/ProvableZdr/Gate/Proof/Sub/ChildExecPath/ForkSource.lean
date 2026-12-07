import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Source

/-! # The fork words in source form

`ForkWord` takes only the gate invariant, so its proofs (`Sub.Kept.configSpill_at_fork`,
`engineWord_at_fork`) run `Invariant.sourceFacts`, which is the history induction itself.
Consumers inside the induction take `ForkWordSrc` instead: the same row with the step's
own `SourceFacts`. This file repeats the birth-bytes chain of `Fork.lean` / `Bytes.lean` /
`Source.lean` for it. Each earlier state's source facts come from the archive. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.Prov Contracts.Reply
open Extra Extra.ChildTrack

/-- A row supplied at the measured PID-1 fork instruction, from the state's source facts. -/
abbrev ForkWordSrc (a v : Nat) : Prop := ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
  Control.selected s → s.RIP = 0x400214 → WordAt s a v

theorem ForkWordSrc.of_row {a v} (row : ForkWord a v) : ForkWordSrc a v := fun inv _ => row inv

/-- The source facts of the last edge's source, from those of its target. -/
theorem SourceFacts.last {hist : List Edge} {e : Edge} {s : KernelState} (src : SourceFacts (hist ++ [e]) s) :
    SourceFacts hist e.before := by
  have old := (src.past (pre := hist) (x := e) (tail := []) rfl).1
  refine ⟨old.1, old.2, ?_⟩
  intro early f middle split
  exact src.past (tail := middle ++ [e]) (by simp [split])

private theorem saved_word_src {a v h s w entry} (row : ForkWordSrc a v)
    (nr : Engine.syscallNumber entry.context = 57) (ret : entry.returnPoint.rip = 0x400216)
    (inv : Invariant installed h s w) (facts : SourceFacts h s)
    (saved : SavedEntry s entry) : WordAt s a v := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    obtain ⟨t,found,user⟩ := (boot_pid1_process loaded).2
    obtain ⟨u,hit,phase⟩ := saved
    cases Option.some.inj (hit.symm.trans found)
    rw [user] at phase
    rcases phase with eq | ⟨_,eq⟩ <;> contradiction
  | @snoc hist src d dst es _ step ih =>
    let e : Edge := ⟨src,d,dst,es⟩
    obtain ⟨v',archived⟩ := inv.prefix hist.length e (by simp [e])
    have before : Invariant installed hist src v' := by simpa using archived
    have srcBefore : SourceFacts hist src := SourceFacts.last (e := e) facts
    have gate : PriorTransfers hist := srcBefore.extra.transfers
    have localMachine : ∀ x ∈ hist, MachineInv x.before := srcBefore.prefixMachine
    by_cases prior : SavedEntry src entry
    · obtain ⟨cur,⟨t,found,phase⟩,zombies,_⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkPendingSpan
          ProvableZdr.Gate.Proof.Pid1Prov.savedForkSpan) nr ret before gate localMachine prior
      have passive (answers) : d ≠ .reply answers := by
        intro decision
        obtain ⟨call,pending,_,same⟩ := pendingSyscall?_of cur found phase
        obtain ⟨_,_,_,user,_⟩ := fork_reply_returns_user before pending (same ▸ nr) (decision ▸ step)
        obtain ⟨u,hit,tag⟩ := saved
        rw [hit, Option.map_some] at user
        rw [Option.some.inj user] at tag
        rcases tag with eq | ⟨_,eq⟩ <;> contradiction
      have view := ((privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
        ProvableZdr.Gate.Proof.Launch.pending_nonreply_silent) cur found phase zombies passive step).1
      obtain ⟨bound,small,data⟩ := ih before srcBefore prior
      refine ⟨bound,small,fun j hj => ?_⟩
      simpa only [Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing] using data j hj
    · have interval : EntryInterval (hist ++ [e]) entry hist e [] := ⟨rfl,step,prior,saved,by simp⟩
      obtain ⟨ip,record,back⟩ := interval.issuedSaved before (facts.prefixMachine e (by simp [e]))
      obtain ⟨i,decision,on,loc⟩ := parentInstruction_source record
      have pc : src.RIP = 0x400214 := by
        have h := congrArg (fun x : BitVec 64 => x-2) (back.symm.trans ret)
        rw [BitVec.add_sub_cancel] at h
        exact loc.trans h
      change d = .run i at decision
      subst d
      obtain ⟨t,found,actual⟩ := launch_syscall_entry before on (Or.inl pc) i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
      obtain ⟨bound,small,data⟩ := row before srcBefore on pc
      refine ⟨bound,small,fun j hj => ?_⟩
      let ent := Syscall.entryOf (attemptState src i.bits)
      have next : (Syscall.pending src pid1 t i.bits).external.task? pid1 = some {t with phase := .syscall ent} := by
        simp [Syscall.pending,ent,Syscall.entryOf,task?_setTask]
      have same : Control.gateByte (Syscall.pending src pid1 t i.bits) (a+j) = Control.gateByte src (a+j) := by
        simp only [Control.gateByte,next,found,Option.bind_eq_bind,Option.bind_some]
        rfl
      exact same.trans (data j hj)

theorem word_at_pending_fork_src {h s w a v} (row : ForkWordSrc a v) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 57) : WordAt s a v := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have ret := (src.extra.pendingFork _ _ found phase nr).2.1
  exact saved_word_src row nr (BitVec.toNat_inj.mp ret) inv src ⟨_,found,Or.inl phase⟩

/-- Both pointers follow the actual fork into its newly allocated address space. -/
theorem fork_pointers_src {h s w u es answers tid args} (spill : ForkWordSrc 0x447a98 0x44e008)
    (config : ForkWordSrc 0x44e018 pathAddress) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) :
    Extra.taskBytes u tid 0x447a98 (Extra.leBytes 8 0x44e008) ∧
      Extra.taskBytes u tid 0x44e018 (Extra.leBytes 8 pathAddress) :=
  ⟨(privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Fork ProvableZdr.Gate.Proof.Sub.ChildExecPath.copy_word)
      inv src step seen above (word_at_pending_fork_src spill inv src call nr) (by intro; intro; constructor <;> omega),
   (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Fork ProvableZdr.Gate.Proof.Sub.ChildExecPath.copy_word)
      inv src step seen above (word_at_pending_fork_src config inv src call nr) (by intro; intro; constructor <;> omega)⟩

theorem childBytes_at_fork_src {h s w u es answers tid args} (spill : ForkWordSrc 0x447a98 0x44e008)
    (config : ForkWordSrc 0x44e018 pathAddress) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) : ChildBytes u tid := by
  have pointers := fork_pointers_src spill config inv src call nr step seen above
  exact ⟨pointers.1,pointers.2,fork_literal inv src step seen above⟩

/-- `birth_bytes` from the source-form rows. -/
theorem birth_bytes_src {pre f tid p w} (spill : ForkWordSrc 0x447a98 0x44e008)
    (config : ForkWordSrc 0x44e018 pathAddress) (inv : Invariant installed pre f.before w)
    (src : SourceFacts pre f.before) (birth : Birth pre f tid p)
    (step : Engine.step P f.before f.decision = .next f.after f.events) : ChildBytes f.after tid := by
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,_,nr,_⟩ := birth.2.2.2.1
  have above := birth.2.1
  rcases fork_observation_origin seen rfl rfl with ⟨a,decision,_⟩ | ⟨_,t,en,wait,_,found,blocked,_⟩
  · rcases f with ⟨s,d,u,es⟩
    change d = .reply a at decision
    subst d
    exact childBytes_at_fork_src spill config inv src call nr step seen above
  · obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at blocked
    contradiction

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

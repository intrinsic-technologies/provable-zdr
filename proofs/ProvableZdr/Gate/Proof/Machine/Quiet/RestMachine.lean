import ProvableZdr.Gate.Proof.Machine.Quiet.RestKill
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistorySchedule
import ProvableZdr.Gate.Proof.Machine.KernelPc
import ProvableZdr.Gate.Proof.NetworkControl
import ProvableZdr.Gate.Proof.Successor

/-!
`Control.MachineControl` across a quiet edge that runs no instruction of PID 1.

Every part of `MachineControl` except the two clauses about a selected PID 1 (`syscall`, `control`)
reads PID 1's saved or live context (`Control.scrubContext`), the bytes PID 1 can read
(`Control.gateByte`, `memory _ pid1`), address space 0, the backing allocator, the file pages and
inode 7, and the history. `ParentMemory` names what an edge must keep of the kernel data;
`machine_kept` carries `MachineControl` across any edge that keeps it and PID 1's context.

A scheduling decision keeps all of it (`schedule_memory`, `schedule_scrub_kept`,
`schedule_pause_cut`). A schedule of another task leaves PID 1 deselected
(`KernelPc.schedule_other_current`), and a schedule of the selected PID 1 is the same state
(`schedule_current_same`). So after a schedule only the clauses of a PID 1 that the decision
switches back in remain (`SwitchIn`, `machine_schedule`).
-/

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- What an edge keeps of the kernel data that PID 1's machine control reads: address space 0 and
PID 1's selector of it, the bytes PID 1 reads, and the file pages and inode 7. A new file page backs
no mapping of space 0. -/
structure ParentMemory (s u : KernelState) : Prop where
  space : u.external.space? ⟨0⟩ = s.external.space? ⟨0⟩
  task : (u.external.task? pid1).map Task.space = (s.external.task? pid1).map Task.space
  alloc : s.external.backing.nextPage ≤ u.external.backing.nextPage
  read : ∀ space, s.external.space? ⟨0⟩ = some space → ∀ a,
    space.readByte? u.external.backing .read a = space.readByte? s.external.backing .read a
  byte : ∀ addr, Control.gateByte u addr = Control.gateByte s addr
  memory : ∀ addr n, memory u pid1 addr n = memory s pid1 addr n
  files : ∀ bp ∈ u.external.fileSystem.pages, bp ∈ s.external.fileSystem.pages ∨
    ∀ space a m, s.external.space? ⟨0⟩ = some space → space.mappingAt? a = some m →
      m.backing ≠ some bp
  inode : u.external.fileSystem.contents.get? 7 = s.external.fileSystem.contents.get? 7

namespace ParentMemory

theorem image {h : List Edge} {s u : KernelState} {d es} (frame : ParentMemory s u)
    (layout : Control.ImageLayout h s) : Control.ImageLayout (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨arg,cfg,choice,space,boot,vm,size,read⟩ := layout.source
  refine ⟨?_,arg,cfg,choice,space,?_,?_,?_,?_⟩
  · intro t found
    have same := frame.task
    rw [found] at same
    cases old : s.external.task? pid1 with
    | none => rw [old] at same; cases same
    | some prior =>
      rw [old] at same
      exact (Option.some.inj same).trans (layout.taskSpace prior old)
  · cases h <;> exact boot
  · exact frame.space.trans vm
  · exact Nat.le_trans size frame.alloc
  · intro segment mem offset short
    obtain ⟨map, bytes⟩ := read segment mem offset short
    exact ⟨map, fun ro inside => (frame.read space vm _).trans (bytes ro inside)⟩

theorem filled {s u : KernelState} {start stop byte} (frame : ParentMemory s u)
    (old : Control.filled s start stop byte) : Control.filled u start stop byte :=
  fun addr lo hi => (frame.byte addr).trans (old addr lo hi)

theorem word {s u : KernelState} {addr value} (frame : ParentMemory s u)
    (old : Control.frameWord s addr value) : Control.frameWord u addr value := by
  change Spec.Gate.memory u pid1 addr _ = some _
  have prior : Spec.Gate.memory s pid1 addr _ = some _ := old
  exact (frame.memory _ _).trans prior

theorem dispatcher {s u : KernelState} (frame : ParentMemory s u)
    (kept : Control.scrubContext u = Control.scrubContext s) (old : Control.DispatcherFrame s) :
    Control.DispatcherFrame u := by
  constructor
  · intro ctx shown range
    exact old.stack ctx (kept.symm.trans shown) range
  · intro ctx shown range
    exact old.clockSession ctx (kept.symm.trans shown) range
  · intro ctx shown target ret call addr lo hi
    rw [frame.byte]
    exact old.low ctx (kept.symm.trans shown) target ret call addr lo hi
  · intro ctx shown pc
    obtain ⟨a,b,c,d,e,f,g,pw,lw,sa,bs,size,scalar⟩ := old.secret ctx (kept.symm.trans shown) pc
    exact ⟨a,b,c,d,e,f,g,frame.word pw,frame.word lw,frame.word sa,bs,size,
      (frame.memory _ _).trans scalar⟩
  · intro ctx shown pc
    obtain ⟨w, reg⟩ := old.readySeal ctx (kept.symm.trans shown) pc
    exact ⟨frame.word w, reg⟩
  · intro ctx shown pc
    obtain ⟨w, reg⟩ := old.replyCall ctx (kept.symm.trans shown) pc
    exact ⟨frame.word w, reg⟩
  · intro ctx shown pc
    obtain ⟨sp, w, v, r9, rsi⟩ := old.replySeal ctx (kept.symm.trans shown) pc
    exact ⟨sp, frame.word w, frame.word v, r9, rsi⟩

theorem privateWrites {s u : KernelState} (frame : ParentMemory s u)
    (old : Control.PrivateWrites s.external) : Control.PrivateWrites u.external := by
  constructor
  · intro space vm a m lookup write
    exact old.anonymous space (frame.space.symm.trans vm) a m lookup write
  · intro space vm a m bp lookup write back mem
    have vm' : s.external.space? ⟨0⟩ = some space := frame.space.symm.trans vm
    rcases frame.files bp mem with was | fresh
    · exact old.disjoint space vm' a m bp lookup write back was
    · exact fresh space a m vm' lookup back

end ParentMemory

private theorem region_kept {h : List Edge} {e : Edge} {ctx : Machine.ThreadContext}
    {start count : Nat} {byte : UInt8}
    (peer : ∀ i, e.decision = .run i → e.before.external.current ≠ some pid1)
    (old : Control.StosRegion h ctx start count byte) :
    Control.StosRegion (h ++ [e]) ctx start count byte := by
  rcases old with direct | record |
    ⟨site,dst,pre,entry,tail,original,split,saved,pc,run,selected,base,len,value,live⟩
  · exact .inl direct
  · exact .inr (.inl record)
  · refine .inr (.inr ⟨site,dst,pre,entry,tail ++ [e],original,by simp [split],saved,pc,run,
      selected,base,len,value,?_⟩)
    intro x member i ran active
    rcases List.mem_append.mp member with earlier | last
    · exact live x earlier i ran active
    · obtain rfl := List.mem_singleton.mp last
      exact (peer i ran active).elim

/-- The pause guard across a quiet edge that keeps inode 7: the monitor moves only its position. -/
theorem pause_kept {h : List Edge} {s u : KernelState} {d es}
    (inode : u.external.fileSystem.contents.get? 7 = s.external.fileSystem.contents.get? 7)
    (quiet : NoEmission h s d u es)
    (cut : Control.PauseGuardCut u → Control.PauseGuardCut s)
    (old : Control.ScrubProgress h s) :
    Control.PauseGuardCut u → Control.PauseGuard (h ++ [⟨s,d,u,es⟩]) u := by
  intro now
  have mon := quiet.2.2.2.2
  refine (old.pauseGuard (cut now)).of_frame inode ?_ ?_
  · change (monAt installed (h ++ [⟨s,d,u,es⟩])).truncateAttempted =
      (monAt installed h).truncateAttempted
    rw [mon]
  · change (monAt installed (h ++ [⟨s,d,u,es⟩])).session.phase = (monAt installed h).session.phase
    rw [mon]

/-- The scrub progress across an edge of another task that keeps PID 1's context and bytes. -/
theorem scrub_kept {h : List Edge} {s u : KernelState} {d es}
    (frame : ParentMemory s u) (kept : Control.scrubContext u = Control.scrubContext s)
    (peer : ∀ i, d = .run i → s.external.current ≠ some pid1)
    (pause : Control.PauseGuardCut u → Control.PauseGuard (h ++ [⟨s,d,u,es⟩]) u)
    (old : Control.ScrubProgress h s) : Control.ScrubProgress (h ++ [⟨s,d,u,es⟩]) u := by
  constructor
  · intro ctx present pc
    rw [kept] at present
    obtain ⟨start,count,byte,p⟩ := old.stos ctx present pc
    refine ⟨start,count,byte,region_kept (e := ⟨s,d,u,es⟩) peer p.region,p.fixedPositive,p.forward,
      p.fillByte,p.lower,p.remaining,p.noWrap,frame.filled p.observed,?_,?_⟩
    · intro more i lt
      rw [frame.byte]
      exact p.nextReadable more i lt
    · intro addr lo hi
      rw [frame.byte]
      exact p.readableRest addr lo hi
  · intro pre z tail split peerZ ctx found pc start count byte progress
    rcases List.eq_nil_or_concat tail with rfl | ⟨prior,last,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
      exact frame.filled progress.observed
    · have eq : h ++ [Edge.mk s d u es] = (pre ++ z :: prior) ++ [last] := by
        simpa only [List.concat_eq_append,List.append_assoc,List.cons_append] using split
      exact old.peer pre z prior (List.append_singleton_inj.mp eq).1 peerZ ctx found pc start count
        byte progress
  · rintro (⟨ctx, shown, pc⟩ | ⟨z,member,paused⟩)
    · exact frame.filled (old.terminal (.inl ⟨ctx, kept.symm.trans shown, pc⟩))
    · rcases List.mem_append.mp member with earlier | last
      · exact frame.filled (old.terminal (.inr ⟨z,earlier,paused⟩))
      · obtain rfl := List.mem_singleton.mp last
        exact frame.filled (old.terminal (.inl paused))
  · exact pause

/-- `MachineControl` across an edge of another task that keeps PID 1's context and the kernel data
it reads. The clauses of a selected PID 1 after the edge are premises. -/
theorem machine_kept {h : List Edge} {s u : KernelState} {d es}
    (frame : ParentMemory s u) (kept : Control.scrubContext u = Control.scrubContext s)
    (peer : ∀ i, d = .run i → s.external.current ≠ some pid1)
    (pause : Control.PauseGuardCut u → Control.PauseGuard (h ++ [⟨s,d,u,es⟩]) u)
    (old : Control.MachineControl h s)
    (active : Control.selected u → VM.SyscallSetup u ∧
      (Control.GateInstruction u ∨ Control.LiveCrypto (h ++ [⟨s,d,u,es⟩]) u)) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u :=
  Successor.machine_of_layout (frame.image old.images) (scrub_kept frame kept peer pause old.scrub)
    (frame.dispatcher kept old.dispatcher) (frame.privateWrites old.privateWrites)
    (Control.PrivateBacking.of_frame old.backingPages frame.space frame.alloc)
    (fun sel => (active sel).1) (fun sel => (active sel).2)

/-! ### Scheduling decisions -/

/-- A scheduling decision keeps every address space, the backing store and the file system, and
PID 1's selector of its space. -/
theorem schedule_memory {s u : KernelState} {tid es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) : ParentMemory s u := by
  have frame := KernelFrame.schedule mi step
  have spaces := frame.stored.spaces
  have backing := frame.stored.backing
  have stored := congrArg KernelData.fileSystem frame.stored.fields
  have fs : u.external.fileSystem = s.external.fileSystem := stored
  have task : (u.external.task? pid1).map Task.space = (s.external.task? pid1).map Task.space := by
    cases now : u.external.task? pid1 with
    | none =>
      have absent := frame.rows.tasks pid1
      rw [now] at absent
      cases old : s.external.task? pid1 with
      | none => rfl
      | some t => rw [old] at absent; cases absent
    | some t =>
      obtain ⟨prior, was, fields⟩ := frame.tasks.tasks pid1 t now
      rw [was]
      exact congrArg some fields.1
  refine ⟨?_, task, by rw [backing]; exact Nat.le_refl _, ?_, frame.gateByte, ?_, ?_, by rw [fs]⟩
  · simp only [KernelData.space?, spaces]
  · intro space _ a
    rw [backing]
  · intro addr n
    cases now : u.external.task? pid1 with
    | none =>
      rw [now] at task
      cases old : s.external.task? pid1 with
      | none => simp only [memory, now, old, Option.bind_eq_bind, Option.bind_none]
      | some t => rw [old] at task; cases task
    | some t =>
      rw [now] at task
      cases old : s.external.task? pid1 with
      | none => rw [old] at task; cases task
      | some prior =>
        rw [old] at task
        have same : t.space = prior.space := Option.some.inj task
        simp only [memory, now, old, Option.bind_eq_bind, Option.bind_some, same, KernelData.space?,
          spaces, backing]
  · intro bp mem
    exact .inl (fs ▸ mem)

/-- A scheduling decision completes no call of PID 1: a saved entry of PID 1 keeps its phase. -/
theorem schedule_carried_phase {s u : KernelState} {tid es} {t new : Task} {entry : SyscallEntry}
    (mi : MachineInv s) (found : s.external.task? pid1 = some t)
    (carries : Coverage.Carries t.phase entry)
    (step : Engine.step P s (.schedule tid) = .next u es)
    (lookup : u.external.task? pid1 = some new) : new.phase = t.phase := by
  have saved : Extra.KernelStop.entryOf t.phase = some entry := by
    rcases carries with p | ⟨_, p⟩ | ⟨_, p⟩ <;> rw [p] <;> rfl
  have same := Extra.KernelStop.schedule_saved_phase mi found saved step
  rw [lookup, found] at same
  exact Option.some.inj same

/-- A scheduling decision keeps PID 1's context: a visible one is parked or installed unchanged
(`Census.idle_keeps_scrub`), and a hidden one stays hidden, since no call of PID 1 completes. -/
theorem schedule_scrub_kept {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Control.scrubContext u = Control.scrubContext s := by
  have idle : parentInstruction ⟨s,.schedule tid,u,es⟩ = none :=
    Coverage.parentInstruction_nonrun (e := ⟨s,.schedule tid,u,es⟩) (fun i eq => by cases eq)
  cases old : Control.scrubContext s with
  | some ctx => exact Census.idle_keeps_scrub Receive.pid1VisibleKept_closed inv mi step idle old
  | none =>
    cases now : Control.scrubContext u with
    | none => rfl
    | some ctx =>
      exfalso
      have frame := Pid1Phase.schedule inv mi step
      have unselected : ¬ Control.selected s := fun selected => by
        have live := Control.activeContext selected.1 selected.2
        rw [old] at live
        cases live
      have unparked : ∀ task saved, s.external.task? pid1 = some task →
          task.phase ≠ .parked saved := by
        intro task saved found phase
        simp [Control.scrubContext, found, phase, bind, Option.bind, pure] at old
      cases lookup : u.external.task? pid1 with
      | none => simp [Control.scrubContext, lookup] at now
      | some task =>
        cases phase : task.phase with
        | user =>
          by_cases current : u.external.current = some pid1
          · have user : (u.external.task? pid1).any (fun t => t.phase.isUser) = true := by
              simp [lookup, phase, Task.Phase.isUser]
            obtain ⟨held, source, _⟩ := frame.live ⟨current, user⟩
            rcases source with ⟨selected, _⟩ | ⟨t, found, parked⟩ | ⟨t, entry, v, found, carries, _⟩
            · exact unselected selected
            · exact unparked t held found parked
            · have same := schedule_carried_phase mi found carries step lookup
              rw [phase] at same
              rcases carries with p | ⟨_, p⟩ | ⟨_, p⟩ <;> rw [p] at same <;> cases same
          · simp [Control.scrubContext, lookup, phase, current, guard, bind, Option.bind] at now
        | parked saved =>
          obtain ⟨prev, was, keptPhase | ⟨selected, _⟩⟩ := frame.task task lookup
          · rw [phase] at keptPhase
            rcases keptPhase with same | ⟨entry, v, carries, _⟩
            · exact unparked prev saved was same
            · have same := schedule_carried_phase mi was carries step lookup
              rw [phase] at same
              rcases carries with p | ⟨_, p⟩ | ⟨_, p⟩ <;> rw [p] at same <;> cases same
          · exact unselected selected
        | _ => simp [Control.scrubContext, lookup, phase, bind, Option.bind] at now

/-- A pending or blocked `pause` of PID 1 after a scheduling decision was one before it. -/
theorem schedule_pause_cut {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Control.PauseGuardCut u → Control.PauseGuardCut s := by
  rintro (⟨ctx, shown, pc⟩ | ⟨task, entry, lookup, phase, nr⟩)
  · exact .inl ⟨ctx, (schedule_scrub_kept inv mi step).symm.trans shown, pc⟩
  · have frame := Pid1Phase.schedule inv mi step
    obtain ⟨prev, was, keptPhase | ⟨_, parked⟩⟩ := frame.task task lookup
    · have carries : Coverage.Carries prev.phase entry := by
        rcases phase with p | p
        · rw [p] at keptPhase
          rcases keptPhase with q | ⟨wait, q⟩
          · exact .inl q
          · exact .inr (.inl ⟨wait, q⟩)
        · rw [p] at keptPhase
          rcases keptPhase with ⟨wait, q⟩ | ⟨q, _⟩
          · exact .inr (.inl ⟨wait, q⟩)
          · exact .inl q
      have same := schedule_carried_phase mi was carries step lookup
      exact .inr ⟨prev, entry, was, same ▸ phase, nr⟩
    · rcases phase with p | p <;> rw [p] at parked <;> cases parked

/-- The decision switches a deselected PID 1 back in. -/
def SwitchIn (s : KernelState) (d : Decision) : Prop :=
  d = .schedule pid1 ∧ s.external.current ≠ some pid1

/-- A schedule of the selected task is accepted as the same state, with no event. -/
theorem schedule_current_same {s u : KernelState} {es tid} (mi : MachineInv s)
    (cur : s.external.current = some tid)
    (step : Engine.step P s (.schedule tid) = .next u es) : u = s ∧ es = [] := by
  obtain ⟨_, procs⟩ := mi.procs
  have step' := step
  simp only [Engine.step, procs.noNotification, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ite_false] at step'
  unfold Engine.schedule at step'
  simp only [Id.run] at step'
  cases ref : s.external.taskAt? tid with
  | none => simp [ref] at step'
  | some refTask =>
    simp only [ref] at step'
    have curTid : (s.external.current == some tid) = true := by simp [cur]
    rw [ite_eq_left curTid] at step'
    cases ph : refTask.task.phase <;> simp [ph] at step'
    all_goals
      obtain ⟨rfl, rfl⟩ := step'
      exact ⟨rfl, rfl⟩

/-- `MachineControl` after a quiet scheduling decision: everything except the clauses of a PID 1
that the decision switches back in. -/
theorem machine_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es)
    (quiet : NoEmission h s (.schedule tid) u es)
    (active : SwitchIn s (.schedule tid) → Control.selected u → VM.SyscallSetup u ∧
      (Control.GateInstruction u ∨ Control.LiveCrypto (h ++ [⟨s,.schedule tid,u,es⟩]) u)) :
    Control.MachineControl (h ++ [⟨s,.schedule tid,u,es⟩]) u := by
  have frame := schedule_memory mi step
  have old := inv.endpoint.refined.machine
  refine machine_kept frame (schedule_scrub_kept inv mi step) (fun i eq => by cases eq)
    (pause_kept frame.inode quiet (schedule_pause_cut inv mi step) old.scrub) old ?_
  intro sel
  by_cases toPid1 : tid = pid1
  · subst toPid1
    by_cases cur : s.external.current = some pid1
    · obtain ⟨rfl, rfl⟩ := schedule_current_same mi cur step
      refine ⟨old.syscall sel, ?_⟩
      rcases old.control sel with gate | live
      · exact .inl gate
      · exact .inr (live.peer (fun i eq => by cases eq) step)
    · exact active ⟨rfl, cur⟩ sel
  · exact (KernelPc.schedule_other_current mi toPid1 step sel.1).elim

end ProvableZdr.Gate.Proof.QuietRest

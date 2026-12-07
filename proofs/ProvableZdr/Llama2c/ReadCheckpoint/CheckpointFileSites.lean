import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointUnpaid

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Musl.Stdio Mallocng ScratchDepth ScratchDepth.Interior Img

private theorem entry_le_now {l entry start stack now x}
    (inside : AllocatorInterior l instrs entry start stack now x) : entry.length ≤ now.length := by
  induction inside with
  | entryState _ _ => exact Nat.le_refl _
  | step _ _ _ ih => simp only [List.length_append,List.length_singleton]; omega

theorem checkpointWrapperArgument {l entry start stack now x t}
    (inside : AllocatorInterior l instrs entry start stack now x) (ag : Agrees instrs.lifting start)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (idle : ∀ d ∈ now.drop entry.length, ScheduleOrExpiry d) :
    reg x.machine .rdi = reg start.machine .rdi := by
  suffices ∀ {p z}, (path : AllocatorInterior l instrs entry start stack p z) →
      (∀ d ∈ p.drop entry.length, ScheduleOrExpiry d) →
      reg z.machine .rdi = reg start.machine .rdi ∧ Running z l.tid (t.withStore z.machine.external) ∧
      Agrees instrs.lifting z ∧ OnlyTask z.machine l.tid by
    obtain ⟨pc,r,_,_⟩ := this inside idle
    exact pc
  intro p z path
  induction path with
  | entryState _ _ =>
    intro _
    exact ⟨rfl,by simpa only [Thread.withStore_eq_self (running_relation ag run).store] using run,ag,only⟩
  | @step p x y d prior _ go ih =>
    intro all_
    rw [List.drop_append_of_le_length (entry_le_now prior)] at all_
    obtain ⟨pc,r,a,one⟩ := ih (fun u mem => all_ u (List.mem_append_left _ mem))
    have latest := all_ d (List.mem_append_right _ (List.mem_cons_self ..))
    cases d with
    | schedule chosen =>
      obtain ⟨task,found,user⟩ := r.user
      by_cases chosenTid : chosen = l.tid
      · subst chosen
        rw [a.schedule_current r.current found (.inl user)] at go; cases go
        exact ⟨pc,r,a,one⟩
      · have absent : x.machine.external.task? chosen = none := by
          cases lookup : x.machine.external.task? chosen with
          | none => rfl
          | some t => exact (chosenTid (one _ _ lookup)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | trigger f inputs =>
      rcases a.trigger_every f inputs with reject | ⟨_,st,dl,tm,_,_,_,fired,_⟩
      · rw [reject] at go; contradiction
      rw [fired] at go; cases go
      exact ⟨pc,r.expired f st dl tm,a.expired f st dl tm,onlyTask_expiredKernel one f st dl tm⟩
    | run _ | reply _ | resume _ _ | reapExternal _ | network _ _ | externalPipeEnd _ => exact False.elim latest


private theorem limitAfterTimers {k k'} (times : TimersExpired k k') (limit : CurrentDataLimit k) :
    CurrentDataLimit k' := by
  induction times with
  | refl => exact limit
  | expire _ _ _ _ _ ih => exact ih limit

/-- Every reached pre-RET prefix of the FILE malloc supplies its own site
    facts, including repeated public entries separated by accepted expiries. -/
theorem checkpointMallocInteriorSites {l : Launch} {entry start outer} {a : Fdopen.Context} {v t}
    (pre : (firstFileSpec (FileHeap.rule l.tid)).pre (a.heap v) v start.machine.external)
    (enter : Thread.enterFn image "malloc" v start.machine.external (OpenEntry.calledFrame true :: outer) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (heap : HeapAt l entry a.H)
    (before : OrdinaryTravel.NoEntry l [] entry) (bound : AllocatorStackBound l instrs entry start (OpenEntry.calledFrame true :: outer))
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64) (size : (reg start.machine .rdi).toNat = 1264)
    (imageBound : (firstHeap l).dataBase ≤ 3) (limit : CurrentDataLimit (atPrefix l entry).external)
    {now x} (inside : AllocatorInterior l instrs entry start (OpenEntry.calledFrame true :: outer) now x) :
    SiteFacts l now := by
  have info := checkpointFileInterior (entry := entry) pre enter ag run only floor sockets zombies
  have span : entry <+: now := by
    induction inside with
    | entryState => exact List.prefix_refl _
    | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)
  rcases info.2 inside with ordinary | ⟨pc,wrapper,_⟩
  · exact ordinary.1
  have arg := checkpointWrapperArgument inside ag run only wrapper.history
  rw [←inside.physical.2] at arg
  apply checkpointWrapperSite heap span wrapper _ pc (arg ▸ size) imageBound (limitAfterTimers wrapper.timers limit)
  apply checkpointUnpaid inside before bound room
  intro p z path public_
  rcases info.2 path with ordinary | repeated
  · exact (ordinary.2 public_).elim
  · exact repeated.2.1.rsp

end ProvableZdr.Llama2c.ReadCheckpoint

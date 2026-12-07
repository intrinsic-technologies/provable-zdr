import ProvableZdr.Gate.Proof.Machine.Extra.ChildPathProgress

/-! # Run operands of a running setup child

`setup_run_facts` builds `PreExecRunFacts` for a selected child whose walk is in a setup
phase. Its path state supplies the stack slot, the copied BSS and the syscall setup. The
setup frame (RBX = `0x44e040`, the status-fd word at `0x451094`) and the wrapper numbers
come as inputs, from the walk induction over the setup rows. The reporter operands are
vacuous here: a running setup child is at an arm row, in the post body or in a post
wrapper, none of which is a reporter row. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census
open Extra Extra.ChildTrack CallSetup

/-- The PCs of a running setup child: the arm rows, the post body and the post wrappers. -/
def setupLivePcs : List Nat := armRows.map (·.1) ++ postPcs ++ postWrappers.flatMap (·.pcs)

theorem live_setup_pc {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) : s.RIP.toNat ∈ setupLivePcs := by
  simp only [setupLivePcs, List.mem_append, List.mem_map, List.mem_flatMap]
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,member,atRow,_⟩ | ⟨bad,_⟩ | ⟨_,region⟩
  · exact .inl (.inl ⟨row, member, atRow⟩)
  · cases bad
  · rcases region with ⟨_,atBody⟩ | ⟨w,wm,_,_,_,⟨_,pos⟩ | ⟨bad,_⟩⟩
    · exact .inl (.inr atBody)
    · exact .inr ⟨w, wm, pos⟩
    · cases bad

private theorem push_slot {s : KernelState} {tid} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (outer : 0x401000 ≤ s.RIP.toNat) :
    (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit ∧
      Accessible .Memory_Write s.external (pushAddr s) 8 := by
  have sp := old.stack_at ref
  rw [setupSp, ite_eq_right (Nat.not_lt.mpr outer)] at sp
  have push : pushAddr s = 0x4479c8 := by rw [pushAddr, sp]; decide
  refine ⟨by rw [push]; decide, ?_⟩
  apply old.storage.memory.access ref _ (.inr rfl)
  rw [push]
  exact fun j hj => (by decide +kernel : ∀ k : Fin 8, Pid1BssAddress (0x4479c8 + k.val)) ⟨j, hj⟩

private theorem body_valid {s : KernelState} {tid addr site} (found : postBody? addr = some site)
    (old : PathState s tid) (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = addr) :
    site.access.valid s := by
  have base : 0x401000 ≤ addr := by
    unfold postBody? at found
    split at found <;> cases found <;> decide
  have sp : s.regValue .rsp = 0x4479d0 := by
    have start := old.stack_at ref
    rw [pc, setupSp, ite_eq_right (Nat.not_lt.mpr base)] at start
    exact start
  exact body_access found sp (fun use => (old.regs.live ref).1 (pc ▸ use))
    ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkBody ProvableZdr.Gate.Proof.Sub.ChildExecPath.inside_read)
      old.storage.memory ref)

private theorem live_tables : ∀ n ∈ setupLivePcs,
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildRun ProvableZdr.Gate.Proof.Extra.ChildTrack.BeforeReporter) n ∧
      ((postCall? (BitVec.ofNat 64 n)).isSome = true → 0x401000 ≤ n) ∧
      n ≠ 0x405db8 ∧ (reporterCall? (BitVec.ofNat 64 n)).isSome = false := by
  decide +kernel

private theorem dup_pc_outer (k : DupCall) : 0x401000 ≤ k.pc.toNat := by cases k <;> decide

/-- The operands of a running setup child, from its path state, the setup frame and the
wrapper numbers. -/
theorem setup_run_facts {s : KernelState} {tid p j} (old : PathState s tid)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (base : (s.regValue .rbx).toNat = 0x44e040) (word : taskBytes s tid 0x451094 (leBytes 4 p.statusFd))
    (dup : DupNumber s tid) (numbers : ServiceNumbers s tid) : PreExecRunFacts s tid p := by
  have hit := TaskAt.lookup ref.toTaskAt
  have pos := live_setup_pc held ref
  obtain ⟨early, callOuter, notStore, noReporterCall⟩ := live_tables _ pos
  have ip : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (by simp)
  rw [ip] at callOuter noReporterCall
  have saved : SavedOperands s tid p :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildRun ProvableZdr.Gate.Proof.Extra.ChildTrack.before_reporter)
      dup numbers (fun r hr => by cases Option.some.inj ((resume_live ref).symm.trans hr); exact early)
  refine ⟨fun _ _ _ => (old.cpu.cpu _ hit).2, fun _ => saved.dupNumber, saved.serviceNumbers, saved.reporterFd,
    saved.reporterReturn, saved.markerArgs, saved.markerByte, ?_, ?_, fun _ _ _ => ⟨base, word⟩,
    ⟨fun site found => body_valid found old ref rfl, fun call => push_slot old ref (callOuter call),
      fun _ => ⟨base, word⟩⟩,
    ⟨fun _ => ⟨base, word⟩, fun eq => (notStore eq).elim,
      fun call => by rw [noReporterCall] at call; contradiction⟩⟩
  · intro _
    exact old.storage.memory.access ref _ (.inr rfl)
      (fun j hj => (by decide +kernel : ∀ k : Fin 1, Pid1BssAddress (0x44e000 + k.val)) ⟨j, hj⟩)
  · intro k pc
    exact push_slot old ref (by rw [pc]; exact dup_pc_outer k)

/-- The setup half of `Extra.ChildTrack.preExecRunOperands`: a selected child whose walk is in
setup has its image, a ready CPU and its run operands. `frame` is the walk induction over the
setup rows (`PathState.live_setup_base`). -/
theorem setup_run_operands {h s tid} (owner : KernelData.UserExecution s.external tid)
    (gate : childExecutable s tid ≠ some 4)
    {pre f tail p j} (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s)
    (frame : Outside s tid ∨ (PathState s tid ∧ (s.regValue .rbx).toNat = 0x44e040 ∧
      taskBytes s tid 0x451094 (leBytes 4 p.statusFd) ∧ DupNumber s tid ∧ ServiceNumbers s tid)) :
    VM.CodeInSpace Img.image s.external owner.task.space ∧
      (∀ i : StepInputs, ReadyToStepAt i.tsc i.pageFaultPresent s) ∧ RunOperandsAt h s tid := by
  rcases frame with outside | ⟨old, base, word, dup, numbers⟩
  · rcases outside owner.task (TaskAt.lookup owner.toTaskAt) with engine | ⟨work, exiting⟩
    · exact (gate engine).elim
    · cases (Procs.user_of_isUser owner.user).symm.trans exiting
  exact ⟨(old.storage.memory _ (TaskAt.lookup owner.toTaskAt)).1, fun i => old.cpu.ready owner i,
    pre, f, tail, p, .setup j, cut, birth, live, walk, setup_run_facts old walk.last owner base word dup numbers⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState

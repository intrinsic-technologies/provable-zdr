import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.RunStore

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem backed_prefix {k : KernelData} (pk : PrefixData k) (b : BackingStore)
    (cursor : k.backing.nextPage ≤ b.nextPage) : PrefixData {k with backing := b} :=
  ⟨peerPages_of_tables pk.peerPages rfl rfl rfl cursor, pk.defaultActions, pk.seccomp, pk.rseq,
    pk.noNotify,pk.noPendingExecs,pk.noExecPhase,pk.noStarting,pk.waits,pk.pid1Settled,pk.sockets,
    ⟨pk.noKvm.files,pk.noKvm.vms⟩,pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space cursor⟩

private theorem generated_prefix {k u : KernelData} (pk : PrefixData k)
    (frame : Files.GeneratedExternal k u) : PrefixData u := by
  obtain ⟨⟨b,rfl | ⟨tid,t,fault,_,row,_,rfl⟩⟩,cursor⟩ := frame
  · exact backed_prefix pk b cursor
  · apply (AvoidRel.setTask (fun _ => True) _ tid {t with phase := .trapped fault} row rfl
      id id (fun _ => id) (fun _ => by nofun) (fun _ _ _ => by nofun)
      (fun _ _ _ h => by cases h) (fun _ old => old.move _ trivial)).prefixData
    exact backed_prefix pk b cursor

private theorem parent_attempt_image {s u : KernelState} {i : StepInputs}
    (ref : KernelData.UserExecution s.external pid1) (pk : PrefixData s.external)
    (ran : Attempt.run P s ref i = .completed u ∨ Attempt.run P s ref i = .syscall u ∨
      ∃ trap, Attempt.run P s ref i = .trap trap u) : ImageStorage s.external u.external := by
  let Q (k : KernelData) := k.current = some pid1 ∧ PrefixData k ∧ ImageStorage s.external k
  suffices Q u.external from this.2.2
  apply Procs.attempt_invariant Q pid1 _ _ _ i ref ran ⟨ref.selected,pk,.same rfl rfl⟩
  · rintro a v stamp fault step ⟨on,pre,image⟩
    obtain ⟨next,_,stores⟩ := generated_parent_image step on pre.bssValid
    exact ⟨next,generated_prefix pre (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame a v stamp fault step),
      image.trans stores⟩
  · rintro k v trap t ⟨_,pre,_⟩ row _ repair
    unfold Attempt.repairWrite? at repair
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repair
    obtain ⟨_,_,task,found,_,_,_,_,mid,copy,_⟩ := repair
    obtain ⟨sp,_,_,space,_⟩ := pre.bssValid.bssMapping 0x408000 (by decide)
    rw [pre.bssValid.pid1Space _ found,private_page pre.bssValid space] at copy
    contradiction
  · rintro k v trap fails t ⟨on,pre,image⟩ row _ growth
    obtain ⟨_,_,task,start,count,perm,kind,_,actual,rfl⟩ := growStack?_eq_some growth
    obtain ⟨m,upper,rfl,rfl⟩ := KernelFrame.growth_source actual
    have valid := ValidGrowthTarget.of_outcome pre actual
    have post := KernelFrame.prefix_at_growth pre valid upper
    have reset := AvoidRel.modifyTask (fun _ => True) (StackGrowth.grow k task.space start count m.permissions m.kind) pid1 (fun a => {a with phase := .user})
      (fun _ => rfl) (fun _ => id) (fun _ => id) (fun _ _ => id) (fun _ _ => by nofun)
      (fun _ _ _ _ => by nofun) (fun _ _ _ _ h => by cases h) (fun _ _ old => old.move _ trivial)
    refine ⟨?_,reset.prefixData post,(image.trans (.grow valid upper)).trans (.same rfl rfl)⟩
    unfold KernelData.modifyTask StackGrowth.grow
    split <;> exact on

/-- Every accepted parent instruction preserves the loaded ELF mappings and their
read-only bytes, including instructions that retry after stack growth. -/
theorem parent_run_layout {h s w u i es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (on : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) : ReturnLayout h ⟨s,.run i,u,es⟩ := by
  let R (k v : KernelData) := k.current = some pid1 → PrefixData k → ImageStorage k v
  have result := Files.run_relation_or_trapped R (fun i caller ran current pre => by
    cases Option.some.inj (caller.selected.symm.trans current)
    exact parent_attempt_image caller pre ran)
    (fun _ _ kept current pre => (kept current pre).trans (.same rfl rfl)) step
  suffices ImageStorage s.external u.external from
    this.layout inv (InvariantExtra.prefixRest_step inv src target step).1.bssValid
  have pre := src.extra.prefixData src.machine
  rcases result with done_ | ⟨_,task,mid,trap,ref,_,_,ran,_,kept,fatal⟩
  · exact done_ on pre
  · obtain ⟨proc,sig,_,_,rfl⟩ := accepted_trap_groupExit src.machine task ran ref fatal
    have tables := KernelFrame.Stored.groupExit mid.external ref.task.process proc (.killed sig true)
      (mid.external.threadsInOrder ref.task.process)
    exact (kept on pre).trans (.same tables.spaces tables.backing)

end ProvableZdr.Gate.Proof.QuietRest.Uncovered

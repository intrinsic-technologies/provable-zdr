import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkArmLinear
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census Extra Extra.ChildTrack

/-- The two session descriptor loads keep the protected pathname and caller stack. -/
theorem arm_load {s u : KernelState} {tid p j i es} (old : PathState s tid)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (site : s.RIP = 0x40444b ∨ s.RIP = 0x40445e) (step : Engine.step P s (.run i) = .next u es) :
    PathState u tid := by
  have hit := TaskAt.lookup ref.toTaskAt
  have image := (old.storage.memory _ hit).1
  have code := VM.codeIn_of_space ref.selected hit rfl image
  have ready := old.cpu.ready ref i
  have load (kind : DescriptorLoad) (pc : s.RIP = kind.row.pc) (base : s.regValue .rbx = 0x44e040)
      (w : BitVec 32) (bytes : taskBytes s tid kind.addr.toNat (leBytes 4 w.toNat)) :
      PathState u tid := by
    obtain ⟨v,run,ip,same,next,_,keep⟩ := descriptor_load_step kind ref (user_execution_lookup ref)
      image i ready pc base w bytes
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have setup := setup_descriptor ref code ready (old.cpu.cpu _ hit).2 step kind pc base w bytes
    apply ordinary old ref same (i := i) next setup.1 (keep 4 (by cases kind <;> decide))
    · rw [pc,ip]; cases kind <;> rfl
    · rw [pc,ip]; cases kind <;> decide +kernel
    · rw [ip]; cases kind <;> decide +kernel
  rcases site with pc | pc
  · have row := arm_source (k := 0) (regs := {base := true}) held ref (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide +kernel)
    obtain ⟨bx,bytes,_⟩ := row.2.2.2.2.1 rfl
    exact load .input pc (BitVec.toNat_inj.mp bx) 2 bytes
  · have row := arm_source (k := 0) (regs := {base := true,rdi := some 2}) held ref (congrArg BitVec.toNat pc)
      (by decide +kernel) (by decide +kernel)
    obtain ⟨bx,_,bytes⟩ := row.2.2.2.2.1 rfl
    exact load .output pc (BitVec.toNat_inj.mp bx) 5 bytes

/-- The fork flag occupies a different offset from the CONFIG words and ELF literal. -/
theorem arm_flag {s u : KernelState} {tid i es} (old : PathState s tid) (mi : MachineInv s)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = 0x404444)
    (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  have hit := TaskAt.lookup ref.toTaskAt
  have image := (old.storage.memory _ hit).1
  have code := VM.codeIn_of_space ref.selected hit rfl image
  have ready := old.cpu.ready ref i
  have access : Accessible .Memory_Write s.external 0x44e000 1 :=
    old.storage.memory.access ref _ (.inr rfl)
      (fun j hj => (by decide +kernel : ∀ k : Fin 1, Pid1BssAddress (0x44e000+k.val)) ⟨j,hj⟩)
  obtain ⟨v,run,ip,store,next,keep⟩ := fork_flag_store ref (user_execution_lookup ref) image i ready pc access
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have setup := setup_flag ref code ready (old.cpu.cpu _ hit).2 step pc access
  have frame := store.trans (LinuxUserProofs.Memory.writeByte_eq _ _ _)
  have nextRef : KernelData.UserExecution u.external tid := by
    rw [frame]; exact ⟨⟨ref.present⟩,ref.selected,ref.user,ref.spacePresent⟩
  refine ⟨old.storage.word mi ref step (addr := 0x44e000) (1 : BitVec 8) store ?_ ?_ ?_,
    ChildProcessor.ordinary ref frame (i := i) next setup.1,?_,ResumeRegs.of_live ?_ nextRef,
    LimitRegs.of_live (.inactive rfl (by change limitInactive u.RIP.toNat; rw [ip]; decide +kernel)) nextRef,
    ArgRows.of_live (.inactive (by change argsInactive u.RIP.toNat; rw [ip]; decide +kernel)) nextRef⟩
  · exact fun j hj => (by decide +kernel : ∀ k : Fin 1, Pid1BssAddress (((0x44e000 : BitVec 64)+BitVec.ofNat 64 k.val).toNat)) ⟨j,hj⟩
  · unfold StoreApart; decide +kernel
  · unfold literalStoreApart; decide +kernel
  · intro r shown
    cases Option.some.inj ((resume_live nextRef).symm.trans shown)
    refine ⟨(keep 4).trans ((old.stack_at ref).trans ?_),?_⟩
    · change setupSp s.RIP.toNat = setupSp u.RIP.toNat
      rw [pc,ip]; rfl
    · change u.RIP.toNat < 0x401000 → _
      rw [ip]; intro bad; contradiction
  · constructor <;> intro use <;> rw [ip] at use <;> exact (absurd use (by decide +kernel))

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState

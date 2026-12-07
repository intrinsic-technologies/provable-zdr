import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census Extra Extra.ChildTrack

theorem call_rel32 {s u : KernelState} {tid i es addr dest disp} (old : PathState s tid) (mi : MachineInv s)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr)
    (step : Engine.step P s (.run i) = .next u es)
    (outer : 0x401000 ≤ addr.toNat) (wrapper : dest.toNat < 0x401000)
    (atDest : branchTarget addr 5 (disp.signExtend 64) = dest)
    (text : ∀ x ∈ codeRange addr (encodeCallRel32 disp), x ∈ Img.code)
    (free : refusalFree (encodeCallRel32 disp) = true) (ret : (addr+5).toNat ∈ setupReturns)
    (noConfig : dest.toNat ∉ configUses) (path : dest.toNat ∈ pathUses → addr.toNat ∈ pathUses)
    (limits : (dest.toNat ∈ limitSourcePcs → addr.toNat ∈ limitSourcePcs) ∧
      dest.toNat ∉ limitPairPcs ∧ dest.toNat ∉ limitOutputPcs)
    (args : argvDepth dest.toNat ≤ argvDepth addr.toNat ∧ (dest.toNat ∈ argvUses → addr.toNat ∈ argvUses) ∧ dest.toNat ∉ envUses) :
    PathState u tid := by
  have sp := old.stack_at ref
  rw [pc,setupSp,ite_eq_right (Nat.not_lt.mpr outer)] at sp
  have push : pushAddr s = 0x4479c8 := by rw [pushAddr,sp]; decide
  have room : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit := by rw [push]; decide
  have writable : Accessible .Memory_Write s.external (pushAddr s) 8 := by
    apply old.storage.memory.access ref _ (.inr rfl)
    rw [push]
    exact fun j hj => (by decide +kernel : ∀ k : Fin 8, Pid1BssAddress (0x4479c8+k.val)) ⟨j,hj⟩
  have low : (branchTarget addr 5 (disp.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit := by
    rw [atDest]; unfold LinuxUserProofs.Memory.userLimit; omega
  have ready := old.cpu.ready ref i
  have hit := TaskAt.lookup ref.toTaskAt
  have image := (old.storage.memory _ hit).1
  obtain ⟨v,ran,rip,pushed,write,next,bytes,keep⟩ := child_call_rel32 ref (user_execution_lookup ref)
    image i ready pc text free low room writable
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have ip := rip.trans atDest
  have stack := pushed.trans push
  have control := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildForkControl ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_effect)
    ref (VM.codeIn_of_space ref.selected hit rfl image) ready (old.cpu.cpu _ hit).2 step pc text free
    (by simp [encodeCallRel32,immBytes]) (StepEffectAt.of_models (fun eq => call_rel32_effect_step_data addr disp (eq ▸ low)) _ _)
    ((forAllInputs_dataStorePre (addr := pushAddr) (len := 8) (s := attemptState s i.bits) pc).mpr
      ⟨by change (pushAddr s).toNat + 8 ≤ _; rw [push]; decide,writable⟩)
  obtain ⟨back,table⟩ := memStore_kernel_eq s.external (pushAddr s) (addr+5)
  have frame := write.trans table
  have nextRef : KernelData.UserExecution u.external tid := by
    rw [frame]; exact ⟨⟨ref.present⟩,ref.selected,ref.user,ref.spacePresent⟩
  refine ⟨old.storage.word mi ref step _ write ?_ ?_ ?_,ChildProcessor.ordinary ref frame (i := i) next control.1,?_,
    ResumeRegs.of_live ?_ nextRef,LimitRegs.of_live ?_ nextRef,ArgRows.of_live ?_ nextRef⟩
  · rw [push]
    exact fun j hj => (by decide +kernel : ∀ k : Fin 8, Pid1BssAddress (((0x4479c8 : BitVec 64)+BitVec.ofNat 64 k.val).toNat)) ⟨j,hj⟩
  · rw [push]; unfold StoreApart; decide +kernel
  · rw [push]; unfold literalStoreApart; decide +kernel
  · intro r shown
    cases Option.some.inj ((resume_live nextRef).symm.trans shown)
    rw [stack] at bytes
    exact ⟨by change stackPtr u = setupSp u.RIP.toNat; rw [stack,ip,setupSp,ite_eq_left wrapper],
      fun _ => ⟨_,ret,bytes⟩⟩
  · constructor <;> intro use <;> rw [ip] at use
    · exact (noConfig use).elim
    · exact (show u.regValue .rdi = s.regValue .rdi from keep 7 (by decide)).trans
        ((old.regs.live ref).2 (pc ▸ path use))

  · refine ⟨?_,fun h => h.elim (fun hit => (limits.2.1 (congrArg BitVec.toNat ip ▸ hit)).elim)
        (fun bad => nomatch bad.1),fun h => h.elim (fun hit => (limits.2.2 (congrArg BitVec.toNat ip ▸ hit)).elim)
        (fun bad => nomatch bad.1)⟩
    intro h
    have was := limits.1 (congrArg BitVec.toNat ip ▸ h)
    exact (show u.regValue .rsi = s.regValue .rsi from keep 6 (by decide)).trans
      ((old.limits _ (resume_live ref)).source (by change s.RIP.toNat ∈ _; rw [pc]; exact was))

  · apply (old.args _ (resume_live ref)).frame
    · change argvDepth u.RIP.toNat ≤ argvDepth s.RIP.toNat; rw [pc,ip]; exact args.1
    · intro j k
      apply taskByte_word_apart _ write
      rw [push]
      exact (by decide +kernel : ∀ j : Fin 13, ∀ k b : Fin 8,
        ((0x4479c8 : BitVec 64) + BitVec.ofNat 64 b.val).toNat % BackingStore.pageSize ≠
        (slotAddress j + k.val) % BackingStore.pageSize) j k
    · change u.RIP.toNat ∈ argvUses → s.RIP.toNat ∈ argvUses ∧ _
      rw [ip,pc]; exact fun h => ⟨args.2.1 h,keep 6 (by decide)⟩
    · change u.RIP.toNat ∈ envUses → _
      rw [ip]; exact fun h => (args.2.2 h).elim

/-- Each of the eight measured CALL sites in the post-dup body pushes its
own continuation. Only the exec CALL enters a live pathname register row. -/
theorem post_call {s u : KernelState} {tid i es addr site} (found : postCall? addr = some site)
    (old : PathState s tid) (mi : MachineInv s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP = addr) (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  apply call_rel32 old mi ref pc step (dest := site.entry) _ _ site.target site.text site.allowed
  all_goals unfold postCall? at found; split at found <;> cases found <;> decide +kernel

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState

import ProvableZdr.Mallocng.ScratchDepth.Interior.RawFrame

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c

theorem protectFrame {k task sp raw answers cpu value dest} (ht : k.currentTask? = some task)
    (hs : k.currentSpace? = some sp) (hk : NoKvm k) (rwProt : raw.arg3 = 3)
    (ran : Syscalls.execute k Mprotect.number raw answers cpu = .ok ⟨.returns value,dest,[]⟩) : MemoryOnly k dest := by
  let a := Mprotect.Arguments.decode raw
  have noExec : a.permissions.execute = false := by
    change (raw.arg3 &&& PROT_EXEC != 0) = false
    rw [rwProt]; decide
  by_cases supported : Mprotect.supported sp a = true
  · rcases Basic.Space.mprotect_every k task sp raw answers cpu ht hs hk noExec supported with ⟨_,bad⟩ | ⟨ch,ef,eqn,ok⟩
    · rw [ran] at bad; contradiction
    rw [ran] at ok
    subst ef
    cases ok
    unfold Mprotect.effect
    split
    · rfl
    split
    · rfl
    cases ch <;> dsimp only <;> first | rfl | (split <;> rfl)
  · have apic := Basic.Space.apicOverlaps_noKvm hk task.space a.address.toNat (Range.byteLength a.length)
    have handler : (Outcome.returns <$> Mprotect.execute a).run ⟨k,answers,[],none,cpu⟩ = .error .unsupported := by
      simp [Mprotect.execute,KernelData.driverProtects,apic,noExec,supported,getCurrentTask,getAddressSpace,
        ht,hs,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,
        Except.bind,Except.pure,Functor.map,StateT.map]
      rfl
    change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Mprotect.execute a)) cpu = _ at ran
    rw [runOutcome_release_error _ _ _ _ handler] at ran; contradiction

end ProvableZdr.Mallocng.ScratchDepth.Interior

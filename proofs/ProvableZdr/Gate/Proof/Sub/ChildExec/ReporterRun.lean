import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterWrapper

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack X86 X86Proofs Census CallSetup Sub.ChildExecPath

private theorem call_table {addr op} (found : reporterCall? addr = some op) :
    setupSp addr.toNat = 0x4479d0 ∧ Plain addr.toNat op.entry.toNat := by
  unfold reporterCall? at found
  split at found <;> cases found <;> decide +kernel

private theorem call_rows {s u : KernelState} {tid p status xs i es site}
    (found : reporterCall? s.RIP = some site) (frame : ReporterStep.Frame s tid p)
    (ref : KernelData.UserExecution s.external tid) (old : Positions s tid status xs)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid status xs := by
  obtain ⟨stack,edge⟩ := call_table found
  have sp : stackPtr s = 0x4479d0 := (frame.stack _ (resume_live ref)).trans stack
  have slot : pushAddr s = 0x4479c8 := by rw [pushAddr,sp]; decide
  have low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit := by rw [slot]; decide
  have write : Accessible .Memory_Write s.external (pushAddr s) 8 := by
    rw [slot]
    exact frame.memory.access ref _ (.inr rfl)
      (fun j hj => (by decide +kernel : ∀ n : Fin 8, Pid1BssAddress (0x4479c8 + n.val)) ⟨j,hj⟩)
  obtain ⟨_,ran,ip,_,mem,_⟩ := region_call_step site.toRegionCall ref (user_execution_lookup ref)
    (frame.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (frame.cpu.ready ref i) rfl low write
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (s.RIP + 5)
  exact plain_rows ref old (live_frame ref (mem.trans back))
    rfl (congrArg BitVec.toNat ip) edge

private theorem store_rows {s u : KernelState} {tid p status xs i es}
    (frame : ReporterStep.Frame s tid p) (ref : KernelData.UserExecution s.external tid)
    (old : Positions s tid status xs) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = 0x405db8) : Positions u tid status xs := by
  have sp : s.regValue .rsp = 0x4479d0 := (frame.stack _ (resume_live ref)).trans
    (by change setupSp s.RIP.toNat = _; rw [pc]; rfl)
  have low : (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat + 1 ≤ LinuxUserProofs.Memory.userLimit := by
    rw [sp]; decide
  have write : Accessible .Memory_Write s.external (s.regValue .rsp + 0x1e0) 1 := by
    rw [sp]
    exact frame.memory.access ref _ (.inr rfl)
      (fun j hj => (by decide +kernel : ∀ n : Fin 1, Pid1BssAddress (0x447bb0 + n.val)) ⟨j,hj⟩)
  have guard := (forAllInputs_dataStorePre (addr := fun s => s.regValue .rsp + (0x1e0 : BitVec 64))
    (len := 1) (s := attemptState s i.bits) pc).mpr ⟨low,write⟩
  obtain ⟨_,ran,_,eff,ext⟩ := census_run F4011a0P19.row405db8 ref (user_execution_lookup ref)
    (frame.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (frame.cpu.ready ref i) pc guard
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have ip : u.RIP = 0x405dc0 := eff.rip
  exact plain_rows ref old (live_frame ref (ext.trans (CallSetup.applyWrites_byteStores _ _)))
    (congrArg BitVec.toNat pc) (congrArg BitVec.toNat ip) (by decide +kernel)

/-- Every selected reporter instruction respects the write-result test and
the exit and pause loops, including all three syscall wrappers. -/
theorem self_run {s u : KernelState} {tid p j status xs i es} (held : Holds rules tid p (.reporter j) s)
    (frame : ReporterStep.Frame s tid p) (args : SavedOperands s tid p)
    (ref : KernelData.UserExecution s.external tid) (old : Positions s tid status xs)
    (step : Engine.step P s (.run i) = .next u es) (small : p.statusFd < 8) : Positions u tid status xs := by
  rcases held.1.1.1 _ (resume_live ref) with ⟨_,body⟩ | ⟨w,mem,_,_,_,⟨_,pos⟩ | ⟨bad,_⟩⟩
  · change s.RIP.toNat ∈ failPcs at body
    have cover := reporter_body_coverage _ body
    rw [show BitVec.ofNat 64 s.RIP.toNat = s.RIP by simp] at cover
    rcases cover with reg | load | store | call | jump
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp reg
      exact register_rows frame ref old body found step
    · obtain ⟨_,ran,ip,same,_⟩ := reporter_load_step held small ref (user_execution_lookup ref)
        (frame.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (frame.cpu.ready ref i) (BitVec.toNat_inj.mp load)
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
      exact plain_rows ref old (live_frame ref same) load (congrArg BitVec.toNat ip) (by decide +kernel)
    · exact store_rows frame ref old step (BitVec.toNat_inj.mp store)
    · obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp call
      exact call_rows found frame ref old step
    · obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp jump
      exact jump_rows frame ref old found step
  · obtain ⟨svc,side,rfl⟩ := wrapper_service .reporter mem
    change s.RIP.toNat ∈ svc.wrapper.pcs at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with sys | ret | reg
    · exact issue_rows svc side held frame args ref old sys step
    · exact ret_rows svc side mem frame args.reporterReturn ref old ret pos step
    · obtain ⟨op,found,rfl⟩ := Option.map_eq_some_iff.mp reg
      exact wrapper_rows frame ref old found side step
  · cases bad

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit

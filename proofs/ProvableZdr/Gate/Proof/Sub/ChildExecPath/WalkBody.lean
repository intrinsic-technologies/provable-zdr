import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ChildProcessor
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkStores
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkControl
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census Extra Extra.ChildTrack

theorem ChildProcessor.ready {s tid} (cpu : ChildProcessor s tid) (owner : KernelData.UserExecution s.external tid)
    (i : StepInputs) : ReadyToStepAt i.tsc i.pageFaultPresent s := by
  have th := cpu.thread owner.task (TaskAt.lookup owner.toTaskAt)
  have user : owner.task.phase = .user := Procs.user_of_isUser owner.user
  rw [user] at th
  exact ReadyToStepAt.of_inputs (th owner.selected)

theorem ChildProcessor.ordinary {s u : KernelState} {tid back} (owner : KernelData.UserExecution s.external tid)
    (tables : u.external = {s.external with backing := back}) {i : StepInputs}
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent u) (setup : VM.SyscallSetup u) : ChildProcessor u tid := by
  refine ⟨fun _ _ => ⟨VM.ReadyToStepAt.processor ready,setup⟩,?_⟩
  intro t hit
  rw [tables] at hit
  cases Option.some.inj ((TaskAt.lookup owner.toTaskAt).symm.trans hit)
  rw [Procs.user_of_isUser owner.user]
  exact fun _ => ReadyToStepAt.of_inputs ready

private theorem inside_read {s tid} (mem : ForkMemory s tid) (owner : KernelData.UserExecution s.external tid)
    (a : BitVec 64) (inside : ∀ j < 8, Pid1BssAddress (a.toNat + j)) :
    Readable s.external a 8 ∧ Accessible .Memory_Write s.external a 8 := by
  refine ⟨⟨?_,mem.access owner _ (.inl rfl) inside⟩,mem.access owner _ (.inr rfl) inside⟩
  obtain ⟨low,high⟩ := inside 7 (by decide)
  change a.toNat + 8 ≤ 140737488355328
  omega

set_option maxRecDepth 4096 in
private theorem body_storage {s u : KernelState} {tid i es addr site} (found : postBody? addr = some site)
    (old : WalkStorage s tid) (mi : MachineInv s) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) (rsp : s.regValue .rsp = 0x4479d0)
    (written : u.external = (applyWrites s (site.row.effect (attemptState s i.bits)).writes).external) :
    WalkStorage u tid := by
  have mode := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Body
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.body_write_class) found written
  cases ac : site.access with
  | reg | load =>
    rw [ac] at mode
    exact old.same mode
  | store off =>
    rw [ac] at mode
    obtain ⟨member,value,store⟩ := mode
    apply old.word mi owner step value store
    · rw [rsp]
      have all : ∀ o ∈ (List.range 13).map (fun j => 0x1e0 + 8*j), ∀ j : Fin 8,
          Pid1BssAddress (((0x4479d0 : BitVec 64) + BitVec.ofNat 64 o + BitVec.ofNat 64 j.val).toNat) := by decide +kernel
      intro j hj
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using all off.toNat member ⟨j,hj⟩
    · rw [rsp]
      have all : ∀ o ∈ (List.range 13).map (fun j => 0x1e0 + 8*j),
          StoreApart ((0x4479d0 : BitVec 64) + BitVec.ofNat 64 o) 8 := by unfold StoreApart; decide +kernel
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using all off.toNat member
    · rw [rsp]
      have all : ∀ o ∈ (List.range 13).map (fun j => 0x1e0 + 8*j),
          literalStoreApart ((0x4479d0 : BitVec 64) + BitVec.ofNat 64 o) 8 := by unfold literalStoreApart; decide +kernel
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using all off.toNat member

/-- Every non-branching instruction in the post-dup body, including both
pointer loads and the argv/rlimit stack stores, preserves the induction
hypotheses used by the next machine edge. -/
theorem walk_body {s u : KernelState} {tid p addr site i es} (found : postBody? addr = some site)
    (old : WalkStorage s tid) (cpu : ChildProcessor s tid) (regs : ResumeRegs s tid)
    (mi : MachineInv s) (row : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = addr) (rsp : s.regValue .rsp = 0x4479d0) (step : Engine.step P s (.run i) = .next u es) :
    WalkStorage u tid ∧ ChildProcessor u tid ∧ ResumeRegs u tid ∧ u.regValue .rsp = 0x4479d0 := by
  have hit := TaskAt.lookup ref.toTaskAt
  have image := (old.memory ref.task hit).1
  have bytes := old.bytes ref.task hit
  have ready := cpu.ready ref i
  have live := regs.live ref
  have acc := body_access found rsp (fun h => live.1 (pc ▸ h)) (inside_read old.memory ref)
  obtain ⟨v,run,after_,ip,fx,write,_⟩ := post_body_step site row ref (user_execution_lookup ref) image i ready pc acc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have loc := BitVec.toNat_inj.mp (pc.trans site.pc.symm)
  have op : site.access.valid (attemptState s i.bits) := by cases a : site.access <;> rw [a] at acc <;> exact acc
  have control := setup_census ref (VM.codeIn_of_space ref.selected hit rfl image) ready (cpu.cpu _ hit).2
    step site.row loc (site.guard _ loc op)
  have frame := write.trans (CallSetup.applyWrites_byteStores _ _)
  have nextRef : KernelData.UserExecution u.external tid := by
    rw [frame]
    exact ⟨⟨ref.present⟩,ref.selected,ref.user,ref.spacePresent⟩
  have stack : Component.reg 4 ∉ (site.row.effect (attemptState s i.bits)).components := by
    unfold postBody? at found
    split at found <;> cases found <;> exact of_decide_eq_true rfl
  have keepRsp : u.regValue .rsp = s.regValue .rsp := fx.agrees.agree (.reg 4) stack rfl
  exact ⟨body_storage found old mi ref step rsp write,ChildProcessor.ordinary ref frame (i := i) after_ control.1,
    ResumeRegs.of_live (liveRegs_body found row ref (user_execution_lookup ref) image i ready pc rsp acc bytes live step) nextRef,
    keepRsp.trans rsp⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

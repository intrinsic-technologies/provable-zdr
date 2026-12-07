import ProvableZdr.Gate.Proof.Machine.Extra.ChildResult
import ProvableZdr.Gate.Proof.Machine.Extra.ChildStore
import ProvableZdr.Gate.Proof.Machine.Extra.ChildWrapper

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs

private inductive Instruction
  | forkRet | forkBranch (b : ForkBranch) | flag | input | output
  | mark (k : DupCall) | compare (k : DupCall) | jump (k : DupCall)
  | target (k : DupCall) | stdoutSource | stderrSource | call (k : DupCall)
  | wrapper (d : DupInstruction) | issue | ret | testResult (k : DupCall) | sign (k : DupCall)

private noncomputable def Instruction.pc : Instruction → BitVec 64
  | .forkRet => 0x400216 | .forkBranch b => BitVec.ofNat 64 b.source.1 | .flag => 0x404444
  | .input => 0x40444b | .output => 0x40445e
  | .mark k => k.mark.pc | .compare k => k.compare.pc | .jump k => k.jump
  | .target k => k.setTarget.pc | .stdoutSource => 0x404487 | .stderrSource => 0x4044aa | .call k => k.pc
  | .wrapper d => d.row.pc | .issue => 0x400190 | .ret => 0x400192
  | .testResult k => k.testResult.pc | .sign k => k.signPc

private def instructions : List Instruction :=
  [.forkRet,.forkBranch .test,.forkBranch .sign,.forkBranch .zero,.flag,.input,.output,
    .stdoutSource,.stderrSource,.wrapper .clearRdx,.wrapper .clearR10,.wrapper .clearR8,.wrapper .clearR9,
    .wrapper .number,.issue,.ret] ++
    [DupCall.input,.stdout,.stderr].flatMap fun k => [.mark k,.compare k,.jump k,.target k,.call k,.testResult k,.sign k]

/-- The checked partition includes every fork/dup row, including each of the
three continuations represented by a shared wrapper PC. -/
private theorem classified {row} (member : row ∈ armRows) : ∃ op : Instruction, op.pc.toNat = row.1 := by
  have exhaustive : ∀ r ∈ armRows, ∃ i : Fin instructions.length, instructions[i].pc.toNat = r.1 := by decide +kernel
  obtain ⟨i,eq⟩ := exhaustive row member
  exact ⟨_,eq⟩

private theorem number_away {s u : KernelState} {tid backing}
    (ref : KernelData.UserExecution s.external tid) (same : u.external = {s.external with backing := backing})
    (apart : u.RIP.toNat ≠ 0x400190) : DupNumber u tid := by
  intro r hr loc
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  rcases loc with ⟨_,atPc⟩ | ⟨bad,_⟩
  · exact (apart atPc).elim
  · cases bad

/-- The three dup stages can only return to their own rows, enter the
post-dup body, or branch to the reporter's descriptor load. -/
def forkDestinations : List Nat := 0x4044bb :: 0x405db1 :: armRows.map Prod.fst

def ResumesIn (s : KernelState) (tid : Tid) (pcs : List Nat) : Prop :=
  ∀ r, taskResume? s tid = some r → r.pc ∈ pcs

theorem resumesIn_live {s u : KernelState} {tid backing pcs}
    (ref : KernelData.UserExecution s.external tid) (frame : u.external = {s.external with backing := backing})
    (hit : u.RIP.toNat ∈ pcs) : ResumesIn u tid pcs := by
  intro r hr
  cases Option.some.inj ((live_frame ref frame).symm.trans hr)
  exact hit

/-- All 37 fork/dup PCs on a selected child's real run. The access
premises are specific to the flag store and CALL slots. The failure premise
supplies the fork's session record at the taken sign branch. -/
theorem fork_dup_run_position_live {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (setup : s.RIP = 0x400190 → VM.SyscallSetup s ∧ DupNumber s tid)
    (flagAccess : s.RIP = 0x404444 → Accessible .Memory_Write s.external 0x44e000 1)
    (stackAccess : ∀ k : DupCall, s.RIP = k.pc →
      (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit ∧ Accessible .Memory_Write s.external (pushAddr s) 8)
    (status : ∀ k : DupCall, s.RIP = k.signPc → (s.regValue .rax).msb = true →
      (s.regValue .rbx).toNat = 0x44e040 ∧ taskBytes s tid 0x451094 (leBytes 4 p.statusFd))
    (atPc : ∃ row ∈ armRows, row.1 = s.RIP.toNat) :
    ∃ u ph, Engine.step P s (.run i) = .next u [] ∧ Changes tid (.setup j) ⟨s,.run i,u,[]⟩ ph ∧
      Holds rules tid p ph u ∧ DupNumber u tid ∧ ResumesIn u tid forkDestinations ∧
      (s.RIP ≠ 0x400190 → taskResume? u tid = some (live u)) := by
  obtain ⟨row,mem,ip⟩ := atPc
  obtain ⟨op,site⟩ := classified mem
  have pc : s.RIP = op.pc := BitVec.toNat_inj.mp (site.trans ip).symm
  have atLive {u : KernelState} {backing} (frame : u.external = {s.external with backing := backing})
      (hit : u.RIP.toNat ∈ forkDestinations) : ResumesIn u tid forkDestinations ∧
        (s.RIP ≠ 0x400190 → taskResume? u tid = some (live u)) :=
    ⟨resumesIn_live ref frame hit, fun _ => live_frame ref frame⟩
  have stay {u} (ran : Engine.step P s (.run i) = .next u []) (g : Holds rules tid p (.setup j) u) (number : DupNumber u tid) (dest : ResumesIn u tid forkDestinations ∧ (s.RIP ≠ 0x400190 → taskResume? u tid = some (live u))) :
      ∃ u ph, Engine.step P s (.run i) = .next u [] ∧ Changes tid (.setup j) ⟨s,.run i,u,[]⟩ ph ∧ Holds rules tid p ph u ∧ DupNumber u tid ∧ ResumesIn u tid forkDestinations ∧ (s.RIP ≠ 0x400190 → taskResume? u tid = some (live u)) :=
    ⟨u,.setup j,ran,.inl rfl,g,number,dest⟩
  cases op with
  | forkRet =>
    obtain ⟨u,ran,ip,same,_,g⟩ := fork_ret_step held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; decide))
      (atLive same (by rw [ip]; decide +kernel))
  | forkBranch b =>
    have bounded : (BitVec.ofNat 64 b.source.1).toNat = b.source.1 := by cases b <;> decide +kernel
    obtain ⟨u,ran,ip,same,_,g⟩ := fork_branch_step b held ref user image i ready ((congrArg BitVec.toNat pc).trans bounded)
    exact stay ran g (number_away ref same (by rw [ip]; cases b <;> decide))
      (atLive same (by rw [ip]; cases b <;> decide +kernel))
  | flag =>
    obtain ⟨u,ran,ip,store,_,g⟩ := fork_flag_step held ref user image i ready pc (flagAccess pc)
    exact stay ran g (number_away ref (store.trans (LinuxUserProofs.Memory.writeByte_eq _ _ _)) (by rw [ip]; decide))
      (atLive (store.trans (LinuxUserProofs.Memory.writeByte_eq _ _ _)) (by rw [ip]; decide +kernel))
  | input =>
    obtain ⟨u,ran,ip,same,_,g⟩ := input_load_step held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; decide))
      (atLive same (by rw [ip]; decide +kernel))
  | output =>
    obtain ⟨u,ran,ip,same,_,g⟩ := output_load_step held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; decide))
      (atLive same (by rw [ip]; decide +kernel))
  | mark k =>
    obtain ⟨u,ran,ip,same,_,g⟩ := dup_mark_step k held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; cases k <;> decide +kernel))
      (atLive same (by rw [ip]; cases k <;> decide +kernel))
  | compare k =>
    obtain ⟨u,ran,ip,same,_,g⟩ := dup_compare_step k held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; cases k <;> decide))
      (atLive same (by rw [ip]; cases k <;> decide +kernel))
  | jump k =>
    obtain ⟨u,ran,ip,same,_,g⟩ := dup_jump_step k held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; cases k <;> decide))
      (atLive same (by rw [ip]; cases k <;> decide +kernel))
  | target k =>
    obtain ⟨u,ran,ip,same,_,g⟩ := dup_target_step k held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; cases k <;> decide))
      (atLive same (by rw [ip]; cases k <;> decide +kernel))
  | stdoutSource =>
    obtain ⟨u,ran,ip,same,_,g⟩ := dup_source_step .stdout (by decide) held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; decide))
      (atLive same (by rw [ip]; decide +kernel))
  | stderrSource =>
    obtain ⟨u,ran,ip,same,_,g⟩ := dup_source_step .stderr (by decide) held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; decide))
      (atLive same (by rw [ip]; decide +kernel))
  | call k =>
    obtain ⟨low,access⟩ := stackAccess k pc
    obtain ⟨u,ran,ip,_,written,_,g⟩ := dup_call_step k held ref user image i ready pc low access
    obtain ⟨b,backing⟩ := memStore_kernel_eq s.external (pushAddr s) (k.pc + (5 : BitVec 64))
    exact stay ran g (number_away ref (written.trans backing) (by rw [ip]; decide))
      (atLive (written.trans backing) (by rw [ip]; decide +kernel))
  | wrapper d =>
    obtain ⟨u,ran,ip,same,_,g,number⟩ := dup_wrapper_step d held ref user image i ready pc
    exact stay ran g number (atLive same (by rw [ip]; cases d <;> decide +kernel))
  | issue =>
    obtain ⟨env,nr⟩ := setup pc
    obtain ⟨ran,g,number⟩ := dup_wrapper_issue held nr ref image i ready env pc
    apply stay ran g number
    refine ⟨?_, fun ne => (ne pc).elim⟩
    intro r hr
    have stored : (Syscall.pending s tid ref.task i.bits).external.task? tid =
        some {ref.task with phase := .syscall (Syscall.entryOf (attemptState s i.bits))} := by
      simp [Syscall.pending,Syscall.entryOf,task?_setTask]
    simp only [taskResume?,stored] at hr
    cases Option.some.inj hr
    change (Syscall.entryOf (attemptState s i.bits)).returnPoint.rip.toNat ∈ forkDestinations
    rw [Syscall.entryOf_returnPoint]
    change ((s.RIP : BitVec 64) + 2).toNat ∈ forkDestinations
    rw [pc]
    decide +kernel
  | ret =>
    obtain ⟨k,_,u,ran,ip,same,_,g⟩ := dup_wrapper_ret held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; unfold dup2Ret; split <;> first | decide | (split <;> decide)))
      (atLive same (by rw [ip]; unfold dup2Ret; split <;> first | decide +kernel | (split <;> decide +kernel)))
  | testResult k =>
    obtain ⟨u,ran,ip,same,_,g⟩ := dup_result_test k held ref user image i ready pc
    exact stay ran g (number_away ref same (by rw [ip]; cases k <;> decide))
      (atLive same (by rw [ip]; cases k <;> decide +kernel))
  | sign k =>
    obtain ⟨u,ran,same,_,ip,g⟩ := dup_result_jump k held ref user image i ready pc (status k pc)
    have number := number_away ref same (by rw [ip]; split <;> cases k <;> decide)
    have dest := atLive same (by rw [ip]; split <;> cases k <;> decide +kernel)
    cases sign : (s.regValue .rax).msb with
    | false => exact stay ran (by simpa only [sign,Bool.false_eq_true,ite_false] using g) number dest
    | true => exact ⟨u,.reporter j,ran,rfl,by simpa only [sign,ite_true] using g,number,dest⟩

theorem fork_dup_run_position {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (setup : s.RIP = 0x400190 → VM.SyscallSetup s ∧ DupNumber s tid)
    (flagAccess : s.RIP = 0x404444 → Accessible .Memory_Write s.external 0x44e000 1)
    (stackAccess : ∀ k : DupCall, s.RIP = k.pc →
      (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit ∧ Accessible .Memory_Write s.external (pushAddr s) 8)
    (status : ∀ k : DupCall, s.RIP = k.signPc → (s.regValue .rax).msb = true →
      (s.regValue .rbx).toNat = 0x44e040 ∧ taskBytes s tid 0x451094 (leBytes 4 p.statusFd))
    (atPc : ∃ row ∈ armRows, row.1 = s.RIP.toNat) :
    ∃ u ph, Engine.step P s (.run i) = .next u [] ∧ Changes tid (.setup j) ⟨s,.run i,u,[]⟩ ph ∧
      Holds rules tid p ph u ∧ DupNumber u tid ∧ ResumesIn u tid forkDestinations := by
  obtain ⟨u,ph,ran,change,row,number,dest,_⟩ := fork_dup_run_position_live held ref user image i ready
    setup flagAccess stackAccess status atPc
  exact ⟨u,ph,ran,change,row,number,dest⟩

theorem fork_dup_run {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (setup : s.RIP = 0x400190 → VM.SyscallSetup s ∧ DupNumber s tid)
    (flagAccess : s.RIP = 0x404444 → Accessible .Memory_Write s.external 0x44e000 1)
    (stackAccess : ∀ k : DupCall, s.RIP = k.pc →
      (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit ∧ Accessible .Memory_Write s.external (pushAddr s) 8)
    (status : ∀ k : DupCall, s.RIP = k.signPc → (s.regValue .rax).msb = true →
      (s.regValue .rbx).toNat = 0x44e040 ∧ taskBytes s tid 0x451094 (leBytes 4 p.statusFd))
    (atPc : ∃ row ∈ armRows, row.1 = s.RIP.toNat) :
    ∃ u ph, Engine.step P s (.run i) = .next u [] ∧ Changes tid (.setup j) ⟨s,.run i,u,[]⟩ ph ∧
      Holds rules tid p ph u ∧ DupNumber u tid := by
  obtain ⟨u,ph,ran,change,h,number,_⟩ := fork_dup_run_position held ref user image i ready setup flagAccess stackAccess status atPc
  exact ⟨u,ph,ran,change,h,number⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack

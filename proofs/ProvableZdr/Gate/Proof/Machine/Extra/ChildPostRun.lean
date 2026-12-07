import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionCall
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionJump

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

theorem post_body_coverage : ∀ addr ∈ postPcs,
    (postBody? addr).isSome = true ∨ (postCall? (BitVec.ofNat 64 addr)).isSome = true ∨
      (postJump? (BitVec.ofNat 64 addr)).isSome = true := by decide +kernel

/-- Dynamic operands required at the seventy main-body PCs. Only a CALL
writes the return slot; only the direct jump after a returning execve reaches
the status-fd load without an intervening failure stub. -/
structure PostBodyGuards (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop where
  operand : ∀ site, postBody? s.RIP.toNat = some site → site.access.valid s
  push : (postCall? s.RIP).isSome = true → (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit ∧
    Accessible .Memory_Write s.external (pushAddr s) 8
  status : s.RIP = 0x4046b6 → (s.regValue .rbx).toNat = 0x44e040 ∧ taskBytes s tid 0x451094 (leBytes 4 p.statusFd)

/-- A post-dup body instruction falls through, enters a wrapper at its
first instruction, or enters the reporter at a stage stub or descriptor load. -/
def postDestinations : List Nat := postPcs ++
  [0x4002c0,0x4002a0,0x400120,0x400240,0x405d3e,0x405d43,0x405d8b,0x405d90,0x405d95,0x405da9,0x405dae,0x405db1]

private theorem post_call_destination {addr site} (found : postCall? addr = some site) :
    site.entry.toNat ∈ postDestinations := by
  unfold postCall? at found
  split at found <;> cases found <;> decide +kernel

private theorem post_taken_destination {addr site} (found : postJump? addr = some site) :
    (site.form.target addr).toNat ∈ postDestinations := by
  unfold postJump? at found
  split at found <;> cases found <;> decide +kernel

set_option maxHeartbeats 800000 in
/-- Advance the tracked child at every post-dup body PC. The failed syscall
branches select the reporter; the calls enter the corresponding wrapper with
the return word on the actual child stack. -/
theorem post_body_run_position {s : KernelState} {tid p} (held : Holds rules tid p (.setup 3) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (body : s.RIP.toNat ∈ postPcs)
    (guards : PostBodyGuards s tid p) :
    ∃ u phase, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      Changes tid (.setup 3) ⟨s,.run i,u,[]⟩ phase ∧ Holds rules tid p phase u ∧
      (∀ j, phase = .reporter j → ReporterFd u tid p) ∧
      (∀ r, taskResume? u tid = some r → r.pc ∈ postDestinations) := by
  have location {u : KernelState} {backing} (frame : u.external = {s.external with backing := backing})
      (hit : u.RIP.toNat ∈ postDestinations) : ∀ r, taskResume? u tid = some r → r.pc ∈ postDestinations := by
    intro r hr
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    exact hit
  have cover := post_body_coverage _ body
  have repr : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (Nat.mod_eq_of_lt s.RIP.isLt)
  rw [repr] at cover
  rcases cover with ordinary | call | jump
  · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp ordinary
    obtain ⟨u,run,next,rip,_,written,target⟩ := post_body_step site held ref user image i ready rfl (guards.operand site found)
    exact ⟨u,.setup 3,run,next,Or.inl rfl,target,fun _ => nofun,location (written.trans (CallSetup.applyWrites_byteStores _ _))
      (by rw [rip]; exact List.mem_append_left _ site.member)⟩
  · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp call
    obtain ⟨low,write⟩ := guards.push call
    obtain ⟨u,run,_,next,target⟩ := post_call_step site held ref user image i ready rfl low write
    obtain ⟨v,ran,rip,_,written,_⟩ := region_call_step site ref user image i ready rfl low write
    cases (Step.Result.next.inj (run.symm.trans ran)).1
    obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) ((s.RIP : BitVec 64) + 5)
    exact ⟨u,.setup 3,run,next,Or.inl rfl,target,fun _ => nofun,
      location (written.trans back) (by rw [rip]; exact post_call_destination found)⟩
  · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp jump
    obtain ⟨u,run,next,frame,rip,target⟩ := post_jump_step site held ref user image i ready rfl
      (fun _ load => guards.status (site.loadSource load))
    cases take : jumpTaken s site.form with
    | false =>
      refine ⟨u,.setup 3,run,next,Or.inl rfl,by simpa only [take,Bool.false_eq_true,ite_false] using target,fun _ => nofun,?_⟩
      apply location frame
      rw [rip,ite_eq_right (by simp [take])]
      have cond : site.form.conditional = true := by cases f : site.form <;> simp_all [jumpTaken,CallSetup.JumpForm.conditional]
      exact List.mem_append_left _ (site.fall cond)
    | true =>
      have hit : u.RIP = site.form.target s.RIP := by simpa only [take,ite_true] using rip
      refine ⟨u,.reporter 3,run,next,rfl,by simpa only [take,ite_true] using target,?_,location frame (by rw [hit]; exact post_taken_destination found)⟩
      intro _ _ r hr mem
      cases Option.some.inj ((live_frame ref frame).symm.trans hr)
      change u.RIP.toNat ∈ reporterFdPcs at mem
      exact (site.fdBefore (hit ▸ mem)).elim

theorem post_body_run {s : KernelState} {tid p} (held : Holds rules tid p (.setup 3) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (body : s.RIP.toNat ∈ postPcs)
    (guards : PostBodyGuards s tid p) :
    ∃ u phase, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      Changes tid (.setup 3) ⟨s,.run i,u,[]⟩ phase ∧ Holds rules tid p phase u ∧
      (∀ j, phase = .reporter j → ReporterFd u tid p) := by
  obtain ⟨u,ph,run,next,change,h,fd,_⟩ := post_body_run_position held ref user image i ready body guards
  exact ⟨u,ph,run,next,change,h,fd⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack

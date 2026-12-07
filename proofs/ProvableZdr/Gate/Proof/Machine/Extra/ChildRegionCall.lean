import ProvableZdr.Gate.Proof.Machine.Extra.ChildCall
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPostBody

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

private theorem placed_five {pc : BitVec 64} {bs : List UInt8}
    (bytes : chunkedRead Img.textSection.bytes (pc.toNat - 0x400000) 5 = bs)
    (fits : pc.toNat - 0x400000 + 5 ≤ Img.textSection.bytes.size)
    (base : Img.textSection.address + BitVec.ofNat 64 (pc.toNat - 0x400000) = pc) :
    ∀ x ∈ codeRange pc bs, x ∈ Img.code :=
  Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes (by decide +kernel) fits base

/-- Each direct call pairs a concrete wrapper with a continuation in the
caller's region. The displacement and its placed bytes are checked at construction. -/
structure RegionCall (pc : BitVec 64) (pcs : List Nat) (ws : List Wrapper) where
  w : Wrapper
  member : w ∈ ws := by simp [postWrappers,failWrappers]
  entry : BitVec 64
  inside : entry.toNat ∈ w.pcs := by decide +kernel
  ret : (pc + (5 : BitVec 64)).toNat ∈ pcs := by decide +kernel
  disp : BitVec 32 := (entry - (pc + 5)).setWidth 32
  target : branchTarget pc 5 (disp.signExtend 64) = entry := by decide +kernel
  low : entry.toNat < LinuxUserProofs.Memory.userLimit := by decide +kernel
  allowed : refusalFree (encodeCallRel32 disp) = true := by decide +kernel
  text : ∀ x ∈ codeRange pc (encodeCallRel32 disp), x ∈ Img.code := by
    apply placed_five <;> decide +kernel

def postCall? : (pc : BitVec 64) → Option (RegionCall pc postPcs postWrappers)
  | 0x4044cd => some {w := postWrappers[0], entry := 0x4002c0}
  | 0x4044ed => some {w := postWrappers[1], entry := 0x4002a0}
  | 0x404520 => some {w := postWrappers[2], entry := 0x400120}
  | 0x404553 => some {w := postWrappers[2], entry := 0x400120}
  | 0x404586 => some {w := postWrappers[2], entry := 0x400120}
  | 0x4045bb => some {w := postWrappers[2], entry := 0x400120}
  | 0x4045f0 => some {w := postWrappers[2], entry := 0x400120}
  | 0x4046ae => some {w := postWrappers[3], entry := 0x400240}
  | _ => none

structure ReporterCall (pc : BitVec 64) extends RegionCall pc failPcs failWrappers where
  away : entry.toNat ≠ 0x405db1 := by decide +kernel
  fdSource : entry.toNat ∈ reporterFdPcs → pc.toNat ∈ reporterFdPcs := by decide +kernel

def reporterCall? : (pc : BitVec 64) → Option (ReporterCall pc)
  | 0x405dcd => some {w := failWrappers[0], entry := 0x400160}
  | 0x405de0 => some {w := failWrappers[1], entry := 0x400350}
  | 0x405df0 => some {w := failWrappers[2], entry := 0x4001a0}
  | _ => none

/-- Read the CALL's continuation back from the physical stack of the child
entering the wrapper. Non-stack registers retain the syscall arguments. -/
theorem region_call_step {s : KernelState} {tid addr pcs ws} (site : RegionCall addr pcs ws)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit)
    (writable : Accessible .Memory_Write s.external (pushAddr s) 8) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = site.entry ∧ stackPtr u = pushAddr s ∧
      u.external = memStore s.external (pushAddr s) (addr + (5 : BitVec 64)) ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      ∀ r, taskResume? u tid = some r → InRegion u tid pcs ws r := by
  obtain ⟨u,ran,hit,sp,mem,next,bytes,keep⟩ := child_call_rel32 ref user image i ready pc
    site.text site.allowed (site.target ▸ site.low) low writable
  obtain ⟨b,back⟩ := memStore_kernel_eq s.external (pushAddr s) (addr + (5 : BitVec 64))
  have rip := hit.trans site.target
  refine ⟨u,ran,rip,sp,mem,next,keep,?_⟩
  intro r hr
  cases Option.some.inj ((live_frame ref (mem.trans back)).symm.trans hr)
  exact .inr ⟨site.w,site.member,_,site.ret,bytes,.inl ⟨rfl,by change u.RIP.toNat ∈ _; rw [rip]; exact site.inside⟩⟩

theorem post_call_step {s : KernelState} {tid p addr} (site : RegionCall addr postPcs postWrappers)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit)
    (writable : Accessible .Memory_Write s.external (pushAddr s) 8) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = site.entry ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup 3) u := by
  obtain ⟨u,ran,rip,_,mem,next,_,region⟩ := region_call_step site ref user image i ready pc low writable
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (addr + (5 : BitVec 64))
  have frame := mem.trans back
  exact ⟨u,ran,rip,next,⟨fun r hr => .inr (.inr ⟨rfl,region r hr⟩),fun _ => unblocked_frame ref frame⟩,
    setup_frame held.2 ref frame (fun r hr => .inr (.inr (.inl ⟨rfl,region r hr⟩)))⟩

/-- After a reporter CALL, only the write wrapper carries the status fd.
All three wrapper entries retain the status-byte reporter phase. -/
theorem reporter_call_step {s : KernelState} {tid p j addr} (site : ReporterCall addr)
    (held : Holds rules tid p (.reporter j) s) (old : ReporterFd s tid p)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit)
    (writable : Accessible .Memory_Write s.external (pushAddr s) 8) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = site.entry ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.reporter j) u ∧ ReporterFd u tid p := by
  obtain ⟨u,ran,rip,_,mem,next,keep,region⟩ := region_call_step site.toRegionCall ref user image i ready pc low writable
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (addr + (5 : BitVec 64))
  have frame := mem.trans back
  have load : ReporterLoad u tid p := by
    intro r hr _ hit
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    exact (site.away ((congrArg BitVec.toNat rip).symm.trans hit)).elim
  refine ⟨u,ran,rip,next,⟨⟨⟨region,load⟩,fun _ => unblocked_frame ref frame⟩,setup_frame held.2.1 ref frame
    (fun r hr => .inr (.inr (.inr (region r hr)))),load⟩,?_⟩
  intro r hr member
  cases Option.some.inj ((live_frame ref frame).symm.trans hr)
  change u.RIP.toNat ∈ reporterFdPcs at member
  rw [rip] at member
  have source := old _ (resume_live ref) (by change s.RIP.toNat ∈ reporterFdPcs; rw [pc]; exact site.fdSource member)
  exact (congrArg BitVec.toNat (keep 7 (by decide))).trans source

end ProvableZdr.Gate.Proof.Extra.ChildTrack

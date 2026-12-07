import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionJump

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census

/-- The reporter table also admits the nine-byte alignment NOP between the
two syscall loops. Its prefixed encoding is present in the gate text. -/
private noncomputable def row405de7 : FastEffectSite :=
  FastEffectSite.ofReg 0x405de7 [0x66,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00]
    (fun t pf => StepEffectAt.of_model (nop_m_effect_step 0x405de7 [0x66] (by decide +kernel) (by decide +kernel)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t pf)
    (fun t pf => StepExactAt.of_model (nop_m_effect_exact 0x405de7 [0x66] (by decide +kernel) (by decide +kernel)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t pf)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x5de7 9 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

structure ReporterReg (addr : Nat) where
  row : FastEffectSite
  pc : row.pc.toNat = addr := by rfl
  next : BitVec 64 := row.pc + BitVec.ofNat 64 row.bytes.length
  guard : ∀ m, m.RIP = row.pc → row.pre m := by intro _ h; exact h
  fall : ∀ m, (row.effect m).rip = next := by intro; rfl
  member : next.toNat ∈ failPcs := by decide +kernel
  leaSource : next.toNat = 0x405dc8 → addr = 0x405dc0 := by decide +kernel
  widthSource : next.toNat = 0x405dcd → addr = 0x405dc8 := by decide +kernel
  needsLoad : next.toNat = 0x405db1 → addr = 0x405dae := by decide +kernel
  external : ∀ (m s : KernelState), (applyWrites s (row.effect m).writes).external = s.external := by intros; rfl
  fixed : ∀ m, (row.effect m).components = (row.effect default).components := by intro; rfl
  byteRegs : next.toNat ∈ ([0x405dc0,0x405dc8,0x405dcd] : List Nat) →
    addr ∈ ([0x405dc0,0x405dc8,0x405dcd] : List Nat) ∧ Component.reg 4 ∉ (row.effect default).components ∧
      Component.reg 5 ∉ (row.effect default).components := by decide +kernel
  base : Component.reg 3 ∉ (row.effect default).components := by decide +kernel
  fd : next.toNat ∈ reporterFdPcs → addr ∈ reporterFdPcs ∧ Component.reg 7 ∉ (row.effect default).components := by decide +kernel

set_option maxRecDepth 4096 in
open F4011a0P19 in
noncomputable def reporterReg? : (addr : Nat) → Option (ReporterReg addr)
  | 0x405d3e => some {row := row405d3e}
  | 0x405d43 => some {row := row405d43}
  | 0x405d8b => some {row := row405d8b}
  | 0x405d90 => some {row := row405d90}
  | 0x405d95 => some {row := row405d95}
  | 0x405da9 => some {row := row405da9}
  | 0x405dae => some {row := row405dae}
  | 0x405dc0 => some {row := row405dc0}
  | 0x405dc8 => some {row := row405dc8}
  | 0x405dd2 => some {row := row405dd2}
  | 0x405dd8 => some {row := row405dd8}
  | 0x405de7 => some {row := row405de7}
  | _ => none

/-- Includes the seven stage markers, status-buffer LEA, one-byte count,
write-result comparison and both alignment NOPs. The concrete instruction
effect exposes each register value used by later instructions. -/
theorem reporter_reg_step {s : KernelState} {tid p j addr} (site : ReporterReg addr)
    (held : Holds rules tid p (.reporter j) s) (fd : ReporterFd s tid p)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP.toNat = addr)
    (status : addr = 0x405dae → (s.regValue .rbx).toNat = 0x44e040 ∧ taskBytes s tid 0x451094 (leBytes 4 p.statusFd)) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      u.RIP = site.next ∧ u.external = s.external ∧ (site.row.effect (attemptState s i.bits)).Holds s u ∧
      Holds rules tid p (.reporter j) u ∧ ReporterFd u tid p := by
  have hit := BitVec.toNat_inj.mp (pc.trans site.pc.symm)
  obtain ⟨u,run,next,eff,mem⟩ := census_run site.row ref user image i ready hit (site.guard _ hit)
  have rip := eff.rip.trans (site.fall _)
  have same := mem.trans (site.external _ _)
  refine ⟨u,run,next,rip,same,eff,reporter_body_target held.2.1 ref same (by rw [rip]; exact site.member) ?_,?_⟩
  · intro atLoad
    obtain ⟨bx,word⟩ := status (site.needsLoad ((congrArg BitVec.toNat rip).symm.trans atLoad))
    have keep : u.regValue .rbx = s.regValue .rbx := eff.agrees.agree (.reg 3) (by rw [site.fixed]; exact site.base) rfl
    exact ⟨(congrArg BitVec.toNat keep).trans bx,by simpa only [taskBytes,taskByte,same] using word⟩
  · intro r hr dest
    cases Option.some.inj ((live_frame ref same).symm.trans hr)
    change u.RIP.toNat ∈ reporterFdPcs at dest
    rw [rip] at dest
    obtain ⟨source,apart⟩ := site.fd dest
    have old := fd _ (resume_live ref) (by change s.RIP.toNat ∈ reporterFdPcs; rw [pc]; exact source)
    have keep : u.regValue .rdi = s.regValue .rdi := eff.agrees.agree (.reg 7) (by rw [site.fixed]; exact apart) rfl
    exact (congrArg BitVec.toNat keep).trans old

/-- Store the actual low byte of RBP into the reporter's outgoing
one-byte user buffer. RDI still names the fork's status descriptor. -/
theorem reporter_store_step {s : KernelState} {tid p j}
    (held : Holds rules tid p (.reporter j) s) (fd : ReporterFd s tid p)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = 0x405db8)
    (low : (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat + 1 ≤ AddressSpace.userAddressLimit)
    (write : Accessible .Memory_Write s.external (s.regValue .rsp + 0x1e0) 1) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧ u.RIP = 0x405dc0 ∧
      u.regValue .rsp = s.regValue .rsp ∧
      taskBytes u tid (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat (leBytes 1 ((s.regValue .rbp).setWidth 8).toNat) ∧
      (F4011a0P19.row405db8.effect (attemptState s i.bits)).Holds s u ∧
      u.external = (applyWrites s (F4011a0P19.row405db8.effect (attemptState s i.bits)).writes).external ∧
      Holds rules tid p (.reporter j) u ∧ ReporterFd u tid p := by
  let addr := fun t : KernelState => t.regValue .rsp + (0x1e0 : BitVec 64)
  have bound : (addr s).toNat + 1 ≤ LinuxUserProofs.Memory.userLimit := by
    unfold AddressSpace.userAddressLimit BackingStore.pageSize at low
    unfold addr LinuxUserProofs.Memory.userLimit
    omega
  have pre := (forAllInputs_dataStorePre (addr := addr) (len := 1) (s := attemptState s i.bits) pc).mpr ⟨bound,write⟩
  obtain ⟨u,run,next,eff,mem⟩ := census_run F4011a0P19.row405db8 ref user image i ready pc pre
  have rip : u.RIP = 0x405dc0 := eff.rip
  have frame := mem.trans (CallSetup.applyWrites_byteStores _ _)
  have current : u.external.UserExecution tid := by rw [frame]; exact ⟨⟨ref.present⟩,ref.selected,ref.user,ref.spacePresent⟩
  have read : Readable u.external (addr s) 1 := by
    refine ⟨bound,fun n hn => ?_⟩
    obtain ⟨m,mapped,w⟩ := write n hn
    refine ⟨m,?_,?_⟩
    · rw [frame]; exact mapped
    · change m.pagePermissions.write = true at w
      simp [Machine.Platform.access,AddressSpace.Permissions.allows,w]
  have value : memLoad u.external (addr s) 8 = (s.regValue .rbp).setWidth 8 := eff.writes
  have word := taskBytes_of_operand (n := 1) current ((s.regValue .rbp).setWidth 8) low read value
  have keep (r : BitVec 5) : u.GPR[(gprIndex r).val]'(gprIndex r).isLt = s.GPR[(gprIndex r).val]'(gprIndex r).isLt := by
    apply eff.agrees.agree (.reg r) _ rfl
    change Component.reg r ∉ [Component.mem _ _,.rip]
    simp
  have away : u.RIP.toNat ≠ 0x405db1 := by rw [rip]; decide +kernel
  refine ⟨u,run,next,rip,keep 4,word,eff,mem,reporter_body_target held.2.1 ref frame
    (by rw [rip]; decide +kernel) (fun bad => (away bad).elim),?_⟩
  have old := fd _ (resume_live ref) (by change s.RIP.toNat ∈ reporterFdPcs; rw [pc]; decide +kernel)
  intro r hr _
  cases Option.some.inj ((live_frame ref frame).symm.trans hr)
  exact (congrArg BitVec.toNat (keep 7)).trans old

end ProvableZdr.Gate.Proof.Extra.ChildTrack

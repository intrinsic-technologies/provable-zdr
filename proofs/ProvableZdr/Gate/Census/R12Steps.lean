import ProvableZdr.Gate.Census.Step
import ProvableZdr.Gate.Contracts.CallSetup.RetCensus

/-! # Standalone `%r12`-tracking step lemmas (zero `Img.Fn.*` imports!)

Proves the 14 single-instruction `%r12` lemmas used by `Census.StackAligned`:
* `0x400016` (`mov %rsp, %r12`), `0x400019` (`lea 0x47fe0(%rip), %rsp`): register-only;
* `0x400020` (`call 0x4011a0`), `0x4011a0`..`0x4011a5` (`push %rbp/%r15/%r14/%r13`),
  `0x4011a7` (`push %r12` at `rsp = 0x447fd8`, establishing `R12SlotSaved u (s.regValue .r12)`):
  directly from BSS writability on `[0x408000, 0x554728)`;
* `0x4057ec` (`pop %r12` at `rsp = 0x447fd0`),
  `0x4057ee` (`pop %r13` at `rsp = 0x447fd8`),
  `0x4057f0` (`pop %r14` at `rsp = 0x447fe0`),
  `0x4057f2` (`pop %r15` at `rsp = 0x447fe8`),
  `0x4057f4` (`pop %rbp` at `rsp = 0x447ff0`),
  `0x4057f5` (`ret` at `rsp = 0x447ff8`): directly from BSS readability on `[0x408000, 0x554728)`. -/

namespace ProvableZdr.Gate.Proof.Census
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM CallSetup

private def notReg12 : Component → Bool
  | .reg 12 => false
  | _ => true

private theorem not_mem_reg12 {cs : List Component} (h : cs.all notReg12 = true) :
    Component.reg 12 ∉ cs := by
  intro hm
  have h1 := List.all_eq_true.mp h _ hm
  cases h1

private theorem currentSpace_eq_zero_r12 {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {space : AddressSpace}
    (hsp : s.external.space? ⟨0⟩ = some space) :
    LinuxUserProofs.Memory.space s.external = space := by
  obtain ⟨ref, _, hzero⟩ := m.user active
  have hcur : s.external.currentTask? = some ref.task := by
    unfold KernelData.currentTask?
    rw [active.1]
    exact TaskAt.lookup ref.toTaskAt
  unfold LinuxUserProofs.Memory.space KernelData.currentSpace?
  rw [hcur, Option.bind_some, hzero, hsp]
  rfl

private theorem bss_read_accessible {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {a : BitVec 64}
    (hlo : 0x408000 ≤ a.toNat) (hhi : a.toNat + 8 ≤ 0x554728) :
    LinuxUserProofs.Accessible .Memory_Read s.external a 8 := by
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  intro i hi
  have offset : a.toNat + i - 0x408000 < bss.memsz := by
    change a.toNat + i - 0x408000 < 0x14c728; omega
  obtain ⟨space, mapping, _, hsp, hmap, hback, hperms, _, _⟩ := m.images.segment member offset
  have heq : bss.vaddr + (a.toNat + i - 0x408000) = a.toNat + i := by
    change 0x408000 + (a.toNat + i - 0x408000) = a.toNat + i; omega
  rw [heq] at hmap
  have hspEq := currentSpace_eq_zero_r12 m active hsp
  have hwrite : mapping.permissions.write = true := by rw [hperms]; decide
  have hkind : mapping.kind = .privateAnonymous :=
    m.privateWrites.anonymous space hsp (a.toNat + i) mapping hmap hwrite
  have hpp : mapping.pagePermissions = mapping.permissions := by
    unfold AddressSpace.Mapping.pagePermissions; rw [hback, hkind]
  refine ⟨mapping, hspEq ▸ hmap, ?_⟩
  rw [hpp, hperms]; decide

private theorem bss_write_accessible {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {a : BitVec 64}
    (hlo : 0x408000 ≤ a.toNat) (hhi : a.toNat + 8 ≤ 0x554728) :
    LinuxUserProofs.Accessible .Memory_Write s.external a 8 := by
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  intro i hi
  have offset : a.toNat + i - 0x408000 < bss.memsz := by
    change a.toNat + i - 0x408000 < 0x14c728; omega
  obtain ⟨space, mapping, _, hsp, hmap, hback, hperms, _, _⟩ := m.images.segment member offset
  have heq : bss.vaddr + (a.toNat + i - 0x408000) = a.toNat + i := by
    change 0x408000 + (a.toNat + i - 0x408000) = a.toNat + i; omega
  rw [heq] at hmap
  have hspEq := currentSpace_eq_zero_r12 m active hsp
  have hwrite : mapping.permissions.write = true := by rw [hperms]; decide
  have hkind : mapping.kind = .privateAnonymous :=
    m.privateWrites.anonymous space hsp (a.toNat + i) mapping hmap hwrite
  have hpp : mapping.pagePermissions = mapping.permissions := by
    unfold AddressSpace.Mapping.pagePermissions; rw [hback, hkind]
  refine ⟨mapping, hspEq ▸ hmap, ?_⟩
  rw [hpp, hperms]; decide

private theorem observed_r12_exact {h s i u es pc bytes pre eff}
    (m : Control.MachineControl h s) (active : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (free : refusalFree bytes = true) (short : bytes.length < 2 ^ 32)
    (step : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (exactly : StepExactAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (guard : pre (attemptState s i.bits)) :
    (eff (attemptState s i.bits)).Holds s u ∧
      u.external = (applyWrites s (eff (attemptState s i.bits)).writes).external := by
  obtain ⟨ref, live, _⟩ := m.user active
  have ready := (m.gateAt active (ip ▸ limits.1) (ip ▸ limits.2.1)).ready (ip ▸ limits.2.2) i
  have fetch := m.fetch active text
  obtain ⟨stored, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from ip ▸ fetch)
    (refusalFree_ne_nil free) short
  obtain ⟨v, actual, _, holds, ext⟩ := engineStep_of_stepExact s pid1 ref i live ready
    step exactly fetch guard (refusal_of_codeAt s bytes free stored low)
  cases (Step.Result.next.inj (run.symm.trans actual)).1
  exact ⟨holds, ext⟩

private theorem observed_r12 {h s i u es pc bytes pre eff}
    (m : Control.MachineControl h s) (active : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (free : refusalFree bytes = true) (short : bytes.length < 2 ^ 32)
    (step : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (exactly : StepExactAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (guard : pre (attemptState s i.bits)) :
    (eff (attemptState s i.bits)).Holds s u :=
  (observed_r12_exact m active ip run limits text free short step exactly guard).1

private theorem dataPushPre_of_bss {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {pc a : BitVec 64}
    (ip : s.RIP = pc) (hpa : pushAddr s = a)
    (hlo : 0x408000 ≤ a.toNat) (hhi : a.toNat + 8 ≤ 0x554728) (i : StepInputs) :
    ForAllInputs (fun [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData] =>
      DataPushPre pc) (attemptState s i.bits) := by
  have hacc := bss_write_accessible m active hlo hhi
  intro tsc pf
  letI := Platform.Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stackModel tsc pf
  have hlow : a.toNat + 8 ≤ LinuxUserProofs.Memory.userLimit := by
    unfold LinuxUserProofs.Memory.userLimit; omega
  exact ⟨ip, hpa.symm ▸ ⟨hlow, hacc, trivial⟩⟩

private theorem dataPopPre_of_bss {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {pc a : BitVec 64}
    (ip : s.RIP = pc) (hrsp : stackPtr s = a)
    (hlo : 0x408000 ≤ a.toNat) (hhi : a.toNat + 8 ≤ 0x554728) (i : StepInputs) :
    ForAllInputs (fun [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData] =>
      DataPopPre pc) (attemptState s i.bits) := by
  have hacc := bss_read_accessible m active hlo hhi
  intro tsc pf
  letI := Platform.Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  letI := stackModel tsc pf
  have hlow : a.toNat + 8 ≤ LinuxUserProofs.Memory.userLimit := by
    unfold LinuxUserProofs.Memory.userLimit; omega
  exact ⟨ip, hrsp.symm ▸ ⟨hlow, hacc⟩⟩

theorem step_400016_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x400016)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .rsp := by
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x16 3 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400016 0x49 0xe4
      (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400016 0x49 0xe4
      (by decide +kernel) (by decide +kernel)) _ _) ip
  exact holds.writes

theorem step_400019_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x400019)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x19 7 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (lea_r64_effect_step 0x400019 0x48 (by decide +kernel) 4 (.rip 0x47fe0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (lea_r64_effect_exact 0x400019 0x48 (by decide +kernel) 4 (.rip 0x47fe0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _) ip
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

theorem step_4057ec_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4057ec) (hrsp : stackPtr s = 0x447fd0)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = stackTop s := by
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x57ec 2 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => pop_r64_rex_effect_step_data 0x4057ec 0x41 0x5c
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => pop_r64_rex_effect_exact_data 0x4057ec 0x41 0x5c
      (by decide +kernel) (by decide +kernel)) _ _)
    (dataPopPre_of_bss m active ip hrsp (by decide) (by decide) i)
  exact holds.writes.1

theorem step_4057ee_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4057ee) (hrsp : stackPtr s = 0x447fd8)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x57ee 2 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => pop_r64_rex_effect_step_data 0x4057ee 0x41 0x5d
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => pop_r64_rex_effect_exact_data 0x4057ee 0x41 0x5d
      (by decide +kernel) (by decide +kernel)) _ _)
    (dataPopPre_of_bss m active ip hrsp (by decide) (by decide) i)
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

theorem step_4057f0_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4057f0) (hrsp : stackPtr s = 0x447fe0)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x57f0 2 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => pop_r64_rex_effect_step_data 0x4057f0 0x41 0x5e
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => pop_r64_rex_effect_exact_data 0x4057f0 0x41 0x5e
      (by decide +kernel) (by decide +kernel)) _ _)
    (dataPopPre_of_bss m active ip hrsp (by decide) (by decide) i)
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

theorem step_4057f2_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4057f2) (hrsp : stackPtr s = 0x447fe8)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x57f2 2 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => pop_r64_rex_effect_step_data 0x4057f2 0x41 0x5f
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => pop_r64_rex_effect_exact_data 0x4057f2 0x41 0x5f
      (by decide +kernel) (by decide +kernel)) _ _)
    (dataPopPre_of_bss m active ip hrsp (by decide) (by decide) i)
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

theorem step_4057f4_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4057f4) (hrsp : stackPtr s = 0x447ff0)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x57f4 1 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => pop_r64_effect_step_data 0x4057f4 0x5d
      (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => pop_r64_effect_exact_data 0x4057f4 0x5d
      (by decide +kernel)) _ _)
    (dataPopPre_of_bss m active ip hrsp (by decide) (by decide) i)
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

theorem step_4057f5_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4057f5)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [ip]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [ip]; decide
  have measured : ReleasePC.reached s.RIP.toNat = true := by rw [ip]; decide +kernel
  have opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by rw [ip]; decide +kernel
  have gate := m.gateAt active lo hi
  have site := CallSetup.measured_ret_in_table lo hi measured opcode
  obtain ⟨r, _, atPC⟩ := List.mem_map.mp site
  have pre := r.pre gate atPC.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have fetch : CodeIn (codeRange 0x4057f5 [0xc3]) s :=
    m.fetch active (by
      apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0x57f5 1 <;> decide +kernel)
  have fetch' : CodeIn (codeRange s.RIP [0xc3]) s := ip.symm ▸ fetch
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch' (by decide) (by decide)
  obtain ⟨v, step, _, holds, _⟩ := engineStep_of_stepExact s pid1 task i live
    (gate.ready (by rw [ip]; decide +kernel) i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) i.tsc i.pageFaultPresent)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) i.tsc i.pageFaultPresent)
    fetch' pre (refusal_of_codeAt s [0xc3] (by decide) code low)
  cases (Step.Result.next.inj (step.symm.trans run)).1
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

/-! ### Saved `%r12` slot predicate and the 6 prologue step lemmas (`0x400020`, `0x4011a0`..`0x4011a7`) -/

/-- The 8-byte callee-saved `%r12` slot at `0x447fd0` (`f.slot - 0x28`, pushed by `0x4011a7: push %r12`
in `gate_phase`) holds little-endian word `val` in PID 1's address space. -/
def R12SlotSaved (s : KernelState) (val : BitVec 64) : Prop :=
  ∀ j < 8, Control.gateByte s (0x447fd0 + j) = some (UInt8.ofNat (val.toNat >>> (8 * j)))

private theorem selected_byte_r12 {s : KernelState} {a : BitVec 64} {v : UInt8}
    (active : Control.selected s) (read : Control.gateByte s a.toNat = some v) :
    memByte s.external a = v := by
  unfold Control.gateByte at read
  cases task : s.external.task? pid1 with
  | none => simp [task] at read
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [task, vm] at read
    | some sp =>
      have chosen : LinuxUserProofs.Memory.space s.external = sp := by
        simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, task, vm]
      cases user : AddressSpace.isUserAddress a.toNat with
      | false => simp [task, user] at read
      | true =>
        have bound : a.toNat < 2 ^ 47 - BackingStore.pageSize := of_decide_eq_true user
        rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega), chosen]
        simp only [task, bind, Option.bind, vm, user, ↓reduceIte] at read
        unfold AddressSpace.readByte? at read
        unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
        cases res : sp.resolve a.toNat with
        | none => simp [res] at read
        | some loc =>
          rcases loc with ⟨_, _, _⟩
          simp only [Option.map_some]
          simp [res] at read
          exact read.2

/-- Reading `stackTop s` at `rsp = 0x447fd0` recovers `val` from `R12SlotSaved s val`. -/
theorem R12SlotSaved.stackTop_eq {s val} (saved : R12SlotSaved s val)
    (active : Control.selected s) (hrsp : stackPtr s = 0x447fd0) :
    stackTop s = val := by
  change memLoad s.external (stackPtr s) 64 = val
  rw [hrsp]
  apply memLoad_eq_of_memByte (by decide)
  intro j hj
  have haddr : ((0x447fd0 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x447fd0 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (0x447fd0 + j % 2 ^ 64) % 2 ^ 64 = 0x447fd0 + j
    omega
  exact selected_byte_r12 active (haddr ▸ saved j hj)

private theorem byte_presence_r12 (s u : KernelState)
    (keep : u.external = {s.external with backing := u.external.backing}) (a : Nat) :
    (Control.gateByte u a).isSome = (Control.gateByte s a).isSome := by
  unfold Control.gateByte
  rw [keep]
  cases task : s.external.task? pid1 with
  | none => simp [KernelData.task?] at task ⊢; simp [task]
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [KernelData.task?, KernelData.space?] at task vm ⊢; simp [task, vm]
    | some sp =>
      simp only [KernelData.task?] at task ⊢
      simp only [KernelData.space?] at vm ⊢
      simp only [task, vm, bind, Option.bind]
      split
      · unfold AddressSpace.readByte?
        cases r : sp.resolve a with
        | none => rfl
        | some cell =>
          rcases cell with ⟨mapping, _, _⟩
          by_cases ok : mapping.permissions.allows .read = true <;> simp [ok]
      · rfl

private theorem memStore_tables_r12 (k : KernelData) (addr : BitVec 64) {n : Nat} (v : BitVec n) :
    memStore k addr v = {k with backing := (memStore k addr v).backing} := by
  unfold memStore
  generalize List.range (n / 8) = indices
  induction indices generalizing k with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    have hw (a : BitVec 64) (b : UInt8) : Machine.PhysicalMemory.write k a b =
        {k with backing := LinuxUserProofs.Memory.writeByte (LinuxUserProofs.Memory.space k) k.backing a.toNat b} :=
      LinuxUserProofs.Memory.writeByte_eq k a.toNat b
    rw [ih, hw]

theorem step_400020_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x400020) (hrsp : stackPtr s = 0x448000)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have hpa : pushAddr s = 0x447ff8 := by
    change stackPtr s - 8 = 0x447ff8; rw [hrsp]; decide
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x20 5 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun hl => call_rel32_effect_step_data 0x400020 0x117b
      (by rw [hl]; decide)) _ _)
    (StepExactAt.of_models (fun hl => call_rel32_effect_exact_data 0x400020 0x117b
      (by rw [hl]; decide)) _ _)
    (dataPushPre_of_bss m active ip hpa (by decide) (by decide) i)
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

theorem step_4011a0_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4011a0) (hrsp : stackPtr s = 0x447ff8)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have hpa : pushAddr s = 0x447ff0 := by
    change stackPtr s - 8 = 0x447ff0; rw [hrsp]; decide
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11a0 1 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => push_r64_effect_step_data 0x4011a0 0x55
      (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => push_r64_effect_exact_data 0x4011a0 0x55
      (by decide +kernel)) _ _)
    (dataPushPre_of_bss m active ip hpa (by decide) (by decide) i)
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

theorem step_4011a1_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4011a1) (hrsp : stackPtr s = 0x447ff0)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have hpa : pushAddr s = 0x447fe8 := by
    change stackPtr s - 8 = 0x447fe8; rw [hrsp]; decide
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11a1 2 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a1 0x41 0x57
      (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a1 0x41 0x57
      (by decide +kernel) (by decide +kernel)) _ _)
    (dataPushPre_of_bss m active ip hpa (by decide) (by decide) i)
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

theorem step_4011a3_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4011a3) (hrsp : stackPtr s = 0x447fe8)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have hpa : pushAddr s = 0x447fe0 := by
    change stackPtr s - 8 = 0x447fe0; rw [hrsp]; decide
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11a3 2 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a3 0x41 0x56
      (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a3 0x41 0x56
      (by decide +kernel) (by decide +kernel)) _ _)
    (dataPushPre_of_bss m active ip hpa (by decide) (by decide) i)
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

theorem step_4011a5_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4011a5) (hrsp : stackPtr s = 0x447fe0)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 := by
  have hpa : pushAddr s = 0x447fd8 := by
    change stackPtr s - 8 = 0x447fd8; rw [hrsp]; decide
  have holds := observed_r12 m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11a5 2 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a5 0x41 0x55
      (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a5 0x41 0x55
      (by decide +kernel) (by decide +kernel)) _ _)
    (dataPushPre_of_bss m active ip hpa (by decide) (by decide) i)
  exact holds.agrees.agree (.reg 12) (not_mem_reg12 rfl) rfl

theorem step_4011a7_push_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = 0x4011a7) (hrsp : stackPtr s = 0x447fd8)
    (run : Engine.step P s (.run i) = .next u es) :
    R12SlotSaved u (s.regValue .r12) := by
  have hpa : pushAddr s = 0x447fd0 := by
    change stackPtr s - 8 = 0x447fd0; rw [hrsp]; decide
  obtain ⟨holds, ext⟩ := observed_r12_exact m active ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11a7 2 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a7 0x41 0x54
      (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a7 0x41 0x54
      (by decide +kernel) (by decide +kernel)) _ _)
    (dataPushPre_of_bss m active ip hpa (by decide) (by decide) i)
  have hword : memLoad u.external 0x447fd0 64 = s.regValue .r12 := by
    have hw := holds.writes.2
    change memLoad u.external (pushAddr s) 64 = s.regValue .r12 at hw
    rw [hpa] at hw
    exact hw
  have hkeep : u.external = {s.external with backing := u.external.backing} := by
    rw [ext, pushR64Effect, pushEffect_applyWrites_external]
    exact memStore_tables_r12 s.external _ _
  have hselU : Control.selected u := by
    unfold Control.selected; rw [hkeep]; exact active
  obtain ⟨ref, _, _⟩ := m.user active
  have present := Option.get_mem ref.present
  intro j hj
  have hpres : (Control.gateByte u (0x447fd0 + j)).isSome = true := by
    rw [byte_presence_r12 s u hkeep]
    exact m.images.gateBssReadable present (by omega) (by omega)
  obtain ⟨v, hread⟩ := Option.isSome_iff_exists.mp hpres
  have haddr : ((0x447fd0 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x447fd0 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (0x447fd0 + j % 2 ^ 64) % 2 ^ 64 = 0x447fd0 + j
    omega
  have hb := selected_byte_r12 hselU (haddr.symm ▸ hread)
  rw [← storedByte_memLoad u.external 0x447fd0 j (show j < 64 / 8 from hj), hword] at hb
  exact hread.trans (congrArg some hb.symm)

end ProvableZdr.Gate.Proof.Census

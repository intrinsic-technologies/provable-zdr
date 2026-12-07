import ProvableZdr.Gate.Census.SwitchBounds
import ProvableZdr.Gate.Census.R12Steps
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept

/-! # Single-instruction `%r14` facts in `gate_main` and `gate_phase`

`%r14` holds the accepted frame's body length in `gate_main`. This file proves, for PID 1
selected at each PC:
* `0x400bc4` (`bswap %r14d`): the result is a 32-bit value;
* `0x400c09` (`cmp $0x3001, %r14d`), `0x400cbd` (`cmp $0x100011, %r14d`): CF is the 32-bit cmp;
* `0x400c10` (`jb 0x400cca`), `0x400cc4` (`jae 0x401174`): registers kept, both exits, and the
  exit to `0x400cca` needs CF set;
* `0x4011a3` (`push %r14` at `rsp = 0x447fe8`): saves `%r14` in the slot `[0x447fe0, 0x447fe8)`;
* `0x4057f0` (`pop %r14` at `rsp = 0x447fe0`): restores the saved slot;
* `flags_at_400c10` / `flags_at_400cc4`: PID 1 selected at either jcc has the CF of the cmp just
  before it, on its current `%r14d` (backward recovery through the history, as in
  `Census.SwitchBounds`).

The file stays below `Machine/Extra.lean`: the two `flags_at_*` theorems take the machine
invariant on the history and `PriorTransfers h` as premises (`Invariant.prefixMachineInv` and
`Pid1Phase.prior_transfers` supply them above `Machine/Invariant.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.R14

section Steps
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup

/-! ### Register-only steps (copied from `Census.SwitchBounds`) -/

private theorem zeroExtend32_lt (v : BitVec 32) : (v.setWidth 64).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
  exact v.isLt

private theorem observed_reg {h s i u es pc bytes pre eff} (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = pc) (run : Engine.step P s (.run i) = .next u es)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (free : refusalFree bytes = true) (short : bytes.length < 2 ^ 32)
    (step : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (exactly : StepExactAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (guard : pre (attemptState s i.bits)) :
    (eff (attemptState s i.bits)).Holds s u ∧ Control.selected u := by
  obtain ⟨ref, live, _⟩ := m.user sel
  have ready := (m.gateAt sel (ip ▸ limits.1) (ip ▸ limits.2.1)).ready (ip ▸ limits.2.2) i
  have fetch := m.fetch sel text
  obtain ⟨stored, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from ip ▸ fetch)
    (refusalFree_ne_nil free) short
  obtain ⟨v, actual, _, holds, ext⟩ := engineStep_of_stepExact s pid1 ref i live ready
    step exactly fetch guard (refusal_of_codeAt s bytes free stored low)
  cases (Step.Result.next.inj (run.symm.trans actual)).1
  have tables := CryptoBridge.kernelTables_of_effect holds
  refine ⟨holds,
    (tables.project KernelData.current (fun _ _ => rfl)).trans sel.1,
    tables.project (fun k => k.task? pid1) (fun _ _ => rfl) ▸ sel.2⟩

/-- `jcc rel32` with both directions of the condition: the taken exit needs it to hold, the
fallthrough needs it to fail. -/
private theorem jcc32_reg_step {h s i u es} {pc target : BitVec 64} (cc : BitVec 4) (d : BitVec 32)
    (m : Control.MachineControl h s) (sel : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc (0x0f :: jccOpcode32 cc :: immBytes 32 d), x ∈ Img.code)
    (free : refusalFree (0x0f :: jccOpcode32 cc :: immBytes 32 d) = true)
    (short : (0x0f :: jccOpcode32 cc :: immBytes 32 d).length < 2 ^ 32)
    (htgt : branchTarget pc 6 (d.signExtend 64) = target)
    (htgtLo : target.toNat < 2 ^ 47)
    (hne : target ≠ pc + (6 : BitVec 64)) :
    Control.selected u ∧ (∀ r, u.regValue r = s.regValue r) ∧
      (u.RIP = target ∨ u.RIP = pc + (6 : BitVec 64)) ∧
      (u.RIP = target → condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true) ∧
      (u.RIP = pc + (6 : BitVec 64) → condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false) := by
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run limits text free short
    (jcc_rel32_effect_step pc cc d) (jcc_rel32_effect_exact pc cc d) ⟨ip, fun _ => htgt ▸ htgtLo⟩
  have dest := holds.rip
  change u.RIP = (if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then branchTarget pc 6 (d.signExtend 64)
    else pc + 6) at dest
  rw [htgt] at dest
  refine ⟨selU, fun r => ?_, ?_, fun htaken => ?_, fun hfall => ?_⟩
  · have g := holds.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val)) (by simp [jccEffect]) rfl
    cases r <;> exact g
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) <;> simp [hcc] at dest <;> simp [dest]
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
    | true => rfl
    | false =>
      rw [hcc] at dest
      exact (hne (htaken.symm.trans dest)).elim
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false => rfl
    | true =>
      rw [hcc] at dest
      exact (hne (dest.symm.trans hfall)).elim

/-! ### `bswap`, the two `cmp`s and the two `jcc`s -/

theorem bswap_400bc4 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400bc4) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400bc7 ∧ (u.regValue .r14).toNat < 2 ^ 32 := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xbc4 3 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (bswap_r32_rex_effect_step 0x400bc4 0x41 (by decide +kernel) 0xce
      (by decide +kernel)) _ _)
    (StepExactAt.of_model (bswap_r32_rex_effect_exact 0x400bc4 0x41 (by decide +kernel) 0xce
      (by decide +kernel)) _ _) ip
  have hw : u.regValue .r14 = _ := holds.writes
  exact ⟨selU, holds.rip, hw ▸ zeroExtend32_lt _⟩

theorem cmp_400c09 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400c09) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400c10 ∧ u.regValue .r14 = s.regValue .r14 ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec ((s.regValue .r14).setWidth 32) 0x3001).CF := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xc09 7 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (cmp_r32_imm32_rex_effect_step 0x400c09 0x41 0xfe 0x3001
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (cmp_r32_imm32_rex_effect_exact 0x400c09 0x41 0xfe 0x3001
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _) ip
  exact ⟨selU, holds.rip, holds.agrees.agree (.reg 14) (by simp) rfl, holds.flags.1⟩

theorem cmp_400cbd {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400cbd) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400cc4 ∧ u.regValue .r14 = s.regValue .r14 ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec ((s.regValue .r14).setWidth 32) 0x100011).CF := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xcbd 7 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (cmp_r32_imm32_rex_effect_step 0x400cbd 0x41 0xfe 0x100011
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (cmp_r32_imm32_rex_effect_exact 0x400cbd 0x41 0xfe 0x100011
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _) ip
  exact ⟨selU, holds.rip, holds.agrees.agree (.reg 14) (by simp) rfl, holds.flags.1⟩

theorem jb_400c10 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400c10) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (∀ r, u.regValue r = s.regValue r) ∧ (u.RIP = 0x400cca ∨ u.RIP = 0x400c16) ∧
      (u.RIP = 0x400cca → (StatusFlags.ofRFLAGS s.RFLAGS).CF = true) := by
  obtain ⟨selU, hregs, hdest, htaken, _⟩ := jcc32_reg_step (target := 0x400cca) 2 0xb4 m sel ip run
    (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xc10 6 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨selU, hregs, hdest, fun e => by rw [← condHolds_2]; exact htaken e⟩

theorem jae_400cc4 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400cc4) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (∀ r, u.regValue r = s.regValue r) ∧ (u.RIP = 0x401174 ∨ u.RIP = 0x400cca) ∧
      (u.RIP = 0x400cca → (StatusFlags.ofRFLAGS s.RFLAGS).CF = true) := by
  obtain ⟨selU, hregs, hdest, _, hfall⟩ := jcc32_reg_step (target := 0x401174) 3 0x4aa m sel ip run
    (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xcc4 6 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨selU, hregs, hdest, fun e => ?_⟩
  have f := hfall e
  rw [condHolds_3, Bool.not_eq_false'] at f
  exact f

/-- Arithmetic: CF of a 32-bit cmp is the unsigned less-than. -/
theorem cmp32_cf (x : BitVec 64) (k : BitVec 32) :
    (cmpSpec (x.setWidth 32) k).CF = decide ((x.setWidth 32).toNat < k.toNat) := rfl

end Steps

/-! ### The saved `%r14` slot: `push %r14` at `0x4011a3` and `pop %r14` at `0x4057f0`
(helpers copied from `Census.R12Steps`) -/

section Slot
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM CallSetup

private theorem currentSpace_eq_zero {h s} (m : Control.MachineControl h s)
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
  have hspEq := currentSpace_eq_zero m active hsp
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
  have hspEq := currentSpace_eq_zero m active hsp
  have hwrite : mapping.permissions.write = true := by rw [hperms]; decide
  have hkind : mapping.kind = .privateAnonymous :=
    m.privateWrites.anonymous space hsp (a.toNat + i) mapping hmap hwrite
  have hpp : mapping.pagePermissions = mapping.permissions := by
    unfold AddressSpace.Mapping.pagePermissions; rw [hback, hkind]
  refine ⟨mapping, hspEq ▸ hmap, ?_⟩
  rw [hpp, hperms]; decide

private theorem observed_exact {h s i u es pc bytes pre eff}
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

private theorem selected_byte {s : KernelState} {a : BitVec 64} {v : UInt8}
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

private theorem byte_presence (s u : KernelState)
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

private theorem memStore_tables (k : KernelData) (addr : BitVec 64) {n : Nat} (v : BitVec n) :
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

/-- The 8-byte callee-saved `%r14` slot at `0x447fe0` (pushed by `0x4011a3: push %r14` in
`gate_phase`) holds little-endian word `val` in PID 1's address space. -/
def R14SlotSaved (s : KernelState) (val : BitVec 64) : Prop :=
  ∀ j < 8, Control.gateByte s (0x447fe0 + j) = some (UInt8.ofNat (val.toNat >>> (8 * j)))

/-- Reading `stackTop s` at `rsp = 0x447fe0` recovers `val` from `R14SlotSaved s val`. -/
theorem R14SlotSaved.stackTop_eq {s val} (saved : R14SlotSaved s val)
    (active : Control.selected s) (hrsp : stackPtr s = 0x447fe0) :
    stackTop s = val := by
  change memLoad s.external (stackPtr s) 64 = val
  rw [hrsp]
  apply memLoad_eq_of_memByte (by decide)
  intro j hj
  have haddr : ((0x447fe0 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x447fe0 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (0x447fe0 + j % 2 ^ 64) % 2 ^ 64 = 0x447fe0 + j
    omega
  exact selected_byte active (haddr ▸ saved j hj)

theorem push_4011a3 {h s i u es} (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = 0x4011a3) (hrsp : stackPtr s = 0x447fe8)
    (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011a5 ∧ R14SlotSaved u (s.regValue .r14) := by
  have hpa : pushAddr s = 0x447fe0 := by
    change stackPtr s - 8 = 0x447fe0; rw [hrsp]; decide
  obtain ⟨holds, ext⟩ := observed_exact m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11a3 2 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a3 0x41 0x56
      (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a3 0x41 0x56
      (by decide +kernel) (by decide +kernel)) _ _)
    (dataPushPre_of_bss m sel ip hpa (by decide) (by decide) i)
  have hword : memLoad u.external 0x447fe0 64 = s.regValue .r14 := by
    have hw := holds.writes.2
    change memLoad u.external (pushAddr s) 64 = s.regValue .r14 at hw
    rw [hpa] at hw
    exact hw
  have hkeep : u.external = {s.external with backing := u.external.backing} := by
    rw [ext, pushR64Effect, pushEffect_applyWrites_external]
    exact memStore_tables s.external _ _
  have hselU : Control.selected u := by
    unfold Control.selected; rw [hkeep]; exact sel
  obtain ⟨ref, _, _⟩ := m.user sel
  have present := Option.get_mem ref.present
  refine ⟨hselU, holds.rip, ?_⟩
  intro j hj
  have hpres : (Control.gateByte u (0x447fe0 + j)).isSome = true := by
    rw [byte_presence s u hkeep]
    exact m.images.gateBssReadable present (by omega) (by omega)
  obtain ⟨v, hread⟩ := Option.isSome_iff_exists.mp hpres
  have haddr : ((0x447fe0 : BitVec 64) + BitVec.ofNat 64 j).toNat = 0x447fe0 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (0x447fe0 + j % 2 ^ 64) % 2 ^ 64 = 0x447fe0 + j
    omega
  have hb := selected_byte hselU (haddr.symm ▸ hread)
  rw [← storedByte_memLoad u.external 0x447fe0 j (show j < 64 / 8 from hj), hword] at hb
  exact hread.trans (congrArg some hb.symm)

theorem pop_4057f0 {h s i u es} (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = 0x4057f0) (hrsp : stackPtr s = 0x447fe0)
    {v : BitVec 64} (saved : R14SlotSaved s v)
    (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r14 = v := by
  have holds := (observed_exact m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x57f0 2 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => pop_r64_rex_effect_step_data 0x4057f0 0x41 0x5e
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_models (fun _ => pop_r64_rex_effect_exact_data 0x4057f0 0x41 0x5e
      (by decide +kernel) (by decide +kernel)) _ _)
    (dataPopPre_of_bss m sel ip hrsp (by decide) (by decide) i)).1
  have hw : u.regValue .r14 = stackTop s := holds.writes.1
  rw [hw]
  exact saved.stackTop_eq sel hrsp

end Slot

/-! ### Backward recovery of the jcc flags (helpers copied from `Census.SwitchBounds`) -/

section History
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup Census

private theorem visible_reached_of_good (p : InstructionPath) {h s} (reach : Reached installed h s)
    (good : ∀ e ∈ h, ∀ j : Fin p.steps, parentAt e.after (p.pc (j.val + 1)) → p.arrival e j.val)
    (away : ∀ j < p.steps, p.pc (j + 1) ≠ 0x400000) {k} (bound : k ≤ p.steps)
    (atTarget : parentAt s (p.pc k)) :
    ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range k).map p.pc ∧
      ∀ e ∈ suffix, ∃ pc, parentAt e.before pc := by
  induction reach generalizing k with
  | boot ok loaded =>
    cases k with
    | zero => exact ⟨[], [], rfl, rfl, by simp⟩
    | succ j =>
      obtain ⟨ctx, found, ip⟩ := atTarget
      have start := (boot_machine (img := Img.image) rfl loaded).entry
      exact (away j (by omega) (ip.symm.trans (Control.bootContext start (boot_pid1_process loaded).2 _ found))).elim
  | @snoc h s d t es old step ih =>
    let e : Edge := ⟨s, d, t, es⟩
    have earlier : ∀ a ∈ h, ∀ j : Fin p.steps, parentAt a.after (p.pc (j.val + 1)) → p.arrival a j.val :=
      fun a mem => good a (List.mem_append_left _ mem)
    cases k with
    | zero => exact ⟨_, [], (List.append_nil _).symm, rfl, by simp⟩
    | succ j =>
      have now := good e (by simp [e]) ⟨j, by omega⟩ atTarget
      have attach {a b : List Edge} {pc} (prior : h = a ++ b) (before : parentAt s pc)
          (all : ∀ x ∈ b, ∃ y, parentAt x.before y) :
          h ++ [e] = a ++ (b ++ [e]) ∧ ∀ x ∈ b ++ [e], ∃ y, parentAt x.before y := by
        refine ⟨by rw [prior, List.append_assoc], ?_⟩
        intro x mem
        rcases List.mem_append.mp mem with inB | last
        · exact all x inB
        · cases List.mem_singleton.mp last
          exact ⟨pc, before⟩
      rcases now with ⟨quiet, before⟩ | ⟨ran, before⟩
      · obtain ⟨a, b, prior, pcs, vis⟩ := ih earlier bound before
        obtain ⟨eq, seen⟩ := attach prior before vis
        exact ⟨a, b ++ [e], eq, by simp [List.filterMap_append, quiet, pcs], seen⟩
      · obtain ⟨a, b, prior, pcs, vis⟩ := ih earlier (by omega : j ≤ p.steps) before
        obtain ⟨eq, seen⟩ := attach prior before vis
        exact ⟨a, b ++ [e], eq, by simp [List.filterMap_append, ran, pcs, List.range_succ], seen⟩

private theorem visible_history_of_prior {p : InstructionPath} {h s w}
    (past : PriorTransfers h) (inv : Invariant installed h s w)
    (clear : ProtectedInterior p)
    (single : ∀ j : Fin p.steps, (p.pc (j.val + 1)).toNat ∉ ReleasePC.repeatString)
    (away : ∀ j < p.steps, p.pc (j + 1) ≠ 0x400000)
    (atTarget : parentAt s (p.pc p.steps)) :
    ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range p.steps).map p.pc ∧
      ∀ e ∈ suffix, ∃ pc, parentAt e.before pc := by
  have noExc := past.noExceptional inv clear single
  apply visible_reached_of_good p inv.reached _ away (Nat.le_refl _) atTarget
  intro e mem j target
  apply Classical.byContradiction
  intro bad
  obtain ⟨pre, tail, rfl, _⟩ := List.eq_append_cons_of_mem mem
  obtain ⟨cursor, src⟩ := inv.prefix pre.length e (by simp)
  exact noExc ⟨pre, e, tail, cursor, rfl, by simpa using src, j, target, bad⟩

private theorem inv_after_split {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ c, Invariant installed (front ++ [e]) e.after c := by
  obtain ⟨_, path⟩ := last_segment (e := e) (split ▸ inv.reached)
  cases back with
  | nil =>
    cases path
    exact ⟨w, by simpa [split] using inv⟩
  | cons nxt rest =>
    have eqAfter : e.after = nxt.before := by cases path; rfl
    have hsplit : h = (front ++ [e]) ++ nxt :: rest := by simp [split]
    obtain ⟨v, arch⟩ := inv.prefix (front ++ [e]).length nxt (by simp [hsplit])
    have takeEq : h.take (front ++ [e]).length = front ++ [e] := by rw [hsplit, List.take_left]
    rw [eqAfter]
    exact ⟨v, takeEq ▸ arch⟩

private theorem idle_segment_keeps_scrub (visibleKept : Pid1VisibleKept)
    {h s w pre mid post} (machine : ∀ x ∈ h, MachineInv x.before) (inv : Invariant installed h s w)
    (hsplit : h = pre ++ mid ++ post)
    {st endSt : KernelState} (hpath : DispatcherPath st mid endSt)
    (hstart : ∀ e rest, mid = e :: rest → e.before = st)
    (hpre_inv : ∃ c, Invariant installed pre st c)
    (hq : ∀ e ∈ mid, parentInstruction e = none)
    {ctx : Machine.ThreadContext} (hsc : Control.scrubContext st = some ctx) :
    Control.scrubContext endSt = some ctx := by
  induction mid generalizing pre st with
  | nil =>
    cases hpath
    exact hsc
  | cons e rest ih =>
    rcases e with ⟨a, d, b, es⟩
    have ha : a = st := hstart ⟨a, d, b, es⟩ rest rfl
    subst ha
    cases hpath with
    | cons step _ restPath =>
      obtain ⟨c, invPre⟩ := hpre_inv
      have hscB : Control.scrubContext b = some ctx :=
        idle_keeps_scrub visibleKept invPre (machine ⟨a, d, b, es⟩ (by rw [hsplit]; simp)) step
          (hq ⟨a, d, b, es⟩ List.mem_cons_self) hsc
      have hsplit' : h = (pre ++ [⟨a, d, b, es⟩]) ++ rest ++ post := by
        simpa [List.append_assoc] using hsplit
      have hinvNext : ∃ c', Invariant installed (pre ++ [⟨a, d, b, es⟩]) b c' :=
        inv_after_split inv (by simpa [List.append_assoc] using hsplit)
      exact ih hsplit' restPath (fun _ _ he => by subst he; cases restPath; rfl) hinvNext
        (fun x hx => hq x (List.mem_cons_of_mem _ hx)) hscB

private theorem inv_at_split {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ c, Invariant installed front e.before c := by
  obtain ⟨c, arch⟩ := inv.prefix front.length e (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

private theorem parentInstr_source {e : Edge} {pc : BitVec 64}
    (h : parentInstruction e = some pc) :
    ∃ i, e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = pc := by
  cases hd : e.decision <;> simp only [parentInstruction, hd] at h <;> try contradiction
  split at h
  · rename_i hrun
    exact ⟨_, rfl, by simpa [Control.selected] using hrun, Option.some.inj h⟩
  · cases h

private theorem ctx_of_selected_idle (visibleKept : Pid1VisibleKept)
    {h s w front e mid back} (machine : ∀ x ∈ h, MachineInv x.before) (inv : Invariant installed h s w)
    (hsplit : h = front ++ e :: (mid ++ back))
    (selAfter : Control.selected e.after)
    (hq : ∀ x ∈ mid, parentInstruction x = none)
    {endSt : KernelState} (hseg : DispatcherPath e.after mid endSt)
    (selEnd : Control.selected endSt) :
    Machine.ThreadContext.capture endSt = Machine.ThreadContext.capture e.after := by
  have hscStart : Control.scrubContext e.after = some (Machine.ThreadContext.capture e.after) :=
    Control.activeContext selAfter.1 selAfter.2
  have hscEnd : Control.scrubContext endSt = some (Machine.ThreadContext.capture e.after) :=
    idle_segment_keeps_scrub visibleKept machine inv
      (by simpa [List.append_assoc] using hsplit) hseg
      (fun _ _ he => by cases he; cases hseg; rfl)
      (inv_after_split inv hsplit) hq hscStart
  exact Option.some.inj ((Control.activeContext selEnd.1 selEnd.2).symm.trans hscEnd)

/-- The one-step path `[cmp, jcc]`. -/
private def cmpPath (cmp jcc : BitVec 64) : InstructionPath :=
  ⟨fun i => (#[cmp, jcc] : Array (BitVec 64))[i]?.getD 0, 1⟩

/-- PID 1 selected at `jcc` whose only measured predecessor is a `cmp` that keeps `%r14` and
sets CF from `%r14d`: CF at the `jcc` is that cmp's CF on PID 1's current `%r14d`. -/
private theorem flags_of_cmp {h s w} (machine : ∀ x ∈ h, MachineInv x.before)
    (past : PriorTransfers h) (inv : Invariant installed h s w) (active : Control.selected s)
    (cmp jcc : BitVec 64) (k : BitVec 32) (ip : s.RIP = jcc)
    (clear : ProtectedInterior (cmpPath cmp jcc))
    (single : jcc.toNat ∉ ReleasePC.repeatString) (away : jcc ≠ 0x400000)
    (stepCmp : ∀ {g t i u es}, Control.MachineControl g t → Control.selected t → t.RIP = cmp →
      Engine.step P t (.run i) = .next u es →
      Control.selected u ∧ u.regValue .r14 = t.regValue .r14 ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec ((t.regValue .r14).setWidth 32) k).CF) :
    (StatusFlags.ofRFLAGS s.RFLAGS).CF = (cmpSpec ((s.regValue .r14).setWidth 32) k).CF := by
  have pos : parentAt s ((cmpPath cmp jcc).pc (cmpPath cmp jcc).steps) :=
    ⟨_, Control.activeContext active.1 active.2, ip⟩
  obtain ⟨pre, suffix, hEq, seq, _⟩ := visible_history_of_prior past inv clear
    (fun j => by cases j using Fin.cases with
      | zero => exact single
      | succ j => exact j.elim0)
    (fun j hj => by
      obtain rfl : j = 0 := by change j < 1 at hj; omega
      exact away) pos
  change suffix.filterMap parentInstruction = [cmp] at seq
  obtain ⟨i0, e0, i1, rfl, _, run0, seq0⟩ := List.filterMap_eq_cons_iff.mp seq
  have q1 : ∀ e ∈ i1, parentInstruction e = none := List.filterMap_eq_nil_iff.mp seq0
  have split0 : h = (pre ++ i0) ++ e0 :: i1 := by rw [hEq]; simp
  obtain ⟨j0, dec0, sel0, ip0⟩ := parentInstr_source run0
  obtain ⟨_, inv0⟩ := inv_at_split inv split0
  obtain ⟨st0, path0⟩ := last_segment (e := e0) (split0 ▸ inv.reached)
  obtain ⟨sel0', hr14, hcf⟩ := stepCmp inv0.endpoint.refined.machine sel0 ip0 (dec0 ▸ st0)
  have cap : Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after :=
    ctx_of_selected_idle Receive.pid1VisibleKept_closed machine inv (back := [])
      (by rw [List.append_nil]; exact split0) sel0' q1 path0 active
  have hfl : s.RFLAGS = e0.after.RFLAGS := congrArg Machine.ThreadContext.RFLAGS cap
  have hreg : s.regValue .r14 = e0.after.regValue .r14 := congrArg (fun c => c.get .r14) cap
  rw [hfl, hreg, hr14]
  exact hcf

set_option maxRecDepth 16384 in
private theorem path_400c10_protected : ProtectedInterior (cmpPath 0x400c09 0x400c10) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
private theorem path_400cc4_protected : ProtectedInterior (cmpPath 0x400cbd 0x400cc4) := by
  unfold ProtectedInterior; decide +kernel

/-- PID 1 selected at a jcc: its CF is the one the cmp just before it set, on its current r14d. -/
theorem flags_at_400c10 {h s w} (machine : ∀ x ∈ h, MachineInv x.before) (past : PriorTransfers h)
    (inv : Invariant installed h s w) (active : Control.selected s) (ip : s.RIP = 0x400c10) :
    (StatusFlags.ofRFLAGS s.RFLAGS).CF = (cmpSpec ((s.regValue .r14).setWidth 32) 0x3001).CF :=
  flags_of_cmp machine past inv active 0x400c09 0x400c10 0x3001 ip path_400c10_protected
    (by decide +kernel) (by decide)
    (fun m sel ip run => let r := cmp_400c09 m sel ip run; ⟨r.1, r.2.2.1, r.2.2.2⟩)

/-- PID 1 selected at a jcc: its CF is the one the cmp just before it set, on its current r14d. -/
theorem flags_at_400cc4 {h s w} (machine : ∀ x ∈ h, MachineInv x.before) (past : PriorTransfers h)
    (inv : Invariant installed h s w) (active : Control.selected s) (ip : s.RIP = 0x400cc4) :
    (StatusFlags.ofRFLAGS s.RFLAGS).CF = (cmpSpec ((s.regValue .r14).setWidth 32) 0x100011).CF :=
  flags_of_cmp machine past inv active 0x400cbd 0x400cc4 0x100011 ip path_400cc4_protected
    (by decide +kernel) (by decide)
    (fun m sel ip run => let r := cmp_400cbd m sel ip run; ⟨r.1, r.2.2.1, r.2.2.2⟩)

end History

end ProvableZdr.Gate.Proof.Sub.Kept.R14

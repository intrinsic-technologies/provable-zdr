import ProvableZdr.Gate.Census.Step
import ProvableZdr.Gate.Contracts.CallSetup.EffectRows

/-! # Fast instruction step sites without `writesAt` or unnecessary `Control.locate`

`GateEffectSite` proves `Control.locate pc = some loc` (via `kernel_rfl`, scanning up to
19,583 bytes + 3,053 instructions in `f_4011a0`) and `writesAt pc s loc.body = (effect s).writes`
(walking deep basic blocks up to depth 125+). Neither is needed for `StepSpec`:
* `engineStep_of_stepExact` already supplies `u.external = (applyWrites s (effect ...).writes).external`,
  which gives `Pid1Phase.RunRow` without `writesAt`;
* register/immediate-only instructions only need `pre s := s.RIP = pc`;
* fixed-RSP loads and stores in `gate_phase` (`f_4011a0`, 1,838 rows!) only need
  `DataStorePre`/`DataLoadPre` on `[0x408000, 0x554728)`, which follow directly from
  `m.dispatcher.stack` (`rsp = 0x4479d0`), `m.images.segment` (BSS), and `m.privateWrites.anonymous`!
-/

namespace ProvableZdr.Gate.Proof.Census
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM CallSetup

/-! ### Direct BSS accessibility for fixed-RSP loads and stores in `gate_phase` -/

private theorem currentSpace_eq_zero {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {space : AddressSpace}
    (hsp : s.external.space? ⟨0⟩ = some space) :
    LinuxUserProofs.Memory.space s.external = space := by
  obtain ⟨ref, hlive, hzero⟩ := m.user active
  have hcur : s.external.currentTask? = some ref.task := by
    unfold KernelData.currentTask?
    rw [active.1]
    exact TaskAt.lookup ref.toTaskAt
  unfold LinuxUserProofs.Memory.space KernelData.currentSpace?
  rw [hcur, Option.bind_some, hzero, hsp]
  rfl

private theorem bss_accessible {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (mode : Memory_Access_Type)
    (hmode : mode = .Memory_Read ∨ mode = .Memory_Write)
    {a : BitVec 64} {len : Nat}
    (hlo : 0x408000 ≤ a.toNat) (hhi : a.toNat + len ≤ 0x554728) :
    LinuxUserProofs.Accessible mode s.external a len := by
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  intro i hi
  have offset : a.toNat + i - 0x408000 < bss.memsz := by
    change a.toNat + i - 0x408000 < 0x14c728; omega
  obtain ⟨space, mapping, bp, hsp, hmap, hback, hperms, _, _⟩ := m.images.segment member offset
  have heq : bss.vaddr + (a.toNat + i - 0x408000) = a.toNat + i := by
    change 0x408000 + (a.toNat + i - 0x408000) = a.toNat + i; omega
  rw [heq] at hmap
  have hspEq : LinuxUserProofs.Memory.space s.external = space := currentSpace_eq_zero m active hsp
  have hwrite : mapping.permissions.write = true := by
    rw [hperms]; decide
  have hkind : mapping.kind = .privateAnonymous :=
    m.privateWrites.anonymous space hsp (a.toNat + i) mapping hmap hwrite
  have hpp : mapping.pagePermissions = mapping.permissions := by
    unfold AddressSpace.Mapping.pagePermissions
    rw [hback, hkind]
  refine ⟨mapping, hspEq ▸ hmap, ?_⟩
  rw [hpp, hperms]
  rcases hmode with rfl | rfl <;> decide

theorem phaseRsp_eq {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {pc : BitVec 64} (atPC : s.RIP = pc)
    (inPhase : (0x4011b1 ≤ pc.toNat ∧ pc.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ pc.toNat ∧ pc.toNat < 0x405e1f)) :
    s.regValue .rsp = 0x4479d0 := by
  have found := Control.activeContext active.1 active.2
  have hnat : (s.regValue .rsp).toNat = Control.phaseSP := by
    have hs := m.dispatcher.stack (Machine.ThreadContext.capture s) found (by
      change (0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4) ∨
        (0x4057f6 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x405e1f)
      rw [atPC]; exact inPhase)
    exact hs
  exact BitVec.toNat_inj.mp hnat

private theorem addrMode_rsp_eval (am : AddrMode) (next : BitVec 64) (d : Disp)
    (ham : am = .sib 4 none 0 d ∨ am = .base 4 d) (s : KernelState)
    (hrsp : s.regValue .rsp = 0x4479d0) :
    am.addr s next = (0x4479d0 : BitVec 64) + d.value := by
  rcases ham with rfl | rfl <;>
    exact congrArg (· + d.value) hrsp

theorem dataStorePre_phase_rsp_fn {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {pc next : BitVec 64} (atPC : s.RIP = pc)
    (am : AddrMode) (width : Nat) (d : Disp)
    (ham : am = .sib 4 none 0 d ∨ am = .base 4 d)
    (inPhase : (0x4011b1 ≤ pc.toNat ∧ pc.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ pc.toNat ∧ pc.toNat < 0x405e1f))
    (hlo : 0x408000 ≤ ((0x4479d0 : BitVec 64) + d.value).toNat)
    (hhi : ((0x4479d0 : BitVec 64) + d.value).toNat + width ≤ 0x554728)
    (i : StepInputs) :
    ForAllInputs (fun [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData] =>
      DataStorePre pc (fun st => am.addr st next) width) (attemptState s i.bits) := by
  have hrsp : s.regValue .rsp = 0x4479d0 := phaseRsp_eq m active atPC inPhase
  have haddr : am.addr (attemptState s i.bits) next = (0x4479d0 : BitVec 64) + d.value :=
    addrMode_rsp_eval am next d ham (attemptState s i.bits) hrsp
  have hacc := bss_accessible m active .Memory_Write (.inr rfl) hlo hhi
  intro tsc pf
  letI := Platform.Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  have hlow : ((0x4479d0 : BitVec 64) + d.value).toNat + width ≤ LinuxUserProofs.Memory.userLimit := by
    unfold LinuxUserProofs.Memory.userLimit; omega
  exact ⟨atPC, haddr.symm ▸ ⟨hlow, hacc, trivial⟩⟩

theorem dataLoadPre_phase_rsp {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) {pc next : BitVec 64} (atPC : s.RIP = pc)
    (am : AddrMode) (width : Nat) (d : Disp)
    (ham : am = .sib 4 none 0 d ∨ am = .base 4 d)
    (inPhase : (0x4011b1 ≤ pc.toNat ∧ pc.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ pc.toNat ∧ pc.toNat < 0x405e1f))
    (hlo : 0x408000 ≤ ((0x4479d0 : BitVec 64) + d.value).toNat)
    (hhi : ((0x4479d0 : BitVec 64) + d.value).toNat + width ≤ 0x554728)
    (i : StepInputs) :
    ForAllInputs (fun [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
      [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
      [DataModel KernelData] [StackModel KernelData] =>
      DataLoadPre pc (fun st => am.addr st next) width) (attemptState s i.bits) := by
  have hrsp : s.regValue .rsp = 0x4479d0 := phaseRsp_eq m active atPC inPhase
  have haddr : am.addr (attemptState s i.bits) next = (0x4479d0 : BitVec 64) + d.value :=
    addrMode_rsp_eval am next d ham (attemptState s i.bits) hrsp
  have hacc := bss_accessible m active .Memory_Read (.inl rfl) hlo hhi
  intro tsc pf
  letI := Platform.Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  have hlow : ((0x4479d0 : BitVec 64) + d.value).toNat + width ≤ LinuxUserProofs.Memory.userLimit := by
    unfold LinuxUserProofs.Memory.userLimit; omega
  exact ⟨atPC, haddr.symm ▸ ⟨hlow, hacc⟩⟩

/-! ### FastEffectSite: step site without `writesAt` or unnecessary `Control.locate` -/

structure FastEffectSite where
  pc : BitVec 64
  bytes : List UInt8
  effect : KernelState → X86Proofs.Effect
  pre : KernelState → Prop
  text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code
  short : bytes.length < 2^32
  free : refusalFree bytes = true
  range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString
  guard : ∀ {h s}, Control.MachineControl h s → Control.selected s → s.RIP = pc →
    ∀ i : StepInputs, pre (attemptState s i.bits)
  model : ∀ tsc pf, StepEffectAt tsc pf pre (codeRange pc bytes) effect
  exactModel : ∀ tsc pf, StepExactAt tsc pf pre (codeRange pc bytes) effect

theorem FastEffectSite.step {h s i u es} (row : FastEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    (row.effect (attemptState s i.bits)).Holds s u ∧
      ∃ b, u.external = { s.external with backing := b } := by
  obtain ⟨ref, existsRef, _⟩ := m.user active
  have region := row.range
  rw [← atPC] at region
  have gate := m.gateAt active region.1 region.2.1
  have text := m.fetch active row.text
  have ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.bytes) s from atPC ▸ text)
    (refusalFree_ne_nil row.free) row.short
  obtain ⟨v, one, _, holds, mem⟩ := engineStep_of_stepExact s pid1 ref i existsRef (gate.ready region.2.2 i)
    (row.model _ _) (row.exactModel _ _) text (row.guard m active atPC i)
    (refusal_of_codeAt s row.bytes row.free encoded low)
  cases (Step.Result.next.inj (one.symm.trans run)).1
  exact ⟨holds, _, mem.trans (applyWrites_byteStores _ _)⟩

/-- Build a `FastEffectSite` for a register/immediate-only instruction (`pre := fun s => s.RIP = pc`). -/
def FastEffectSite.ofReg (pc : BitVec 64) (bytes : List UInt8)
    {effect : KernelState → X86Proofs.Effect}
    (step : ∀ t p, StepEffectAt t p (fun s => s.RIP = pc) (codeRange pc bytes) effect)
    (exactModel : ∀ t p, StepExactAt t p (fun s => s.RIP = pc) (codeRange pc bytes) effect)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (short : bytes.length < 2^32) (free : refusalFree bytes = true)
    (range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString) :
    FastEffectSite :=
  ⟨pc, bytes, effect, fun s => s.RIP = pc, text, short, free, range,
    fun _ _ atPC _ => atPC, step, exactModel⟩

/-- Build a `FastEffectSite` for a fixed-RSP store in `gate_phase` (`DataStorePre` with `fun st => am.addr st next` or `storeAddrAt`). -/
def FastEffectSite.ofPhaseRspStore (pc : BitVec 64) (bytes : List UInt8)
    {am : AddrMode} {next : BitVec 64} {width : Nat} (d : Disp)
    {effect : KernelState → X86Proofs.Effect}
    (step : ∀ t p, StepEffectAt t p
      (ForAllInputs (fun [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
        [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
        [DataModel KernelData] [StackModel KernelData] =>
        DataStorePre pc (fun st => am.addr st next) width))
      (codeRange pc bytes) effect)
    (exactModel : ∀ t p, StepExactAt t p
      (ForAllInputs (fun [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
        [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
        [DataModel KernelData] [StackModel KernelData] =>
        DataStorePre pc (fun st => am.addr st next) width))
      (codeRange pc bytes) effect)
    (ham : am = .sib 4 none 0 d ∨ am = .base 4 d)
    (inPhase : (0x4011b1 ≤ pc.toNat ∧ pc.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ pc.toNat ∧ pc.toNat < 0x405e1f))
    (hlo : 0x408000 ≤ ((0x4479d0 : BitVec 64) + d.value).toNat)
    (hhi : ((0x4479d0 : BitVec 64) + d.value).toNat + width ≤ 0x554728)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (short : bytes.length < 2^32) (free : refusalFree bytes = true)
    (range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString) :
    FastEffectSite :=
  ⟨pc, bytes, effect, _, text, short, free, range,
    fun m active atPC i => dataStorePre_phase_rsp_fn m active atPC am width d ham inPhase hlo hhi i,
    step, exactModel⟩

/-- Build a `FastEffectSite` for a fixed-RSP load in `gate_phase` (`DataLoadPre` with `fun st => am.addr st next`). -/
def FastEffectSite.ofPhaseRspLoad (pc : BitVec 64) (bytes : List UInt8)
    {am : AddrMode} {next : BitVec 64} {width : Nat} (d : Disp)
    {effect : KernelState → X86Proofs.Effect}
    (step : ∀ t p, StepEffectAt t p
      (ForAllInputs (fun [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
        [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
        [DataModel KernelData] [StackModel KernelData] =>
        DataLoadPre pc (fun st => am.addr st next) width))
      (codeRange pc bytes) effect)
    (exactModel : ∀ t p, StepExactAt t p
      (ForAllInputs (fun [Bindings] [Translate_Linear_To_Physical.Semantics KernelData]
        [Handle_Vectored_Event.Semantics KernelData] [MemoryModel KernelData]
        [DataModel KernelData] [StackModel KernelData] =>
        DataLoadPre pc (fun st => am.addr st next) width))
      (codeRange pc bytes) effect)
    (ham : am = .sib 4 none 0 d ∨ am = .base 4 d)
    (inPhase : (0x4011b1 ≤ pc.toNat ∧ pc.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ pc.toNat ∧ pc.toNat < 0x405e1f))
    (hlo : 0x408000 ≤ ((0x4479d0 : BitVec 64) + d.value).toNat)
    (hhi : ((0x4479d0 : BitVec 64) + d.value).toNat + width ≤ 0x554728)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (short : bytes.length < 2^32) (free : refusalFree bytes = true)
    (range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString) :
    FastEffectSite :=
  ⟨pc, bytes, effect, _, text, short, free, range,
    fun m active atPC i => dataLoadPre_phase_rsp m active atPC am width d ham inPhase hlo hhi i,
    step, exactModel⟩

/-- Build a `FastEffectSite` for a located memory instruction, without `writesAt`. -/
def FastEffectSite.ofLocated (pc : BitVec 64) (bytes : List UInt8) (loc : Control.Location)
    {pre : KernelState → Prop} {effect : KernelState → X86Proofs.Effect}
    (step : ∀ t p, StepEffectAt t p pre (codeRange pc bytes) effect)
    (exactModel : ∀ t p, StepExactAt t p pre (codeRange pc bytes) effect)
    (placed : Control.locate pc = some loc)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (short : bytes.length < 2^32) (free : refusalFree bytes = true)
    (range : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (guard : ∀ s, Control.guards pc s loc.body → pre s) : FastEffectSite :=
  ⟨pc, bytes, effect, pre, text, short, free, range,
    fun m active atPC i => by
      have region := range
      rw [← atPC] at region
      have gate := m.gateAt active region.1 region.2.1
      have g := gate.pre (atPC.symm ▸ placed) i
      rw [atPC] at g
      exact guard _ g,
    step, exactModel⟩

private theorem fast_fallSite_parts {pc next : Nat} (h : checkFallSite pc next = true) :
    previousStart next = some pc ∧ gateKeepsFrames pc = true ∧
    Qemu.image.byte (0x23000 + (pc - 0x400000)) ≠ 0xc3 := by
  simp only [checkFallSite, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem stepSpec_fast_keep (row : FastEffectSite) {next : BitVec 64}
    (hrip : ∀ st, (row.effect st).rip = next)
    (hsite : checkFallSite row.pc.toNat next.toNat = true := by decide +kernel)
    (hdf : ∀ st, effectKeepsDf (row.effect st) = true := by intro _; rfl)
    (hrsp : ∀ st, effectKeepsRsp (row.effect st) = true := by intro _; rfl) :
    StepSpec row.pc (.ord .keep (.fall next)) := by
  obtain ⟨hadj, hkeep, hnotret⟩ := fast_fallSite_parts hsite
  intro h s w i u es inv active atPC run
  obtain ⟨holds, b, ext⟩ := row.step inv.endpoint.refined.machine active atPC run
  have hdf' : u.RFLAGS.DF = s.RFLAGS.DF :=
    holds.agrees.agree .df (not_mem_components_df_of_keeps (hdf _)) rfl
  have hrsp' : stackPtr u = stackPtr s :=
    holds.agrees.agree (.reg 4) (not_mem_components_rsp_of_keeps (hrsp _)) rfl
  refine ⟨⟨by rw [ext]; rfl, by rw [ext], fun h0 => hdf'.trans h0⟩,
    ⟨hrsp', stackChange_of_keepPC (atPC ▸ hkeep)⟩,
    ⟨holds.rip.trans (hrip _), atPC ▸ hadj, atPC ▸ hnotret⟩⟩

theorem stepSpec_fast_add (row : FastEffectSite) {next delta : BitVec 64}
    (hrip : ∀ st, (row.effect st).rip = next)
    (hrsp : ∀ s u (i : StepInputs), (row.effect (attemptState s i.bits)).Holds s u → stackPtr u = stackPtr s + delta)
    (hsite : checkFallSite row.pc.toNat next.toNat = true := by decide +kernel)
    (hdf : ∀ st, effectKeepsDf (row.effect st) = true := by intro _; rfl) :
    StepSpec row.pc (.ord (.add delta) (.fall next)) := by
  obtain ⟨hadj, hkeep, hnotret⟩ := fast_fallSite_parts hsite
  intro h s w i u es inv active atPC run
  obtain ⟨holds, b, ext⟩ := row.step inv.endpoint.refined.machine active atPC run
  have hdf' : u.RFLAGS.DF = s.RFLAGS.DF :=
    holds.agrees.agree .df (not_mem_components_df_of_keeps (hdf _)) rfl
  refine ⟨⟨by rw [ext]; rfl, by rw [ext], fun h0 => hdf'.trans h0⟩,
    ⟨hrsp s u i holds, stackChange_of_keepPC (atPC ▸ hkeep)⟩,
    ⟨holds.rip.trans (hrip _), atPC ▸ hadj, atPC ▸ hnotret⟩⟩

end ProvableZdr.Gate.Proof.Census

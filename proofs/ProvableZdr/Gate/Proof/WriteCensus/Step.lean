import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames

/-! # Exact memory-write specifications for the 4,841 reached PID-1 gate PCs

Every reached gate PC gets a computable `WriteKind` classifying the exact byte addresses its
selected PID-1 instruction may write:
* `.none` — writes zero bytes (non-store ALU/load/nop, jump, ret, syscall, switch);
* `.const addr width` — writes `[addr, addr + width)` (fixed `gate_phase` RSP stores & RIP-relative);
* `.push` — writes `[pushAddr s, pushAddr s + 8)`;
* `.call len` — writes `[pushAddr s, pushAddr s + 8)` and initializes `SlotSaved` for the new frame;
* `.regDisp reg disp width` — writes `[s.GPR[reg] + disp, + width)`;
* `.regIdx base idx scale disp width` — writes `[s.GPR[base] + (s.GPR[idx] <<< scale) + disp, + width)`;
* `.rep width` — writes zero bytes when `rcx = 0`, else `[s.regValue .rdi, + width)`.

All constructors reuse the already-compiled `FastEffectSite` / `GateEffectSite` rows in
`ProvableZdr.Gate.Census.Rows.*` without re-running `Control.locate`, `writesAt`, or `StepEffectAt.of_model`. -/

namespace ProvableZdr.Gate.Proof.WriteCensus
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open CallSetup Census

/-! ### Computable write-footprint descriptors -/

/-- Computable write footprint of one selected PID-1 gate instruction. -/
inductive WriteKind where
  | none
  | const (addr : BitVec 64) (width : Nat)
  | push
  | call (len : Nat)
  | regDisp (reg : Fin 16) (disp : BitVec 64) (width : Nat)
  | regIdx (base idx : Fin 16) (scale : Nat) (disp : BitVec 64) (width : Nat)
  | rep (width : Nat)
  deriving DecidableEq

/-- Read a 64-bit GPR by index as a `BitVec 64`. -/
abbrev gpr64 (s : KernelState) (r : Fin 16) : BitVec 64 := s.GPR[r.val]

/-- Every byte address `a` that executing `wk` from state `s` may modify. -/
def WriteKind.MayWrite (wk : WriteKind) (s : KernelState) (a : Nat) : Prop :=
  match wk with
  | .none => False
  | .const base w => ∃ j < w, a = (base + BitVec.ofNat 64 j).toNat
  | .push | .call _ => ∃ j < 8, a = (pushAddr s + BitVec.ofNat 64 j).toNat
  | .regDisp r disp w => ∃ j < w, a = (gpr64 s r + disp + BitVec.ofNat 64 j).toNat
  | .regIdx b idx sc disp w =>
      ∃ j < w, a = (gpr64 s b + (gpr64 s idx <<< sc) + disp + BitVec.ofNat 64 j).toNat
  | .rep w => s.regValue .rcx ≠ 0 ∧ ∃ j < w, a = (s.regValue .rdi + BitVec.ofNat 64 j).toNat

/-- Exact per-PC memory write specification for a selected PID-1 instruction at `pc`. -/
def WriteSpec (pc : BitVec 64) (wk : WriteKind) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es →
    (∀ a, ¬ wk.MayWrite s a → Control.gateByte u a = Control.gateByte s a) ∧
    (∀ len, wk = .call len →
      0x408000 ≤ (pushAddr s).toNat → (pushAddr s).toNat + 8 ≤ 0x554728 →
      SlotSaved u ⟨⟨s, .run i, u, es⟩, len⟩)

def WriteRegion (entries : List (BitVec 64 × WriteKind)) : Prop :=
  ∀ p ∈ entries, WriteSpec p.1 p.2

/-! ### Core backing-store preservation under `applyByteStores` -/

private theorem readByte_applyByteStores_avoid {sp : AddressSpace}
    (sep : CryptoBridge.SeparateBacking sp) (xs : List (Nat × UInt8))
    (back : BackingStore) {a : Nat} (avoid : ∀ x ∈ xs, x.1 ≠ a) :
    sp.readByte? (Cleanup.applyByteStores sp back xs) .read a = sp.readByte? back .read a := by
  induction xs generalizing back with
  | nil => rfl
  | cons x xs ih =>
    rw [Cleanup.applyByteStores, List.foldl_cons]
    have hrest := ih (LinuxUserProofs.Memory.writeByte sp back x.1 x.2)
      (fun y hy => avoid y (List.mem_cons_of_mem _ hy))
    rw [Cleanup.applyByteStores] at hrest
    rw [hrest]
    rcases x with ⟨addr, v⟩
    have hne : addr ≠ a := avoid (addr, v) List.mem_cons_self
    have hbyte := LinuxUserProofs.Memory.byte_writeByte_of_location_ne sp back addr v a
      (fun cell h1 h2 => hne (sep _ _ _ h1 h2))
    unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location at hbyte
    unfold AddressSpace.readByte?
    cases res : sp.resolve a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨mapping, page, off⟩
      simp only [res, Option.map_some] at hbyte
      simp only [bind, Option.bind, hbyte]

/-- Any `applyByteStores` update on PID 1's address space preserves `Control.gateByte` at every
address `a` not listed in `xs`. -/
theorem gateByte_of_applyByteStores {h s u} (m : Control.MachineControl h s)
    (active : Control.selected s) {xs : List (Nat × UInt8)}
    (ext : u.external = { s.external with backing := (Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs) })
    {a : Nat} (avoid : ∀ x ∈ xs, x.1 ≠ a) :
    Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have chosen : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
      active.1, task, sid, vm]
  rw [chosen] at ext
  unfold Control.gateByte
  rw [ext]
  simp only [KernelData.task?] at task ⊢
  simp only [KernelData.space?] at vm ⊢
  simp only [task, bind, Option.bind, sid, vm]
  split
  · exact readByte_applyByteStores_avoid (m.separateBacking sp vm) xs s.external.backing avoid
  · rfl

/-! ### Exact backing-store step lemmas for `FastEffectSite` and `GateEffectSite` -/

theorem fastStepExactBacking {h s i u es} (row : FastEffectSite)
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    (row.effect (attemptState s i.bits)).Holds s u ∧
      u.external = { s.external with backing := (Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing ((row.effect (attemptState s i.bits)).writes.flatMap writeBytes)) } := by
  obtain ⟨ref, existsRef, _⟩ := m.user active
  have region := row.range
  rw [← atPC] at region
  have gate := m.gateAt active region.1 region.2.1
  have text := m.fetch active row.text
  have ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.bytes) s from atPC ▸ text)
    (refusalFree_ne_nil row.free) row.short
  obtain ⟨v, one, _, holds, mem⟩ := engineStep_of_stepExact s pid1 ref i existsRef
    (gate.ready region.2.2 i) (row.model _ _) (row.exactModel _ _) text
    (row.guard m active atPC i) (refusal_of_codeAt s row.bytes row.free encoded low)
  cases (Step.Result.next.inj (one.symm.trans run)).1
  exact ⟨holds, mem.trans (applyWrites_byteStores _ _)⟩

theorem gateStepExactBacking {h s i u es} (row : GateEffectSite)
    (m : Control.MachineControl h s) (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    (row.effect (attemptState s i.bits)).Holds s u ∧
      u.external = { s.external with backing := (Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing ((row.effect (attemptState s i.bits)).writes.flatMap writeBytes)) } := by
  obtain ⟨holds, ext⟩ := row.step m active atPC run
  refine ⟨holds, ?_⟩
  unfold pid1Stores at ext
  rw [atPC, row.placed] at ext
  simpa only [row.emits] using ext

/-! ### Computable checkers for zero-write and single-write effects -/

/-- True iff `e.writes` contains no memory writes (reduces by `rfl` on concrete effects). -/
def effectNoMemWrites (e : X86Proofs.Effect) : Bool :=
  !(e.writes.any fun w => match w.component with | .mem _ _ => true | _ => false)

/-- Extracts the unique `(addr, byteWidth)` if `ws` contains exactly one `.mem` write. -/
def singleMemWrite (ws : List Write) : Option (BitVec 64 × Nat) :=
  match ws.filterMap (fun w => match w with | @Write.mk n (.mem a) _ => some (a, n / 8) | _ => none) with
  | [p] => some p
  | _ => none

private theorem flatMap_writeBytes_nil_of_noMem {e : X86Proofs.Effect}
    (h : effectNoMemWrites e = true) : e.writes.flatMap writeBytes = [] := by
  simp only [effectNoMemWrites, Bool.not_eq_true', List.any_eq_false] at h
  rw [List.flatMap_eq_nil_iff]
  intro w hw
  rcases w with @⟨n, dst, val⟩
  cases dst with
  | mem addr => exact absurd (show true = true from rfl) (h ⟨.mem addr, val⟩ hw)
  | _ => rfl

private theorem mem_flatMap_writeBytes_of_single {ws : List Write} {base : BitVec 64} {width : Nat}
    (h : singleMemWrite ws = some (base, width)) {x : Nat × UInt8}
    (hx : x ∈ ws.flatMap writeBytes) :
    ∃ j < width, x.1 = (base + BitVec.ofNat 64 j).toNat := by
  obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hx
  rcases w with @⟨n, dst, val⟩
  cases dst with
  | mem addr =>
    have hfm : (addr, n / 8) ∈ ws.filterMap (fun w =>
        match w with | @Write.mk m (.mem a) _ => some (a, m / 8) | _ => none) :=
      List.mem_filterMap.mpr ⟨⟨.mem addr, val⟩, hw, rfl⟩
    unfold singleMemWrite at h
    split at h
    · rename_i p heq
      cases h
      rw [heq, List.mem_singleton] at hfm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfm
      unfold writeBytes at hxw
      obtain ⟨j, hj, hxj⟩ := List.mem_map.mp hxw
      exact ⟨j, List.mem_range.mp hj, congrArg Prod.fst hxj.symm⟩
    · cases h
  | _ => simp [writeBytes] at hxw

private theorem gateByte_of_singleMem {h s u} (m : Control.MachineControl h s)
    (active : Control.selected s) {ws : List Write} {base : BitVec 64} {width : Nat}
    (ext : u.external = { s.external with backing := (Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (ws.flatMap writeBytes)) })
    (hsingle : singleMemWrite ws = some (base, width))
    {a : Nat} (hnot : ¬ ∃ j < width, a = (base + BitVec.ofNat 64 j).toNat) :
    Control.gateByte u a = Control.gateByte s a := by
  apply gateByte_of_applyByteStores m active ext
  intro x hx heq
  obtain ⟨j, hj, hxj⟩ := mem_flatMap_writeBytes_of_single hsingle hx
  exact hnot ⟨j, hj, heq.symm.trans hxj⟩

/-! ### 1. Zero-write rows (`FastEffectSite` & `GateEffectSite`) -/

theorem writeSpec_fast_none (row : FastEffectSite)
    (hno : ∀ st, effectNoMemWrites (row.effect st) = true := by intro _; rfl) :
    WriteSpec row.pc .none := by
  intro h s w i u es inv active atPC run
  obtain ⟨_, ext⟩ := fastStepExactBacking row inv.endpoint.refined.machine active atPC run
  rw [flatMap_writeBytes_nil_of_noMem (hno _)] at ext
  refine ⟨fun a _ => by
    have : u.external = s.external := ext
    unfold Control.gateByte; rw [this],
    fun _ h => by cases h⟩

theorem writeSpec_gate_none (row : GateEffectSite)
    (hno : ∀ st, effectNoMemWrites (row.effect st) = true := by intro _; rfl) :
    WriteSpec row.pc .none := by
  intro h s w i u es inv active atPC run
  obtain ⟨_, ext⟩ := gateStepExactBacking row inv.endpoint.refined.machine active atPC run
  rw [flatMap_writeBytes_nil_of_noMem (hno _)] at ext
  refine ⟨fun a _ => by
    have : u.external = s.external := ext
    unfold Control.gateByte; rw [this],
    fun _ h => by cases h⟩

/-! ### 2. Constant-address stores (`gate_phase` fixed-RSP & RIP-relative) -/

theorem writeSpec_fast_phaseRsp (row : FastEffectSite) {disp addr : BitVec 64} {width : Nat}
    (hmem : ∀ st, singleMemWrite (row.effect st).writes = some (gpr64 st 4 + disp, width) := by intro _; rfl)
    (inPhase : (0x4011b1 ≤ row.pc.toNat ∧ row.pc.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ row.pc.toNat ∧ row.pc.toNat < 0x405e1f) := by decide)
    (hsum : (0x4479d0 : BitVec 64) + disp = addr := by decide) :
    WriteSpec row.pc (.const addr width) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := fastStepExactBacking row m active atPC run
  have hrsp : gpr64 (attemptState s i.bits) 4 = 0x4479d0 := by
    change s.regValue .rsp = 0x4479d0
    exact phaseRsp_eq m active atPC inPhase
  have hsingle : singleMemWrite (row.effect (attemptState s i.bits)).writes = some (addr, width) := by
    rw [hmem, hrsp, hsum]
  exact ⟨fun a hnot => gateByte_of_singleMem m active ext hsingle hnot, fun _ h => by cases h⟩

theorem writeSpec_gate_phaseRsp (row : GateEffectSite) {disp addr : BitVec 64} {width : Nat}
    (hmem : ∀ st, singleMemWrite (row.effect st).writes = some (gpr64 st 4 + disp, width) := by intro _; rfl)
    (inPhase : (0x4011b1 ≤ row.pc.toNat ∧ row.pc.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ row.pc.toNat ∧ row.pc.toNat < 0x405e1f) := by decide)
    (hsum : (0x4479d0 : BitVec 64) + disp = addr := by decide) :
    WriteSpec row.pc (.const addr width) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := gateStepExactBacking row m active atPC run
  have hrsp : gpr64 (attemptState s i.bits) 4 = 0x4479d0 := by
    change s.regValue .rsp = 0x4479d0
    exact phaseRsp_eq m active atPC inPhase
  have hsingle : singleMemWrite (row.effect (attemptState s i.bits)).writes = some (addr, width) := by
    rw [hmem, hrsp, hsum]
  exact ⟨fun a hnot => gateByte_of_singleMem m active ext hsingle hnot, fun _ h => by cases h⟩

theorem writeSpec_fast_const (row : FastEffectSite) {addr : BitVec 64} {width : Nat}
    (hmem : ∀ st, singleMemWrite (row.effect st).writes = some (addr, width)) :
    WriteSpec row.pc (.const addr width) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := fastStepExactBacking row m active atPC run
  exact ⟨fun a hnot => gateByte_of_singleMem m active ext (hmem _) hnot, fun _ h => by cases h⟩

theorem writeSpec_gate_const (row : GateEffectSite) {addr : BitVec 64} {width : Nat}
    (hmem : ∀ st, singleMemWrite (row.effect st).writes = some (addr, width)) :
    WriteSpec row.pc (.const addr width) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := gateStepExactBacking row m active atPC run
  exact ⟨fun a hnot => gateByte_of_singleMem m active ext (hmem _) hnot, fun _ h => by cases h⟩

theorem writeSpec_fast_rip (row : FastEffectSite) {e addr : BitVec 64} {width : Nat}
    (hmem : ∀ st, singleMemWrite (row.effect st).writes = some (e, width) := by intro _; rfl)
    (heq : e = addr := by decide +kernel) :
    WriteSpec row.pc (.const addr width) :=
  writeSpec_fast_const row (fun st => by rw [hmem st, heq])

theorem writeSpec_gate_rip (row : GateEffectSite) {e addr : BitVec 64} {width : Nat}
    (hmem : ∀ st, singleMemWrite (row.effect st).writes = some (e, width) := by intro _; rfl)
    (heq : e = addr := by decide +kernel) :
    WriteSpec row.pc (.const addr width) :=
  writeSpec_gate_const row (fun st => by rw [hmem st, heq])

/-! ### 3. `PUSH` rows -/

theorem writeSpec_gate_push (row : GateEffectSite)
    (hmem : ∀ st, singleMemWrite (row.effect st).writes = some (pushAddr st, 8) := by intro _; rfl) :
    WriteSpec row.pc .push := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := gateStepExactBacking row m active atPC run
  exact ⟨fun a hnot => gateByte_of_singleMem m active ext (hmem _) hnot, fun _ h => by cases h⟩

/-! ### 4. Register-plus-displacement stores (`.base r d` and `.sib r none 0 d`) -/

theorem writeSpec_fast_regDisp (row : FastEffectSite) {r : Fin 16} {disp : BitVec 64} {width : Nat}
    (hmem : ∀ st, singleMemWrite (row.effect st).writes = some (gpr64 st r + disp, width) := by intro _; rfl) :
    WriteSpec row.pc (.regDisp r disp width) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := fastStepExactBacking row m active atPC run
  exact ⟨fun a hnot => gateByte_of_singleMem m active ext (hmem _) hnot, fun _ h => by cases h⟩

theorem writeSpec_gate_regDisp (row : GateEffectSite) {r : Fin 16} {disp : BitVec 64} {width : Nat}
    (hmem : ∀ st, singleMemWrite (row.effect st).writes = some (gpr64 st r + disp, width) := by intro _; rfl) :
    WriteSpec row.pc (.regDisp r disp width) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := gateStepExactBacking row m active atPC run
  exact ⟨fun a hnot => gateByte_of_singleMem m active ext (hmem _) hnot, fun _ h => by cases h⟩

/-! ### 5. Base-plus-scaled-index-plus-displacement stores (`.sib b (some idx) sc d`) -/

theorem writeSpec_fast_regIdx (row : FastEffectSite) {b idx : Fin 16} {sc : Nat}
    {disp : BitVec 64} {width : Nat}
    (hmem : ∀ st, singleMemWrite (row.effect st).writes =
      some (gpr64 st b + (gpr64 st idx <<< sc) + disp, width) := by intro _; rfl) :
    WriteSpec row.pc (.regIdx b idx sc disp width) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := fastStepExactBacking row m active atPC run
  exact ⟨fun a hnot => gateByte_of_singleMem m active ext (hmem _) hnot, fun _ h => by cases h⟩

theorem writeSpec_gate_regIdx (row : GateEffectSite) {b idx : Fin 16} {sc : Nat}
    {disp : BitVec 64} {width : Nat}
    (hmem : ∀ st, singleMemWrite (row.effect st).writes =
      some (gpr64 st b + (gpr64 st idx <<< sc) + disp, width) := by intro _; rfl) :
    WriteSpec row.pc (.regIdx b idx sc disp width) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := gateStepExactBacking row m active atPC run
  exact ⟨fun a hnot => gateByte_of_singleMem m active ext (hmem _) hnot, fun _ h => by cases h⟩

/-! ### 6. Relative JMP/Jcc, RET, SYSCALL, and CALL (direct / RIP / `call *%r12`) -/

theorem writeSpec_of_jump {pc : BitVec 64}
    (hjump : (jumpAt pc.toNat).isSome = true := by decide +kernel)
    (lo : 0x400000 ≤ pc.toNat := by decide) (hi : pc.toNat < 0x407000 := by decide) :
    WriteSpec pc .none := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hjump
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  have hlo : 0x400000 ≤ s.RIP.toNat := atPC ▸ lo
  have hhi : s.RIP.toNat < 0x407000 := atPC ▸ hi
  have hchk := jump_checked hlo hhi (atPC ▸ hf)
  obtain ⟨bytes, chunk, bounds, place, single, free, short, target, _, _⟩ :=
    of_decide_eq_true (show decide _ = true from hchk)
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active hlo hhi).ready single i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections)
    (s := Img.textSection) (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨fetched, low⟩ := codeAt_of_codeIn code (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s f.bytes free fetched low
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have hext : u.external = s.external := by
    have one {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect}
        (model : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
        (exactModel : StepExactAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
        (guard : pre (attemptState s i.bits)) (empty : (eff (attemptState s i.bits)).writes = []) :
        u.external = s.external := by
      obtain ⟨_, ran, _, _, mem⟩ := engineStep_of_stepExact s pid1 ref i user ready model exactModel
        code guard allowed
      cases (Step.Result.next.inj (ran.symm.trans run)).1
      simpa only [empty, applyWrites, List.foldl_nil] using mem
    cases f with
    | jmp8 d => exact one (jmp_rel8_effect_step_data s.RIP d target) (jmp_rel8_effect_exact_data s.RIP d target) rfl rfl
    | jmp32 d => exact one (jmp_rel32_effect_step_data s.RIP d target) (jmp_rel32_effect_exact_data s.RIP d target) rfl rfl
    | jcc8 cc d => exact one (jcc_rel8_effect_step s.RIP cc d) (jcc_rel8_effect_exact s.RIP cc d) ⟨rfl, fun _ => target⟩ rfl
    | jcc32 cc d => exact one (jcc_rel32_effect_step s.RIP cc d) (jcc_rel32_effect_exact s.RIP cc d) ⟨rfl, fun _ => target⟩ rfl
  exact ⟨fun a _ => by unfold Control.gateByte; rw [hext], fun _ h => by cases h⟩

theorem writeSpec_of_ret {pc : BitVec 64}
    (lo : 0x400000 ≤ pc.toNat := by decide) (hi : pc.toNat < 0x407000 := by decide)
    (opcode : Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) = 0xc3 := by decide +kernel) :
    WriteSpec pc .none := by
  intro h s w i u es inv active atPC run
  obtain ⟨_, _, _, _, hext⟩ := gate_ret_execution inv.endpoint.refined.machine active
    (atPC ▸ lo) (atPC ▸ hi) (atPC ▸ opcode) run
  exact ⟨fun a _ => by unfold Control.gateByte; rw [hext], fun _ h => by cases h⟩

private theorem user_phase_of_isUser {p : Task.Phase} (h : p.isUser = true) : p = .user := by
  cases p <;> first | rfl | contradiction

theorem writeSpec_of_syscall {pc : BitVec 64} (placed : pc ∈ syscallPCs := by decide) :
    WriteSpec pc .none := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  have hplaced : s.RIP ∈ syscallPCs := atPC ▸ placed
  let check (n : Nat) := let off := n - 0x400000
    decide (chunkedRead Img.textSection.bytes off 2 = [0x0f, 0x05] ∧ off + 2 ≤ Img.textSection.bytes.size ∧
      Img.textSection.address + BitVec.ofNat 64 off = BitVec.ofNat 64 n ∧
      0x400000 ≤ n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString)
  have checked : (syscallPCs.map BitVec.toNat).all check = true := by decide +kernel
  have ⟨bytes, bounds, base, lo, hi, single⟩ := of_decide_eq_true
    (show decide _ = true from List.all_eq_true.mp checked _ (List.mem_map.mpr ⟨_, hplaced, rfl⟩))
  have text := Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ 2 bytes (by decide) bounds (by simpa using base)
  obtain ⟨ref, _, _⟩ := m.user active
  obtain ⟨encoded, bound⟩ := codeAt_of_codeIn (m.fetch active text) (by decide) (by decide)
  have setup := m.syscall active
  have hlookup : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have ran := Syscall.engineStep_syscall s pid1 ref.task i active.1 hlookup
    (user_phase_of_isUser ref.user) ref.spacePresent ((m.gateAt active lo hi).ready single i)
    setup.lstar setup.sce encoded bound
  cases (Step.Result.next.inj (ran.symm.trans run)).1
  refine ⟨fun a _ => ?_, fun _ h => by cases h⟩
  unfold Control.gateByte
  have htask : (Syscall.pending s pid1 ref.task i.bits).external.task? pid1 =
      some { ref.task with phase := .syscall (Syscall.entryOf (attemptState s i.bits)) } := by
    simp [Syscall.pending, Syscall.entryOf, task?_setTask]
  rw [htask, hlookup]
  rfl

theorem writeSpec_of_call {pc : BitVec 64} {len : Nat}
    (hlen : gateCallLength pc.toNat = some len := by decide +kernel) :
    WriteSpec pc (.call len) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨row, _, ip, hrowLen⟩ := gateCallSite_of_length (atPC ▸ hlen)
  obtain ⟨holds, mem⟩ := row.effect m active ip run
  have ext : u.external = { s.external with backing := (Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing ((callEffect (row.form.target row.pc) (BitVec.add row.pc (BitVec.ofNat 64 row.form.length)) (attemptState s i.bits)).writes.flatMap writeBytes)) } :=
    mem.trans (applyWrites_byteStores _ _)
  have hsingle : singleMemWrite (callEffect (row.form.target row.pc)
      (BitVec.add row.pc (BitVec.ofNat 64 row.form.length))
      (attemptState s i.bits)).writes = some (pushAddr s, 8) := rfl
  refine ⟨fun a hnot => gateByte_of_singleMem m active ext hsingle hnot, ?_⟩
  intro len' hEq hlo hhi
  cases hEq
  have hkeep : u.external = { s.external with backing := u.external.backing } := by rw [ext]
  have hword : memLoad u.external (pushAddr s) 64 = BitVec.add (n := 64) s.RIP (BitVec.ofNat 64 len) := by
    have hw : memLoad u.external (pushAddr s) 64 = BitVec.add row.pc (BitVec.ofNat 64 row.form.length) :=
      holds.writes.2
    rw [← ip, hrowLen] at hw
    exact hw
  exact pushed_slot_saved (i := i) (n := len) m active hkeep hword hlo hhi

/-! ### 7. Repeated string instructions (`REP STOSB/STOSQ/MOVSB/MOVSQ`) -/

private theorem writeSpec_of_rep_common {pc : BitVec 64} {bytes : List UInt8} {width : Nat}
    {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect} {repFlag : KernelState → Bool}
    (hlo : 0x400000 ≤ pc.toNat) (hhi : pc.toNat < 0x407000)
    (hcode : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (hfree : refusalFree bytes = true) (hshort : bytes.length < 2^32)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs, pre (attemptState s i.bits))
    (hmodel : ∀ i : StepInputs, StepEffectRepAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff repFlag)
    (hexact : ∀ i : StepInputs, StepExactRepAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (hwrites : ∀ st, (st.regValue .rcx = 0 ∧ effectNoMemWrites (eff st) = true) ∨
      (st.regValue .rcx ≠ 0 ∧ singleMemWrite (eff st).writes = some (st.regValue .rdi, width))) :
    WriteSpec pc (.rep width) := by
  intro h s w i u es inv active atPC run
  have m := inv.endpoint.refined.machine
  obtain ⟨ref, live, _⟩ := m.user active
  have gate := m.gateAt active (atPC ▸ hlo) (atPC ▸ hhi)
  have fetch := m.fetch active hcode
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from atPC ▸ fetch)
    (refusalFree_ne_nil hfree) hshort
  have free := refusal_of_codeAt s bytes hfree encoded low
  obtain ⟨v, ran, _, _, _, ext⟩ := engineStep_of_stepEffectRep s pid1 ref i live (gate.mid i)
    (hmodel i) (hexact i) fetch (hpre gate atPC i) free
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans run)
  have ext' : v.external = { s.external with backing := (Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing ((eff (attemptState s i.bits)).writes.flatMap writeBytes)) } :=
    ext.trans (applyWrites_byteStores _ _)
  refine ⟨fun a hnot => ?_, fun _ h => by cases h⟩
  rcases hwrites (attemptState s i.bits) with ⟨_, hno⟩ | ⟨hrcx, hsingle⟩
  · rw [flatMap_writeBytes_nil_of_noMem hno] at ext'
    have : v.external = s.external := ext'
    unfold Control.gateByte; rw [this]
  · exact gateByte_of_singleMem m active ext' hsingle (fun hmem => hnot ⟨hrcx, hmem⟩)

theorem writeSpec_of_rep_stosb (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0xaa], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepStosStepPre pc 1) (attemptState s i.bits)) :
    WriteSpec pc (.rep 1) :=
  writeSpec_of_rep_common hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepStosStepPre pc 1)
      (fun hs => StepEffectRep.repStosStep (rep_stosb_zero_effect_step_data pc)
        (rep_stosb_iter_effect_step_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepStosStepPre pc 1)
      (fun hs => StepExactRep.repStosStep (rep_stosb_zero_effect_exact_data pc)
        (rep_stosb_iter_effect_exact_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by
      unfold repStosStepEffect
      split
      · rename_i hz; exact .inl ⟨hz, rfl⟩
      · rename_i hnz; exact .inr ⟨hnz, by unfold repStosIterEffect; split <;> rfl⟩)

theorem writeSpec_of_rep_stosq (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0x48, 0xab], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepStosStepPre pc 8) (attemptState s i.bits)) :
    WriteSpec pc (.rep 8) :=
  writeSpec_of_rep_common hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepStosStepPre pc 8)
      (fun hs => StepEffectRep.repStosStep (rep_stosq_zero_effect_step_data pc 0x48 (by decide))
        (rep_stosq_iter_effect_step_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepStosStepPre pc 8)
      (fun hs => StepExactRep.repStosStep (rep_stosq_zero_effect_exact_data pc 0x48 (by decide))
        (rep_stosq_iter_effect_exact_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by
      unfold repStosStepEffect
      split
      · rename_i hz; exact .inl ⟨hz, rfl⟩
      · rename_i hnz; exact .inr ⟨hnz, by unfold repStosIterEffect; split <;> rfl⟩)

theorem writeSpec_of_rep_movsb (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0xa4], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepMovsStepPre pc 1) (attemptState s i.bits)) :
    WriteSpec pc (.rep 1) :=
  writeSpec_of_rep_common hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepMovsStepPre pc 1)
      (fun hs => StepEffectRep.repMovsStep (rep_movsb_zero_effect_step_data pc)
        (rep_movsb_iter_effect_step_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepMovsStepPre pc 1)
      (fun hs => StepExactRep.repMovsStep (rep_movsb_zero_effect_exact_data pc)
        (rep_movsb_iter_effect_exact_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by
      unfold repMovsStepEffect
      split
      · rename_i hz; exact .inl ⟨hz, rfl⟩
      · rename_i hnz; exact .inr ⟨hnz, by unfold repMovsIterEffect; split <;> rfl⟩)

theorem writeSpec_of_rep_movsq (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0x48, 0xa5], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepMovsStepPre pc 8) (attemptState s i.bits)) :
    WriteSpec pc (.rep 8) :=
  writeSpec_of_rep_common hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepMovsStepPre pc 8)
      (fun hs => StepEffectRep.repMovsStep (rep_movsq_zero_effect_step_data pc 0x48 (by decide))
        (rep_movsq_iter_effect_step_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepMovsStepPre pc 8)
      (fun hs => StepExactRep.repMovsStep (rep_movsq_zero_effect_exact_data pc 0x48 (by decide))
        (rep_movsq_iter_effect_exact_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by
      unfold repMovsStepEffect
      split
      · rename_i hz; exact .inl ⟨hz, rfl⟩
      · rename_i hnz; exact .inr ⟨hnz, by unfold repMovsIterEffect; split <;> rfl⟩)

theorem writeRegion_nil : WriteRegion [] :=
  fun _ h => by cases h

theorem writeRegion_cons {pc : BitVec 64} {wk : WriteKind} {rest : List (BitVec 64 × WriteKind)}
    (hd : WriteSpec pc wk) (tl : WriteRegion rest) : WriteRegion ((pc, wk) :: rest) := by
  intro p hp
  cases hp with
  | head => exact hd
  | tail _ h => exact tl p h

theorem writeRegion_flatten_nil : WriteRegion ([] : List (List (BitVec 64 × WriteKind))).flatten :=
  writeRegion_nil

theorem writeRegion_flatten_cons {r : List (BitVec 64 × WriteKind)}
    {rs : List (List (BitVec 64 × WriteKind))}
    (hr : WriteRegion r) (hrs : WriteRegion rs.flatten) : WriteRegion (r :: rs).flatten := by
  intro p hp
  rw [List.flatten_cons, List.mem_append] at hp
  rcases hp with h | h
  · exact hr p h
  · exact hrs p h

end ProvableZdr.Gate.Proof.WriteCensus

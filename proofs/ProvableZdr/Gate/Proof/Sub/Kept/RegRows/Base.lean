import ProvableZdr.Gate.Proof.Sub.Kept.Static
import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival

/-! # Register rows of the "kept since" engine: generic lemmas

`RegSpec pc assigned` (in `Static.lean`) says that PID 1's own instruction at `pc` keeps every
register outside `assigned`. This file proves it once per kind of census row:

* an effect row (`GateEffectSite`, `FastEffectSite`), when every register the row's effect writes
  is listed (`effectWithin`, checked by `rfl` on the concrete effect);
* a relative JMP or Jcc, which writes no register;
* a measured CALL, which writes `rsp` only;
* a RET, which writes `rsp` only;
* a REP string instruction, which writes `rcx`, `rsi`, `rdi` only.

The per-PC rows (`RegRows/R*.lean`) apply these to the census rows of `Census/Rows/F*.lean`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM CallSetup Census

namespace Sub.Kept

/-! ### Registers written by an effect -/

/-- A write that assigns a general-purpose register assigns one of `assigned`. -/
def writeWithin (assigned : List Syntax.Reg) (w : X86Proofs.Write) : Bool :=
  match w.component with
  | .reg r => assigned.any (fun a => a.fin.val == r.toNat)
  | _ => true

/-- Every register the effect writes is listed. Reduces by `rfl` on the concrete census effects,
whose write lists do not depend on the state. -/
def effectWithin (assigned : List Syntax.Reg) (e : X86Proofs.Effect) : Bool :=
  e.writes.all (writeWithin assigned)

/-- The register with number `n`. -/
def regOfNum : Nat → Option Syntax.Reg
  | 0 => some .rax | 1 => some .rcx | 2 => some .rdx | 3 => some .rbx
  | 4 => some .rsp | 5 => some .rbp | 6 => some .rsi | 7 => some .rdi
  | 8 => some .r8 | 9 => some .r9 | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _ => none

theorem regOfNum_fin (r : Syntax.Reg) : regOfNum r.fin.val = some r := by
  cases r <;> rfl

theorem reg_eq_of_fin {a b : Syntax.Reg} (h : a.fin.val = b.fin.val) : a = b :=
  Option.some.inj ((regOfNum_fin a).symm.trans (h ▸ regOfNum_fin b))

theorem not_mem_components_of_within {assigned : List Syntax.Reg} {e : X86Proofs.Effect}
    (h : effectWithin assigned e = true) {reg : Syntax.Reg} (hreg : reg ∉ assigned) :
    Component.reg (BitVec.ofNat 5 reg.fin.val) ∉ e.components := by
  unfold Effect.components
  intro hm
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (⟨w, hw, heq⟩ | hfl) | hrip
  · have hw' := List.all_eq_true.mp h w hw
    unfold writeWithin at hw'
    rw [heq] at hw'
    obtain ⟨a, ha, hEq⟩ := List.any_eq_true.mp hw'
    have hval : a.fin.val = reg.fin.val := by
      have h1 := beq_iff_eq.mp hEq
      have h2 : (BitVec.ofNat 5 reg.fin.val).toNat = reg.fin.val := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := reg.fin.isLt; omega)
      omega
    exact hreg (reg_eq_of_fin hval ▸ ha)
  · cases hf : e.flags <;> simp [hf] at hfl
  · cases hrip

/-- A register outside the effect's writes keeps its value. -/
theorem regValue_of_holds {s u : KernelState} {e : X86Proofs.Effect} (holds : e.Holds s u)
    {assigned : List Syntax.Reg} (h : effectWithin assigned e = true) (reg : Syntax.Reg)
    (hreg : reg ∉ assigned) : u.regValue reg = s.regValue reg := by
  have agree := holds.agrees.agree _ (not_mem_components_of_within h hreg) rfl
  cases reg <;> exact agree

/-- Equal register files have equal registers. -/
theorem regValue_of_gpr {s u : KernelState} (h : u.GPR = s.GPR) (reg : Syntax.Reg) :
    u.regValue reg = s.regValue reg := by
  unfold X86.State.regValue
  simp only [h]

/-! ### Effect rows -/

theorem regSpec_gate (row : GateEffectSite) {pc : Nat} (assigned : List Syntax.Reg)
    (hpc : row.pc.toNat = pc := by decide)
    (hw : ∀ st, effectWithin assigned (row.effect st) = true := by intro _; rfl) :
    RegSpec pc assigned := by
  intro h s w i u es inv active atPC run reg hreg
  have ip : s.RIP = row.pc := BitVec.eq_of_toNat_eq (atPC.trans hpc.symm)
  obtain ⟨holds, _⟩ := row.step inv.endpoint.refined.machine active ip run
  exact regValue_of_holds holds (hw _) reg hreg

theorem regSpec_fast (row : FastEffectSite) {pc : Nat} (assigned : List Syntax.Reg)
    (hpc : row.pc.toNat = pc := by decide)
    (hw : ∀ st, effectWithin assigned (row.effect st) = true := by intro _; rfl) :
    RegSpec pc assigned := by
  intro h s w i u es inv active atPC run reg hreg
  have ip : s.RIP = row.pc := BitVec.eq_of_toNat_eq (atPC.trans hpc.symm)
  obtain ⟨holds, _⟩ := row.step inv.endpoint.refined.machine active ip run
  exact regValue_of_holds holds (hw _) reg hreg

/-! ### Relative JMP and Jcc -/

theorem regSpec_jump {pc : Nat} {assigned : List Syntax.Reg}
    (hjump : (jumpAt pc).isSome = true := by decide +kernel)
    (lo : 0x400000 ≤ pc := by decide) (hi : pc < 0x407000 := by decide) :
    RegSpec pc assigned := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hjump
  intro h s w i u es inv active atPC run reg _
  have hlo : 0x400000 ≤ s.RIP.toNat := atPC ▸ lo
  have hhi : s.RIP.toNat < 0x407000 := atPC ▸ hi
  obtain ⟨_, gpr, _⟩ := JumpForm.step f inv.endpoint.refined.machine active hlo hhi
    (jump_checked hlo hhi (atPC ▸ hf)) run
  exact regValue_of_gpr gpr reg

/-! ### Measured CALLs -/

theorem regSpec_call {pc : Nat}
    (hlen : (gateCallLength pc).isSome = true := by decide +kernel) :
    RegSpec pc [.rsp] := by
  obtain ⟨len, hlen⟩ := Option.isSome_iff_exists.mp hlen
  intro h s w i u es inv active atPC run reg hreg
  obtain ⟨row, _, ip, _⟩ := gateCallSite_of_length (pc := s.RIP) (n := len) (atPC ▸ hlen)
  have hne : BitVec.ofNat 5 reg.fin.val ≠ 4 := by
    cases reg <;> first | decide | exact absurd List.mem_cons_self hreg
  have agree := GateCallSite.register row inv.endpoint.refined.machine active ip run _ hne
  cases reg <;> exact agree

/-! ### RET -/

theorem regSpec_ret {pc : Nat}
    (lo : 0x400000 ≤ pc := by decide) (hi : pc < 0x407000 := by decide)
    (opcode : Qemu.image.byte (0x23000 + (pc - 0x400000)) = 0xc3 := by decide +kernel) :
    RegSpec pc [.rsp] := by
  intro h s w i u es inv active atPC run reg hreg
  have m := inv.endpoint.refined.machine
  have hlo : 0x400000 ≤ s.RIP.toNat := atPC ▸ lo
  have hhi : s.RIP.toNat < 0x407000 := atPC ▸ hi
  have hop : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := atPC ▸ opcode
  have gate := m.gateAt active hlo hhi
  obtain ⟨loc, located, _⟩ := gate.location
  have measured : ReleasePC.reached s.RIP.toNat = true := by
    cases ok : ReleasePC.reached s.RIP.toNat with
    | true => rfl
    | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at located
  have site := measured_ret_in_table hlo hhi measured hop
  obtain ⟨r, mem, rpc⟩ := List.mem_map.mp site
  have hchk : (retGuardRows.map (fun r => r.pc.toNat)).all (fun n =>
      let off := n - 0x400000
      decide (chunkedRead Img.textSection.bytes off 1 = [0xc3] ∧ off + 1 ≤ Img.textSection.bytes.size ∧
        Img.textSection.address + BitVec.ofNat 64 off = BitVec.ofNat 64 n ∧ n ∉ ReleasePC.repeatString)) = true := by
    decide +kernel
  have checked := List.all_eq_true.mp hchk _ (List.mem_map.mpr ⟨r, mem, congrArg BitVec.toNat rpc⟩)
  simp only [BitVec.ofNat_toNat, decide_eq_true_eq] at checked
  obtain ⟨bytes, bounds, place, single⟩ := checked
  have pre := r.pre gate rpc.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have fetch := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections)
    (s := Img.textSection) (by simp [Img.sections]) _ 1 bytes (by decide) bounds place)
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  obtain ⟨v, step, _, holds, _⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready single i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _)
    fetch pre (refusal_of_codeAt s [0xc3] (by decide) code low)
  cases (Step.Result.next.inj (step.symm.trans run)).1
  exact regValue_of_holds holds (assigned := [.rsp]) rfl reg hreg

/-! ### REP string instructions -/

theorem regSpec_rep_common {pc : BitVec 64} {bytes : List UInt8}
    {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect} {repFlag : KernelState → Bool}
    (hlo : 0x400000 ≤ pc.toNat) (hhi : pc.toNat < 0x407000)
    (hcode : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (hfree : refusalFree bytes = true) (hshort : bytes.length < 2^32)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs, pre (attemptState s i.bits))
    (hmodel : ∀ i : StepInputs, StepEffectRepAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff repFlag)
    (hexact : ∀ i : StepInputs, StepExactRepAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (hw : ∀ st, effectWithin [.rcx, .rsi, .rdi] (eff st) = true) :
    RegSpec pc.toNat [.rcx, .rsi, .rdi] := by
  intro h s w i u es inv active atPC run reg hreg
  have ip : s.RIP = pc := BitVec.eq_of_toNat_eq atPC
  have m := inv.endpoint.refined.machine
  obtain ⟨ref, live, _⟩ := m.user active
  have gate := m.gateAt active (ip ▸ hlo) (ip ▸ hhi)
  have fetch := m.fetch active hcode
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from ip ▸ fetch)
    (refusalFree_ne_nil hfree) hshort
  have free := refusal_of_codeAt s bytes hfree encoded low
  obtain ⟨v, ran, _, _, holds, _⟩ := engineStep_of_stepEffectRep s pid1 ref i live (gate.mid i)
    (hmodel i) (hexact i) fetch (hpre gate ip i) free
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans run)
  exact regValue_of_holds holds (hw _) reg hreg

theorem regSpec_rep_stosb (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0xaa], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepStosStepPre pc 1) (attemptState s i.bits)) :
    RegSpec pc.toNat [.rcx, .rsi, .rdi] :=
  regSpec_rep_common hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepStosStepPre pc 1)
      (fun hs => StepEffectRep.repStosStep (rep_stosb_zero_effect_step_data pc)
        (rep_stosb_iter_effect_step_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepStosStepPre pc 1)
      (fun hs => StepExactRep.repStosStep (rep_stosb_zero_effect_exact_data pc)
        (rep_stosb_iter_effect_exact_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by unfold repStosStepEffect; split <;> rfl)

theorem regSpec_rep_stosq (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0x48, 0xab], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepStosStepPre pc 8) (attemptState s i.bits)) :
    RegSpec pc.toNat [.rcx, .rsi, .rdi] :=
  regSpec_rep_common hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepStosStepPre pc 8)
      (fun hs => StepEffectRep.repStosStep (rep_stosq_zero_effect_step_data pc 0x48 (by decide))
        (rep_stosq_iter_effect_step_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepStosStepPre pc 8)
      (fun hs => StepExactRep.repStosStep (rep_stosq_zero_effect_exact_data pc 0x48 (by decide))
        (rep_stosq_iter_effect_exact_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by unfold repStosStepEffect; split <;> rfl)

theorem regSpec_rep_movsb (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0xa4], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepMovsStepPre pc 1) (attemptState s i.bits)) :
    RegSpec pc.toNat [.rcx, .rsi, .rdi] :=
  regSpec_rep_common hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepMovsStepPre pc 1)
      (fun hs => StepEffectRep.repMovsStep (rep_movsb_zero_effect_step_data pc)
        (rep_movsb_iter_effect_step_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepMovsStepPre pc 1)
      (fun hs => StepExactRep.repMovsStep (rep_movsb_zero_effect_exact_data pc)
        (rep_movsb_iter_effect_exact_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by unfold repMovsStepEffect; split <;> rfl)

theorem regSpec_rep_movsq (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0x48, 0xa5], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepMovsStepPre pc 8) (attemptState s i.bits)) :
    RegSpec pc.toNat [.rcx, .rsi, .rdi] :=
  regSpec_rep_common hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepMovsStepPre pc 8)
      (fun hs => StepEffectRep.repMovsStep (rep_movsq_zero_effect_step_data pc 0x48 (by decide))
        (rep_movsq_iter_effect_step_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepMovsStepPre pc 8)
      (fun hs => StepExactRep.repMovsStep (rep_movsq_zero_effect_exact_data pc 0x48 (by decide))
        (rep_movsq_iter_effect_exact_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun st => by unfold repMovsStepEffect; split <;> rfl)

/-! ### Regions -/

/-- Every row of the list is proved. -/
def RegRegion (rows : List (Nat × List Syntax.Reg)) : Prop := ∀ p ∈ rows, RegSpec p.1 p.2

theorem regRegion_nil : RegRegion [] := fun _ h => by cases h

theorem regRegion_cons {pc : Nat} {assigned : List Syntax.Reg} {rest : List (Nat × List Syntax.Reg)}
    (hd : RegSpec pc assigned) (tl : RegRegion rest) : RegRegion ((pc, assigned) :: rest) := by
  intro p hp
  cases hp with
  | head => exact hd
  | tail _ h => exact tl p h

theorem regRegion_append {r rs : List (Nat × List Syntax.Reg)}
    (hr : RegRegion r) (hrs : RegRegion rs) : RegRegion (r ++ rs) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hr p h
  · exact hrs p h

end Sub.Kept
end ProvableZdr.Gate.Proof

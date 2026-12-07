import ProvableZdr.Gate.Census.All
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import Lean

/-! Instruction progress for the measured gate text. The census's `StepSpec`
describes an accepted successor. Here the same instruction models produce one. -/

namespace ProvableZdr.Gate.Proof.Census.Progress
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Machine X86.Helpers X86.UserProcess
open X86Proofs X86Proofs.Lift X86Proofs.VM CallSetup

private def At (pc : BitVec 64) : Prop :=
  ∀ (h : List Edge) (s : KernelState), Control.MachineControl h s → Control.selected s → s.RIP = pc →
    ∀ i, ∃ u, Engine.step P s (.run i) = .next u []

private theorem fast (row : FastEffectSite) : At row.pc := by
  intro h s m active pc i
  obtain ⟨ref, found, _⟩ := m.user active
  have range := row.range
  rw [← pc] at range
  have ready := (m.gateAt active range.1 range.2.1).ready range.2.2 i
  have text := m.fetch active row.text
  obtain ⟨bytes, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.bytes) s from pc ▸ text)
    (refusalFree_ne_nil row.free) row.short
  obtain ⟨u, ran, _⟩ := engineStep_of_stepEffect s pid1 ref i found ready (row.model _ _)
    text (row.guard m active pc i) (refusal_of_codeAt s row.bytes row.free bytes low)
  exact ⟨u, ran⟩

private theorem effect (row : GateEffectSite) : At row.pc := by
  refine fast ⟨row.pc, row.bytes, row.effect, row.pre, row.text, row.short, row.free,
    row.range, ?_, row.model, row.exactModel⟩
  intro h s m active pc i
  have range := row.range
  rw [← pc] at range
  have guard := (m.gateAt active range.1 range.2.1).pre (pc.symm ▸ row.placed) i
  rw [pc] at guard
  exact row.guard _ guard

private theorem call (pc : BitVec 64) (len : Nat) (measured : gateCallLength pc.toNat = some len) :
    At pc := by
  obtain ⟨row, _, rfl, _⟩ := gateCallSite_of_length measured
  have models := (privconst% ProvableZdr.Gate.Contracts.CallSetup.CallForm
    ProvableZdr.Gate.Proof.CallSetup.models) row.form row.pc
  refine fast ⟨row.pc, row.form.encoding, _, _, row.encoded, ?_, row.accepted, row.control,
    ?_, (fun t pf => (models { tsc := t, pageFaultPresent := pf } row.valid).1),
    (fun t pf => (models { tsc := t, pageFaultPresent := pf } row.valid).2)⟩
  · cases row.form with
    | relative d => simp [CallForm.encoding, encodeCallRel32, immBytes]
    | throughRip d => change 6 < 2^32; decide
    | throughR12 => decide
  · intro h s m active pc i
    exact row.pre (m.gateAt active (pc ▸ row.control.1) (pc ▸ row.control.2.1)) pc i

private theorem jump (pc : BitVec 64) (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000)
    (decoded : (jumpAt pc.toNat).isSome = true) : At pc := by
  obtain ⟨f, form⟩ := Option.isSome_iff_exists.mp decoded
  intro h s m active atPC i
  subst pc
  have checked := jump_checked lo hi form
  obtain ⟨bytes, chunk, bounds, place, single, free, short, target, _, _⟩ :=
    of_decide_eq_true (show decide _ = true from checked)
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active lo hi).ready single i
  have code := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ _ bytes chunk bounds place)
  obtain ⟨fetched, low⟩ := codeAt_of_codeIn code (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s f.bytes free fetched low
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have one {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect}
      (model : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange s.RIP f.bytes) eff)
      (guard : pre (attemptState s i.bits)) : ∃ u, Engine.step P s (.run i) = .next u [] := by
    obtain ⟨u, ran, _⟩ := engineStep_of_stepEffect s pid1 ref i user ready model code guard allowed
    exact ⟨u, ran⟩
  cases f with
  | jmp8 d => exact one (jmp_rel8_effect_step_data s.RIP d target) rfl
  | jmp32 d => exact one (jmp_rel32_effect_step_data s.RIP d target) rfl
  | jcc8 cc d => exact one (jcc_rel8_effect_step s.RIP cc d) ⟨rfl, fun _ => target⟩
  | jcc32 cc d => exact one (jcc_rel32_effect_step s.RIP cc d) ⟨rfl, fun _ => target⟩

private theorem ret (pc : BitVec 64) (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000)
    (measured : ReleasePC.reached pc.toNat = true)
    (opcode : Qemu.image.byte (0x23000 + (pc.toNat-0x400000)) = 0xc3) : At pc := by
  intro h s m active atPC i
  subst pc
  obtain ⟨r, mem, rPC⟩ := List.mem_map.mp (measured_ret_in_table lo hi measured opcode)
  have checked := List.all_eq_true.mp (privconst% ProvableZdr.Gate.Contracts.CallSetup.RetStep
    ProvableZdr.Gate.Proof.CallSetup.fetched) _ (List.mem_map.mpr ⟨r, mem, congrArg BitVec.toNat rPC⟩)
  let off := s.RIP.toNat - 0x400000
  change decide (chunkedRead Img.textSection.bytes off 1 = [0xc3] ∧
    off + 1 ≤ Img.textSection.bytes.size ∧ Img.textSection.address + BitVec.ofNat 64 off =
    BitVec.ofNat 64 s.RIP.toNat ∧ s.RIP.toNat ∉ ReleasePC.repeatString ∧ _) = true at checked
  obtain ⟨bytes, bounds, place, single, _⟩ := of_decide_eq_true checked
  rw [BitVec.ofNat_toNat] at place
  obtain ⟨ref, found, _⟩ := m.user active
  have gate := m.gateAt active lo hi
  have text := m.fetch active (Lift.codeRange_sub_section (sections := Img.sections)
    (s := Img.textSection) (by simp [Img.sections]) _ 1 bytes (by decide) bounds place)
  obtain ⟨code, low⟩ := codeAt_of_codeIn text (by decide) (by decide)
  obtain ⟨u, ran, _⟩ := engineStep_of_stepEffect s pid1 ref i found (gate.ready single i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _) text (r.pre gate rPC.symm i)
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  exact ⟨u, ran⟩

private theorem syscall (site : SyscallSites.Site) : At (BitVec.ofNat 64 site.row.syscall) := by
  intro h s m active atPC i
  obtain ⟨u, _, _, ran, _⟩ := SyscallSites.pending_entry site m active atPC i
  exact ⟨u, ran⟩

private theorem indexed (j : GateJumpTable) : At j.pc := by
  let row := (privconst% ProvableZdr.Gate.Contracts.CallSetup.IndexedArrival
    ProvableZdr.Gate.Proof.CallSetup.GateJumpTable.site) j
  have same : row.pc = j.pc := by cases j <;> rfl
  exact same ▸ effect row

private theorem rep {pc : BitVec 64} {bytes : List UInt8}
    {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect} {flag : KernelState → Bool}
    (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (free : refusalFree bytes = true) (short : bytes.length < 2^32)
    (precondition : ∀ {s}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      pre (attemptState s i.bits))
    (model : ∀ i : StepInputs, StepEffectRepAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff flag)
    (exactModel : ∀ i : StepInputs, StepExactRepAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff) :
    At pc := by
  intro h s m active atPC i
  obtain ⟨ref, found, _⟩ := m.user active
  have gate := m.gateAt active (atPC ▸ lo) (atPC ▸ hi)
  have code := m.fetch active text
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from atPC ▸ code)
    (refusalFree_ne_nil free) short
  obtain ⟨u, ran, _⟩ := engineStep_of_stepEffectRep s pid1 ref i found (gate.mid i)
    (model i) (exactModel i) code (precondition gate atPC i) (refusal_of_codeAt s bytes free encoded low)
  exact ⟨u, ran⟩

private theorem stosb (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0xaa], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepStosStepPre pc 1) (attemptState s i.bits)) : At pc :=
  rep hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepStosStepPre pc 1)
      (fun hs => StepEffectRep.repStosStep (rep_stosb_zero_effect_step_data pc)
        (rep_stosb_iter_effect_step_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepStosStepPre pc 1)
      (fun hs => StepExactRep.repStosStep (rep_stosb_zero_effect_exact_data pc)
        (rep_stosb_iter_effect_exact_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)

private theorem stosq (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0x48, 0xab], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepStosStepPre pc 8) (attemptState s i.bits)) : At pc :=
  rep hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepStosStepPre pc 8)
      (fun hs => StepEffectRep.repStosStep (rep_stosq_zero_effect_step_data pc 0x48 (by decide))
        (rep_stosq_iter_effect_step_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepStosStepPre pc 8)
      (fun hs => StepExactRep.repStosStep (rep_stosq_zero_effect_exact_data pc 0x48 (by decide))
        (rep_stosq_iter_effect_exact_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)

private theorem movsb (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0xa4], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepMovsStepPre pc 1) (attemptState s i.bits)) : At pc :=
  rep hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepMovsStepPre pc 1)
      (fun hs => StepEffectRep.repMovsStep (rep_movsb_zero_effect_step_data pc)
        (rep_movsb_iter_effect_step_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepMovsStepPre pc 1)
      (fun hs => StepExactRep.repMovsStep (rep_movsb_zero_effect_exact_data pc)
        (rep_movsb_iter_effect_exact_data hs pc) fun _ h => h.rcx) i.tsc i.pageFaultPresent)

private theorem movsq (pc : BitVec 64)
    (hlo : 0x400000 ≤ pc.toNat := by decide) (hhi : pc.toNat < 0x407000 := by decide)
    (hcode : ∀ x ∈ codeRange pc [0xf3, 0x48, 0xa5], x ∈ Img.code)
    (hpre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      ForAllInputs (RepMovsStepPre pc 8) (attemptState s i.bits)) : At pc :=
  rep hlo hhi hcode (by decide) (by decide) hpre
    (fun i => StepEffectRepAt.of_stringModel (pre := RepMovsStepPre pc 8)
      (fun hs => StepEffectRep.repMovsStep (rep_movsq_zero_effect_step_data pc 0x48 (by decide))
        (rep_movsq_iter_effect_step_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)
    (fun i => StepExactRepAt.of_stringModel (pre := RepMovsStepPre pc 8)
      (fun hs => StepExactRep.repMovsStep (rep_movsq_zero_effect_exact_data pc 0x48 (by decide))
        (rep_movsq_iter_effect_exact_data hs pc 0x48 (by decide)) fun _ h => h.rcx) i.tsc i.pageFaultPresent)

local macro "text_sub " pc:num "," len:num : tactic =>
  `(tactic| apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)

local macro "rep_pre " fnTerm:term "," placeTerm:term "," blk:num "," idx:num "," bodyTerm:term "," depth:num : term =>
  `(fun {s} g atPC i => by
      have loc : Control.locate s.RIP = some ⟨⟨$fnTerm, $placeTerm⟩, $blk, $idx, $bodyTerm $placeTerm⟩ := by
        rw [atPC]; kernel_rfl
      have h := g.pre loc i
      rw [atPC] at h
      exact lifted_pre h, $depth)

private theorem rep40003b : At 0x40003b :=
  stosq 0x40003b (hcode := by text_sub 0x40003b, 3)
    (hpre := rep_pre Img.Fn.f_400014.fn, Img.place_f_400014, 2, 10, Img.Fn.f_400014.b2, 2)

private theorem rep40005a : At 0x40005a :=
  stosb 0x40005a (hcode := by text_sub 0x40005a, 2)
    (hpre := rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 1, 4, Img.Fn.f_400047.b1, 2)

private theorem rep40006d : At 0x40006d :=
  stosb 0x40006d (hcode := by text_sub 0x40006d, 2)
    (hpre := rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 3, 8, Img.Fn.f_400047.b3, 2)

private theorem rep400080 : At 0x400080 :=
  stosb 0x400080 (hcode := by text_sub 0x400080, 2)
    (hpre := rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 5, 12, Img.Fn.f_400047.b5, 2)

private theorem rep4000a7 : At 0x4000a7 :=
  stosb 0x4000a7 (hcode := by text_sub 0x4000a7, 2)
    (hpre := rep_pre Img.Fn.f_400083.fn, Img.place_f_400083, 3, 7, Img.Fn.f_400083.b3, 2)

private theorem rep406704 : At 0x406704 :=
  stosb 0x406704 (hcode := by text_sub 0x406704, 2)
    (hpre := rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 1, 14, Img.Fn.f_4066d0.b1, 2)

private theorem rep406709 : At 0x406709 :=
  stosq 0x406709 (hcode := by text_sub 0x406709, 3)
    (hpre := rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 3, 16, Img.Fn.f_4066d0.b3, 2)

private theorem rep40670f : At 0x40670f :=
  stosb 0x40670f (hcode := by text_sub 0x40670f, 2)
    (hpre := rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 5, 18, Img.Fn.f_4066d0.b5, 2)

private theorem rep406807 : At 0x406807 :=
  movsb 0x406807 (hcode := by text_sub 0x406807, 2)
    (hpre := rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 1, 7, Img.Fn.f_4067f0.b1, 3)

private theorem rep406813 : At 0x406813 :=
  movsq 0x406813 (hcode := by text_sub 0x406813, 3)
    (hpre := rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 3, 11, Img.Fn.f_4067f0.b3, 3)

private theorem rep40681c : At 0x40681c :=
  movsb 0x40681c (hcode := by text_sub 0x40681c, 2)
    (hpre := rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 5, 14, Img.Fn.f_4067f0.b5, 3)

private theorem syscallAt (pc : BitVec 64)
    (member : pc.toNat ∈ SyscallSites.all.map (fun site => site.row.syscall)) : At pc := by
  obtain ⟨site, _, addr⟩ := List.mem_map.mp member
  have eq : BitVec.ofNat 64 site.row.syscall = pc := by simp [addr]
  exact eq ▸ syscall site

private def Each {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ Each p xs

private theorem Each.get {α} {p : α → Prop} {xs : List α} (rows : Each p xs) {x} (mem : x ∈ xs) :
    p x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact rows.1
    · exact ih rows.2 later

private def Region := Each (fun p : BitVec 64 × StepKind => At p.1)

open Lean Elab Command in
/-- Assemble one conjunction per existing census region. Ordinary entries reference
the named instruction model at that PC. Control transfers use their encoding checks.
Lean checks every proof against the PC in the original region's list. -/
elab "check_progress_regions " result:ident : command => do
  let some regions ← liftTermElabM <| do
      Meta.getListLit? (← Meta.zetaReduce (← getConstInfo ``All.allRegions).value!)
    | throwError "expected a list of census regions"
  let mut proofs : Array Term := #[]
  let env ← getEnv
  for (region, entries) in regions.toList.zip All.allRegions do
    let name := region.constName!
    let mut cells : Array Term := #[]
    for (pc, kind) in entries do
      let hex := String.ofList (Nat.toDigits 16 pc.toNat)
      let row := name.getPrefix.str ("row" ++ hex)
      let num := Syntax.mkNumLit (toString pc.toNat)
      let proof ← match kind with
        | .sys => `(syscallAt $num (by decide))
        | .ord _ (.branch ..) => `(jump $num (by decide) (by decide) (by decide +kernel))
        | .ord (.callPush len) _ =>
          `(call $num $(Syntax.mkNumLit (toString len)) (by decide +kernel))
        | .ord _ .ret => `(ret $num (by decide) (by decide) (by decide +kernel) (by decide +kernel))
        | .ord _ (.rep _) => pure (mkIdent (.mkSimple ("rep" ++ hex)) : Term)
        | .ord _ (.switch j) =>
          let ctor := match j with
            | .mainOp => ``GateJumpTable.mainOp | .mainTag => ``GateJumpTable.mainTag
            | .mainPhase => ``GateJumpTable.mainPhase | .phase => ``GateJumpTable.phase
            | .panicFormat => ``GateJumpTable.panicFormat
          `(indexed $(mkIdent ctor))
        | _ =>
          let some info := env.find? row | throwError "missing instruction model {row}"
          if info.type.isConstOf ``FastEffectSite then `(fast $(mkIdent row))
          else `(effect $(mkIdent row))
      cells := cells.push proof
    cells := cells.push (← `(True.intro))
    let part := mkIdent (.mkSimple ("progress" ++ name.getPrefix.getString!))
    elabCommand (← `(private theorem $part : Region $(mkIdent name) := ⟨$cells,*⟩))
    proofs := proofs.push part
  proofs := proofs.push (← `(True.intro))
  elabCommand (← `(private theorem $result : Each Region All.allRegions := ⟨$proofs,*⟩))

set_option maxRecDepth 8192 in
check_progress_regions regions

/-- Any selected PID-1 instruction in measured gate text takes a step with no events. -/
theorem gate {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (gate : Control.GateInstruction s) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] := by
  obtain ⟨loc, found, _⟩ := gate.location
  have reached : ReleasePC.reached s.RIP.toNat = true := by
    cases ok : ReleasePC.reached s.RIP.toNat with
    | true => rfl
    | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at found
  obtain ⟨kind, member, _⟩ := All.stepSpec_of_reached reached
  obtain ⟨region, listed, inside⟩ := List.mem_flatten.mp member
  exact (Each.get (Each.get regions listed : Region region) inside) h s m active rfl i

end ProvableZdr.Gate.Proof.Census.Progress

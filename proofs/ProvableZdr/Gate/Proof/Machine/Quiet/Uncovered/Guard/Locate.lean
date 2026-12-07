import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Reach

/-! # `locate` at a reached PC

`locate pc` finds a block for every reached `pc`. Each lifted function's blocks `0, …, n - 1` are
present and partition its instructions in order (`fnOk`, one kernel check per function), so
every instruction index lies in a block (`cover_aux`). Each census region's PCs start
instructions of its function, in order (`starts`, one linear check per region); the
`SpecialRows` are checked one by one (`locOk`). At a function base `locate` takes that entry
(`bases`). The located body is a block of its entry (`locIn_blocks`). No block body is unfolded:
only `Table.get?` is evaluated. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs X86Proofs.VM X86Proofs.Lift Census

local macro "locIn" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Control ProvableZdr.Gate.Proof.Control.locateIn)
local macro "blockCount" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Control ProvableZdr.Gate.Proof.Control.blockCount)

local instance : X86.Machine.Bindings := Platform.Profile.bindings 0

theorem locIn_def (pc : BitVec 64) (e : Entry KernelData) : locIn pc e = (do
    let fc := e.fn.code
    guard (e.place.base.toNat ≤ pc.toNat && pc.toNat < e.place.base.toNat + fc.bytes.length)
    let j ← fc.instrs.findIdx? fun ol => e.place.base.toNat + ol.1 == pc.toNat
    let b ← (List.range (blockCount fc.firsts)).find? fun b =>
      fc.firsts.get b ≤ j && j < fc.firsts.get b + (e.func.counts b).length
    let body ← e.func.blocks b
    return (⟨e, b, j, body⟩ : Control.Location)) := rfl

/-- Blocks `0, …, n - 1` of a function are present and partition its instructions in order. -/
noncomputable def fnOk (e : Entry KernelData) : Bool :=
  0 < blockCount e.fn.code.firsts && e.fn.code.firsts.get 0 == 0 &&
  (List.range (blockCount e.fn.code.firsts)).all (fun b =>
    (e.func.blocks b).isSome &&
    (if b + 1 < blockCount e.fn.code.firsts then
      e.fn.code.firsts.get (b + 1) == e.fn.code.firsts.get b + (e.func.counts b).length
    else e.fn.code.firsts.get b + (e.func.counts b).length == e.fn.code.instrs.length)) &&
  e.fn.code.instrs.all (fun ol => ol.1 < e.fn.code.bytes.length)

/-- Every PC of `ps`, in order, starts an instruction of `is` at `base`. -/
def starts (base : Nat) : List (Nat × Nat) → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | ol :: is, pc :: ps => if base + ol.1 == pc then starts base is ps else starts base is (pc :: ps)

theorem starts_sound {base : Nat} : ∀ {is : List (Nat × Nat)} {ps : List Nat},
    starts base is ps = true → ∀ pc ∈ ps, ∃ ol ∈ is, base + ol.1 = pc
  | _, [], _, _, m => nomatch m
  | [], _ :: _, h, _, _ => nomatch h
  | ol :: is, pc :: ps, h, x, m => by
    unfold starts at h
    split at h
    next eq =>
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨ol, List.mem_cons_self, by simpa using eq⟩
      · obtain ⟨o, mo, e⟩ := starts_sound h x m
        exact ⟨o, List.mem_cons_of_mem _ mo, e⟩
    next =>
      obtain ⟨o, mo, e⟩ := starts_sound h x m
      exact ⟨o, List.mem_cons_of_mem _ mo, e⟩

theorem cover_aux (F L : Nat → Nat) (n N j : Nat)
    (step : ∀ b, b + 1 < n → F (b + 1) = F b + L b)
    (last : F (n - 1) + L (n - 1) = N) (hj : j < N) :
    ∀ k b, b + k + 1 = n → F b ≤ j → ∃ b' < n, F b' ≤ j ∧ j < F b' + L b'
  | 0, b, hb, hF => ⟨b, by omega, hF, by
      have e : b = n - 1 := by omega
      subst e; omega⟩
  | k + 1, b, hb, hF => by
    by_cases h : j < F b + L b
    · exact ⟨b, by omega, hF, h⟩
    · exact cover_aux F L n N j step last hj k (b + 1) (by omega)
        (by rw [step b (by omega)]; omega)

theorem locIn_isSome {pc : BitVec 64} {e : Entry KernelData} (ok : fnOk e = true)
    (start : ∃ ol ∈ e.fn.code.instrs, e.place.base.toNat + ol.1 = pc.toNat) :
    (locIn pc e).isSome = true := by
  simp only [fnOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at ok
  obtain ⟨⟨⟨pos, first⟩, each⟩, inBytes⟩ := ok
  obtain ⟨ol, mo, hpc⟩ := start
  have offLt := inBytes ol mo
  have range : (e.place.base.toNat ≤ pc.toNat &&
      pc.toNat < e.place.base.toNat + e.fn.code.bytes.length) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have anyIdx : (e.fn.code.instrs.findIdx? fun ol =>
      e.place.base.toNat + ol.1 == pc.toNat).isSome = true := by
    rw [List.findIdx?_isSome]
    exact List.any_eq_true.mpr ⟨ol, mo, by simpa using hpc⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp anyIdx
  have jlt : j < e.fn.code.instrs.length := (List.findIdx?_eq_some_iff_getElem.mp hj).1
  have step : ∀ b, b + 1 < blockCount e.fn.code.firsts →
      e.fn.code.firsts.get (b + 1) = e.fn.code.firsts.get b + (e.func.counts b).length := by
    intro b hb
    have := (each b (by omega)).2
    simpa [hb] using this
  have last : e.fn.code.firsts.get (blockCount e.fn.code.firsts - 1) +
      (e.func.counts (blockCount e.fn.code.firsts - 1)).length = e.fn.code.instrs.length := by
    have := (each (blockCount e.fn.code.firsts - 1) (by omega)).2
    simpa [show ¬ (blockCount e.fn.code.firsts - 1 + 1 < blockCount e.fn.code.firsts) by omega]
      using this
  obtain ⟨b, hb, lo, hi⟩ := cover_aux (fun b => e.fn.code.firsts.get b)
    (fun b => (e.func.counts b).length)
    _ _ j step last jlt (blockCount e.fn.code.firsts - 1) 0 (by omega) (by simp [first])
  have anyBlock : ((List.range (blockCount e.fn.code.firsts)).find? fun b =>
      e.fn.code.firsts.get b ≤ j &&
        j < e.fn.code.firsts.get b + (e.func.counts b).length).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨b, List.mem_range.mpr hb, by simp [lo, hi]⟩
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp anyBlock
  have b'lt : b' < blockCount e.fn.code.firsts := List.mem_range.mp (List.mem_of_find?_eq_some hb')
  obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp (each b' b'lt).1
  rw [locIn_def]
  simp only [range, guard, ite_true, Option.bind_eq_bind, Option.bind_some, hj, hb',
    hbody, Option.pure_def, Option.isSome_some]

theorem locIn_blocks {pc : BitVec 64} {e : Entry KernelData} {loc : Control.Location}
    (h : locIn pc e = some loc) : e.func.blocks loc.block = some loc.body := by
  rw [locIn_def] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, j, _, b, _, body, found, rfl⟩ := h
  exact found

theorem region_of {e : Entry KernelData} {R : List (BitVec 64 × StepKind)} (me : e ∈ Img.entries)
    (ok : fnOk e = true)
    (st : starts e.place.base.toNat e.fn.code.instrs (R.map (·.1.toNat)) = true) :
    ∀ p ∈ R, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true := fun _ m =>
  ⟨e, me, locIn_isSome ok (starts_sound st _ (List.mem_map_of_mem m))⟩

/-- The entry of the function holding `n`. -/
noncomputable def entryOf (n : Nat) : Option (Entry KernelData) :=
  Img.entries.find? fun e => e.place.base.toNat == Sub.Kept.fnOf n

/-- The entry of `pc`'s function locates it. -/
noncomputable def locOk (pc : BitVec 64) : Bool :=
  match entryOf pc.toNat with
  | some e => (locIn pc e).isSome
  | none => false

theorem locOk_entry {pc : BitVec 64} (ok : locOk pc = true) :
    ∃ e ∈ Img.entries, (locIn pc e).isSome = true := by
  unfold locOk at ok
  split at ok
  next e found => exact ⟨e, List.mem_of_find?_eq_some found, ok⟩
  next => cases ok

set_option maxRecDepth 65536 in
theorem bases : Img.entries.all (fun e => (locIn e.place.base e).isSome) = true := by
  decide +kernel

/-! ## The lifted functions -/

theorem mem_f_400000 :
    (⟨Img.Fn.f_400000.fn, Img.place_f_400000⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 0) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400000 : fnOk ⟨Img.Fn.f_400000.fn, Img.place_f_400000⟩ = true := by
  decide +kernel

theorem mem_f_400014 :
    (⟨Img.Fn.f_400014.fn, Img.place_f_400014⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 1) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400014 : fnOk ⟨Img.Fn.f_400014.fn, Img.place_f_400014⟩ = true := by
  decide +kernel

theorem mem_f_400047 :
    (⟨Img.Fn.f_400047.fn, Img.place_f_400047⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 2) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400047 : fnOk ⟨Img.Fn.f_400047.fn, Img.place_f_400047⟩ = true := by
  decide +kernel

theorem mem_f_400083 :
    (⟨Img.Fn.f_400083.fn, Img.place_f_400083⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 3) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400083 : fnOk ⟨Img.Fn.f_400083.fn, Img.place_f_400083⟩ = true := by
  decide +kernel

theorem mem_f_4000c0 :
    (⟨Img.Fn.f_4000c0.fn, Img.place_f_4000c0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 4) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4000c0 : fnOk ⟨Img.Fn.f_4000c0.fn, Img.place_f_4000c0⟩ = true := by
  decide +kernel

theorem mem_f_4000e0 :
    (⟨Img.Fn.f_4000e0.fn, Img.place_f_4000e0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 5) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4000e0 : fnOk ⟨Img.Fn.f_4000e0.fn, Img.place_f_4000e0⟩ = true := by
  decide +kernel

theorem mem_f_400100 :
    (⟨Img.Fn.f_400100.fn, Img.place_f_400100⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 6) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400100 : fnOk ⟨Img.Fn.f_400100.fn, Img.place_f_400100⟩ = true := by
  decide +kernel

theorem mem_f_400120 :
    (⟨Img.Fn.f_400120.fn, Img.place_f_400120⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 7) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400120 : fnOk ⟨Img.Fn.f_400120.fn, Img.place_f_400120⟩ = true := by
  decide +kernel

theorem mem_f_400140 :
    (⟨Img.Fn.f_400140.fn, Img.place_f_400140⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 8) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400140 : fnOk ⟨Img.Fn.f_400140.fn, Img.place_f_400140⟩ = true := by
  decide +kernel

theorem mem_f_400160 :
    (⟨Img.Fn.f_400160.fn, Img.place_f_400160⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 9) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400160 : fnOk ⟨Img.Fn.f_400160.fn, Img.place_f_400160⟩ = true := by
  decide +kernel

theorem mem_f_400180 :
    (⟨Img.Fn.f_400180.fn, Img.place_f_400180⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 10) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400180 : fnOk ⟨Img.Fn.f_400180.fn, Img.place_f_400180⟩ = true := by
  decide +kernel

theorem mem_f_4001a0 :
    (⟨Img.Fn.f_4001a0.fn, Img.place_f_4001a0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 11) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4001a0 : fnOk ⟨Img.Fn.f_4001a0.fn, Img.place_f_4001a0⟩ = true := by
  decide +kernel

theorem mem_f_4001c0 :
    (⟨Img.Fn.f_4001c0.fn, Img.place_f_4001c0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 12) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4001c0 : fnOk ⟨Img.Fn.f_4001c0.fn, Img.place_f_4001c0⟩ = true := by
  decide +kernel

theorem mem_f_4001e0 :
    (⟨Img.Fn.f_4001e0.fn, Img.place_f_4001e0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 13) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4001e0 : fnOk ⟨Img.Fn.f_4001e0.fn, Img.place_f_4001e0⟩ = true := by
  decide +kernel

theorem mem_f_400200 :
    (⟨Img.Fn.f_400200.fn, Img.place_f_400200⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 14) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400200 : fnOk ⟨Img.Fn.f_400200.fn, Img.place_f_400200⟩ = true := by
  decide +kernel

theorem mem_f_400220 :
    (⟨Img.Fn.f_400220.fn, Img.place_f_400220⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 15) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400220 : fnOk ⟨Img.Fn.f_400220.fn, Img.place_f_400220⟩ = true := by
  decide +kernel

theorem mem_f_400240 :
    (⟨Img.Fn.f_400240.fn, Img.place_f_400240⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 16) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400240 : fnOk ⟨Img.Fn.f_400240.fn, Img.place_f_400240⟩ = true := by
  decide +kernel

theorem mem_f_400260 :
    (⟨Img.Fn.f_400260.fn, Img.place_f_400260⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 17) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400260 : fnOk ⟨Img.Fn.f_400260.fn, Img.place_f_400260⟩ = true := by
  decide +kernel

theorem mem_f_400280 :
    (⟨Img.Fn.f_400280.fn, Img.place_f_400280⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 18) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400280 : fnOk ⟨Img.Fn.f_400280.fn, Img.place_f_400280⟩ = true := by
  decide +kernel

theorem mem_f_4002a0 :
    (⟨Img.Fn.f_4002a0.fn, Img.place_f_4002a0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 19) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4002a0 : fnOk ⟨Img.Fn.f_4002a0.fn, Img.place_f_4002a0⟩ = true := by
  decide +kernel

theorem mem_f_4002c0 :
    (⟨Img.Fn.f_4002c0.fn, Img.place_f_4002c0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 20) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4002c0 : fnOk ⟨Img.Fn.f_4002c0.fn, Img.place_f_4002c0⟩ = true := by
  decide +kernel

theorem mem_f_4002e0 :
    (⟨Img.Fn.f_4002e0.fn, Img.place_f_4002e0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 21) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4002e0 : fnOk ⟨Img.Fn.f_4002e0.fn, Img.place_f_4002e0⟩ = true := by
  decide +kernel

theorem mem_f_400310 :
    (⟨Img.Fn.f_400310.fn, Img.place_f_400310⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 22) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400310 : fnOk ⟨Img.Fn.f_400310.fn, Img.place_f_400310⟩ = true := by
  decide +kernel

theorem mem_f_400330 :
    (⟨Img.Fn.f_400330.fn, Img.place_f_400330⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 23) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400330 : fnOk ⟨Img.Fn.f_400330.fn, Img.place_f_400330⟩ = true := by
  decide +kernel

theorem mem_f_400350 :
    (⟨Img.Fn.f_400350.fn, Img.place_f_400350⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 24) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400350 : fnOk ⟨Img.Fn.f_400350.fn, Img.place_f_400350⟩ = true := by
  decide +kernel

theorem mem_f_400370 :
    (⟨Img.Fn.f_400370.fn, Img.place_f_400370⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 25) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400370 : fnOk ⟨Img.Fn.f_400370.fn, Img.place_f_400370⟩ = true := by
  decide +kernel

theorem mem_f_400390 :
    (⟨Img.Fn.f_400390.fn, Img.place_f_400390⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 26) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400390 : fnOk ⟨Img.Fn.f_400390.fn, Img.place_f_400390⟩ = true := by
  decide +kernel

theorem mem_f_4003b0 :
    (⟨Img.Fn.f_4003b0.fn, Img.place_f_4003b0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 27) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4003b0 : fnOk ⟨Img.Fn.f_4003b0.fn, Img.place_f_4003b0⟩ = true := by
  decide +kernel

theorem mem_f_4003d0 :
    (⟨Img.Fn.f_4003d0.fn, Img.place_f_4003d0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 28) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4003d0 : fnOk ⟨Img.Fn.f_4003d0.fn, Img.place_f_4003d0⟩ = true := by
  decide +kernel

theorem mem_f_4003f0 :
    (⟨Img.Fn.f_4003f0.fn, Img.place_f_4003f0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 29) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4003f0 : fnOk ⟨Img.Fn.f_4003f0.fn, Img.place_f_4003f0⟩ = true := by
  decide +kernel

theorem mem_f_400400 :
    (⟨Img.Fn.f_400400.fn, Img.place_f_400400⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 30) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400400 : fnOk ⟨Img.Fn.f_400400.fn, Img.place_f_400400⟩ = true := by
  decide +kernel

theorem mem_f_400510 :
    (⟨Img.Fn.f_400510.fn, Img.place_f_400510⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 31) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400510 : fnOk ⟨Img.Fn.f_400510.fn, Img.place_f_400510⟩ = true := by
  decide +kernel

theorem mem_f_400560 :
    (⟨Img.Fn.f_400560.fn, Img.place_f_400560⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 32) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400560 : fnOk ⟨Img.Fn.f_400560.fn, Img.place_f_400560⟩ = true := by
  decide +kernel

theorem mem_f_4005f0 :
    (⟨Img.Fn.f_4005f0.fn, Img.place_f_4005f0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 33) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4005f0 : fnOk ⟨Img.Fn.f_4005f0.fn, Img.place_f_4005f0⟩ = true := by
  decide +kernel

theorem mem_f_400980 :
    (⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 34) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_400980 : fnOk ⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩ = true := by
  decide +kernel

theorem mem_f_4011a0 :
    (⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 35) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4011a0 : fnOk ⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩ = true := by
  decide +kernel

theorem mem_f_405e1f :
    (⟨Img.Fn.f_405e1f.fn, Img.place_f_405e1f⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 36) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_405e1f : fnOk ⟨Img.Fn.f_405e1f.fn, Img.place_f_405e1f⟩ = true := by
  decide +kernel

theorem mem_f_405e30 :
    (⟨Img.Fn.f_405e30.fn, Img.place_f_405e30⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 37) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_405e30 : fnOk ⟨Img.Fn.f_405e30.fn, Img.place_f_405e30⟩ = true := by
  decide +kernel

theorem mem_f_405e40 :
    (⟨Img.Fn.f_405e40.fn, Img.place_f_405e40⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 38) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_405e40 : fnOk ⟨Img.Fn.f_405e40.fn, Img.place_f_405e40⟩ = true := by
  decide +kernel

theorem mem_f_405e49 :
    (⟨Img.Fn.f_405e49.fn, Img.place_f_405e49⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 39) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_405e49 : fnOk ⟨Img.Fn.f_405e49.fn, Img.place_f_405e49⟩ = true := by
  decide +kernel

theorem mem_f_405e60 :
    (⟨Img.Fn.f_405e60.fn, Img.place_f_405e60⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 40) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_405e60 : fnOk ⟨Img.Fn.f_405e60.fn, Img.place_f_405e60⟩ = true := by
  decide +kernel

theorem mem_f_405e70 :
    (⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 41) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_405e70 : fnOk ⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩ = true := by
  decide +kernel

theorem mem_f_406010 :
    (⟨Img.Fn.f_406010.fn, Img.place_f_406010⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 42) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_406010 : fnOk ⟨Img.Fn.f_406010.fn, Img.place_f_406010⟩ = true := by
  decide +kernel

theorem mem_f_406060 :
    (⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 43) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_406060 : fnOk ⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩ = true := by
  decide +kernel

theorem mem_f_4062b0 :
    (⟨Img.Fn.f_4062b0.fn, Img.place_f_4062b0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 44) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4062b0 : fnOk ⟨Img.Fn.f_4062b0.fn, Img.place_f_4062b0⟩ = true := by
  decide +kernel

theorem mem_f_406310 :
    (⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 45) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_406310 : fnOk ⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩ = true := by
  decide +kernel

theorem mem_f_4063b0 :
    (⟨Img.Fn.f_4063b0.fn, Img.place_f_4063b0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 46) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4063b0 : fnOk ⟨Img.Fn.f_4063b0.fn, Img.place_f_4063b0⟩ = true := by
  decide +kernel

theorem mem_f_406410 :
    (⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 47) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_406410 : fnOk ⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩ = true := by
  decide +kernel

theorem mem_f_406520 :
    (⟨Img.Fn.f_406520.fn, Img.place_f_406520⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 48) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_406520 : fnOk ⟨Img.Fn.f_406520.fn, Img.place_f_406520⟩ = true := by
  decide +kernel

theorem mem_f_406578 :
    (⟨Img.Fn.f_406578.fn, Img.place_f_406578⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 49) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_406578 : fnOk ⟨Img.Fn.f_406578.fn, Img.place_f_406578⟩ = true := by
  decide +kernel

theorem mem_f_406580 :
    (⟨Img.Fn.f_406580.fn, Img.place_f_406580⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 50) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_406580 : fnOk ⟨Img.Fn.f_406580.fn, Img.place_f_406580⟩ = true := by
  decide +kernel

theorem mem_f_4065d0 :
    (⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 51) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4065d0 : fnOk ⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩ = true := by
  decide +kernel

theorem mem_f_4066d0 :
    (⟨Img.Fn.f_4066d0.fn, Img.place_f_4066d0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 52) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4066d0 : fnOk ⟨Img.Fn.f_4066d0.fn, Img.place_f_4066d0⟩ = true := by
  decide +kernel

theorem mem_f_406720 :
    (⟨Img.Fn.f_406720.fn, Img.place_f_406720⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 53) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_406720 : fnOk ⟨Img.Fn.f_406720.fn, Img.place_f_406720⟩ = true := by
  decide +kernel

theorem mem_f_4067f0 :
    (⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 54) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_4067f0 : fnOk ⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩ = true := by
  decide +kernel

theorem mem_f_406820 :
    (⟨Img.Fn.f_406820.fn, Img.place_f_406820⟩ : Entry KernelData) ∈ Img.entries :=
  List.mem_of_getElem? (i := 55) rfl

set_option maxRecDepth 65536 in
theorem fnOk_f_406820 : fnOk ⟨Img.Fn.f_406820.fn, Img.place_f_406820⟩ = true := by
  decide +kernel

/-! ## The census regions -/

set_option maxRecDepth 65536 in
theorem locOk_SpecialRows : SpecialRows.entries.all (fun p => locOk p.1) = true := by
  decide +kernel

theorem located_SpecialRows :
    ∀ p ∈ SpecialRows.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  fun p m => locOk_entry (List.all_eq_true.mp locOk_SpecialRows p m)

set_option maxRecDepth 65536 in
theorem located_F400000 :
    ∀ p ∈ F400000.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400000 fnOk_f_400000 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400014 :
    ∀ p ∈ F400014.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400014 fnOk_f_400014 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400047 :
    ∀ p ∈ F400047.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400047 fnOk_f_400047 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400083 :
    ∀ p ∈ F400083.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400083 fnOk_f_400083 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4000c0 :
    ∀ p ∈ F4000c0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4000c0 fnOk_f_4000c0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4000e0 :
    ∀ p ∈ F4000e0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4000e0 fnOk_f_4000e0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400100 :
    ∀ p ∈ F400100.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400100 fnOk_f_400100 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400120 :
    ∀ p ∈ F400120.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400120 fnOk_f_400120 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400140 :
    ∀ p ∈ F400140.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400140 fnOk_f_400140 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400160 :
    ∀ p ∈ F400160.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400160 fnOk_f_400160 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400180 :
    ∀ p ∈ F400180.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400180 fnOk_f_400180 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4001a0 :
    ∀ p ∈ F4001a0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4001a0 fnOk_f_4001a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4001c0 :
    ∀ p ∈ F4001c0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4001c0 fnOk_f_4001c0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4001e0 :
    ∀ p ∈ F4001e0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4001e0 fnOk_f_4001e0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400200 :
    ∀ p ∈ F400200.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400200 fnOk_f_400200 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400220 :
    ∀ p ∈ F400220.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400220 fnOk_f_400220 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400240 :
    ∀ p ∈ F400240.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400240 fnOk_f_400240 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400260 :
    ∀ p ∈ F400260.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400260 fnOk_f_400260 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400280 :
    ∀ p ∈ F400280.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400280 fnOk_f_400280 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4002a0 :
    ∀ p ∈ F4002a0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4002a0 fnOk_f_4002a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4002c0 :
    ∀ p ∈ F4002c0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4002c0 fnOk_f_4002c0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4002e0 :
    ∀ p ∈ F4002e0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4002e0 fnOk_f_4002e0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400310 :
    ∀ p ∈ F400310.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400310 fnOk_f_400310 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400330 :
    ∀ p ∈ F400330.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400330 fnOk_f_400330 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400350 :
    ∀ p ∈ F400350.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400350 fnOk_f_400350 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400370 :
    ∀ p ∈ F400370.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400370 fnOk_f_400370 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400390 :
    ∀ p ∈ F400390.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400390 fnOk_f_400390 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4003b0 :
    ∀ p ∈ F4003b0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4003b0 fnOk_f_4003b0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4003d0 :
    ∀ p ∈ F4003d0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4003d0 fnOk_f_4003d0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4003f0 :
    ∀ p ∈ F4003f0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4003f0 fnOk_f_4003f0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400400 :
    ∀ p ∈ F400400.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400400 fnOk_f_400400 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400510 :
    ∀ p ∈ F400510.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400510 fnOk_f_400510 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400560 :
    ∀ p ∈ F400560.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400560 fnOk_f_400560 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4005f0 :
    ∀ p ∈ F4005f0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4005f0 fnOk_f_4005f0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400980P0 :
    ∀ p ∈ F400980P0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400980 fnOk_f_400980 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400980P1 :
    ∀ p ∈ F400980P1.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400980 fnOk_f_400980 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F400980P2 :
    ∀ p ∈ F400980P2.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_400980 fnOk_f_400980 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P00 :
    ∀ p ∈ F4011a0P00.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P01 :
    ∀ p ∈ F4011a0P01.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P02 :
    ∀ p ∈ F4011a0P02.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P03 :
    ∀ p ∈ F4011a0P03.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P04 :
    ∀ p ∈ F4011a0P04.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P05 :
    ∀ p ∈ F4011a0P05.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P06 :
    ∀ p ∈ F4011a0P06.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P07 :
    ∀ p ∈ F4011a0P07.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P08 :
    ∀ p ∈ F4011a0P08.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P09 :
    ∀ p ∈ F4011a0P09.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P10 :
    ∀ p ∈ F4011a0P10.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P11 :
    ∀ p ∈ F4011a0P11.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P12 :
    ∀ p ∈ F4011a0P12.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P13 :
    ∀ p ∈ F4011a0P13.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P14 :
    ∀ p ∈ F4011a0P14.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P15 :
    ∀ p ∈ F4011a0P15.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P16 :
    ∀ p ∈ F4011a0P16.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P17 :
    ∀ p ∈ F4011a0P17.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P18 :
    ∀ p ∈ F4011a0P18.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P19 :
    ∀ p ∈ F4011a0P19.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4011a0P20 :
    ∀ p ∈ F4011a0P20.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4011a0 fnOk_f_4011a0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F405e1f :
    ∀ p ∈ F405e1f.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_405e1f fnOk_f_405e1f (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F405e30 :
    ∀ p ∈ F405e30.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_405e30 fnOk_f_405e30 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F405e40 :
    ∀ p ∈ F405e40.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_405e40 fnOk_f_405e40 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F405e49 :
    ∀ p ∈ F405e49.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_405e49 fnOk_f_405e49 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F405e60 :
    ∀ p ∈ F405e60.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_405e60 fnOk_f_405e60 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F405e70 :
    ∀ p ∈ F405e70.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_405e70 fnOk_f_405e70 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F406010 :
    ∀ p ∈ F406010.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_406010 fnOk_f_406010 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F406060 :
    ∀ p ∈ F406060.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_406060 fnOk_f_406060 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4062b0 :
    ∀ p ∈ F4062b0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4062b0 fnOk_f_4062b0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F406310 :
    ∀ p ∈ F406310.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_406310 fnOk_f_406310 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4063b0 :
    ∀ p ∈ F4063b0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4063b0 fnOk_f_4063b0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F406410 :
    ∀ p ∈ F406410.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_406410 fnOk_f_406410 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F406520 :
    ∀ p ∈ F406520.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_406520 fnOk_f_406520 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F406578 :
    ∀ p ∈ F406578.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_406578 fnOk_f_406578 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F406580 :
    ∀ p ∈ F406580.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_406580 fnOk_f_406580 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4065d0 :
    ∀ p ∈ F4065d0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4065d0 fnOk_f_4065d0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4066d0 :
    ∀ p ∈ F4066d0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4066d0 fnOk_f_4066d0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F406720 :
    ∀ p ∈ F406720.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_406720 fnOk_f_406720 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F4067f0 :
    ∀ p ∈ F4067f0.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_4067f0 fnOk_f_4067f0 (by decide +kernel)

set_option maxRecDepth 65536 in
theorem located_F406820 :
    ∀ p ∈ F406820.entries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true :=
  region_of mem_f_406820 fnOk_f_406820 (by decide +kernel)

theorem allEntries_located :
    ∀ p ∈ All.allEntries, ∃ e ∈ Img.entries, (locIn p.1 e).isSome = true := by
  intro p mem
  obtain ⟨l, ml, mp⟩ := List.mem_flatten.mp mem
  simp only [All.allRegions, List.mem_cons, List.not_mem_nil, or_false] at ml
  rcases ml with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact located_SpecialRows p mp
  · exact located_F400000 p mp
  · exact located_F400014 p mp
  · exact located_F400047 p mp
  · exact located_F400083 p mp
  · exact located_F4000c0 p mp
  · exact located_F4000e0 p mp
  · exact located_F400100 p mp
  · exact located_F400120 p mp
  · exact located_F400140 p mp
  · exact located_F400160 p mp
  · exact located_F400180 p mp
  · exact located_F4001a0 p mp
  · exact located_F4001c0 p mp
  · exact located_F4001e0 p mp
  · exact located_F400200 p mp
  · exact located_F400220 p mp
  · exact located_F400240 p mp
  · exact located_F400260 p mp
  · exact located_F400280 p mp
  · exact located_F4002a0 p mp
  · exact located_F4002c0 p mp
  · exact located_F4002e0 p mp
  · exact located_F400310 p mp
  · exact located_F400330 p mp
  · exact located_F400350 p mp
  · exact located_F400370 p mp
  · exact located_F400390 p mp
  · exact located_F4003b0 p mp
  · exact located_F4003d0 p mp
  · exact located_F4003f0 p mp
  · exact located_F400400 p mp
  · exact located_F400510 p mp
  · exact located_F400560 p mp
  · exact located_F4005f0 p mp
  · exact located_F400980P0 p mp
  · exact located_F400980P1 p mp
  · exact located_F400980P2 p mp
  · exact located_F4011a0P00 p mp
  · exact located_F4011a0P01 p mp
  · exact located_F4011a0P02 p mp
  · exact located_F4011a0P03 p mp
  · exact located_F4011a0P04 p mp
  · exact located_F4011a0P05 p mp
  · exact located_F4011a0P06 p mp
  · exact located_F4011a0P07 p mp
  · exact located_F4011a0P08 p mp
  · exact located_F4011a0P09 p mp
  · exact located_F4011a0P10 p mp
  · exact located_F4011a0P11 p mp
  · exact located_F4011a0P12 p mp
  · exact located_F4011a0P13 p mp
  · exact located_F4011a0P14 p mp
  · exact located_F4011a0P15 p mp
  · exact located_F4011a0P16 p mp
  · exact located_F4011a0P17 p mp
  · exact located_F4011a0P18 p mp
  · exact located_F4011a0P19 p mp
  · exact located_F4011a0P20 p mp
  · exact located_F405e1f p mp
  · exact located_F405e30 p mp
  · exact located_F405e40 p mp
  · exact located_F405e49 p mp
  · exact located_F405e60 p mp
  · exact located_F405e70 p mp
  · exact located_F406010 p mp
  · exact located_F406060 p mp
  · exact located_F4062b0 p mp
  · exact located_F406310 p mp
  · exact located_F4063b0 p mp
  · exact located_F406410 p mp
  · exact located_F406520 p mp
  · exact located_F406578 p mp
  · exact located_F406580 p mp
  · exact located_F4065d0 p mp
  · exact located_F4066d0 p mp
  · exact located_F406720 p mp
  · exact located_F4067f0 p mp
  · exact located_F406820 p mp

/-- `locate` at a reached PC finds a block of a lifted function. -/
theorem located_of_reached {pc : BitVec 64} (reached : ReleasePC.reached pc.toNat = true) :
    ∃ loc, Control.locate pc = some loc ∧
      ∃ e ∈ Img.entries, e.func.blocks loc.block = some loc.body := by
  obtain ⟨k, mem, _⟩ := All.stepSpec_of_reached reached
  obtain ⟨e, me, isSome⟩ := allEntries_located _ mem
  unfold Control.locate
  simp only [reached, guard, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  split
  next e' found =>
    have m' := List.mem_of_find?_eq_some found
    have base : e'.place.base = pc := by simpa using List.find?_some found
    have here : (locIn pc e').isSome = true := base ▸ List.all_eq_true.mp bases e' m'
    obtain ⟨loc, hloc⟩ := Option.isSome_iff_exists.mp here
    exact ⟨loc, hloc, e', m', locIn_blocks hloc⟩
  next =>
    have some : (Img.entries.findSome? (locIn pc)).isSome = true :=
      List.findSome?_isSome_iff.mpr ⟨e, me, isSome⟩
    obtain ⟨loc, hloc⟩ := Option.isSome_iff_exists.mp some
    obtain ⟨e', m', h'⟩ := List.exists_of_findSome?_eq_some hloc
    exact ⟨loc, hloc, e', m', locIn_blocks h'⟩

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

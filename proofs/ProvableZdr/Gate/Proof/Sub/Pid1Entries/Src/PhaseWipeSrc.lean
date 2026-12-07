import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubWipeSrc

/-! # The `gate_phase` stores keep the model descriptor, from the source facts

`Tail.PhaseStoresKeep` (`PhaseKeep.lean`, `Wipe.phaseStoresKeep_of`) at a state with
`SourceFacts`, with no global premise:

* the chunk index store `0x403216` writes `0x5510d8 .. 0x5510db` (as `Phase.store403216`), with
  `rbx = 0x44e040` from `Session.Src.rbx_at` on `rbxRow`'s span
  `0x403111 .. 0x4032bb`;
* the exit wipe's stores lie below `0x5510d0` (as `Wipe.storeOk`), by the wipe's register walk at
  the source (`Wipe.postInvS`, `ScrubWipeSrc.lean`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Wipe
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus
open Tail (ctxOf rv)

/-- The chunk index store `0x403216` (`mov %eax,0x103098(%rbx)`) keeps the model descriptor, at a
state with source facts (`Phase.store403216`). -/
theorem store403216S {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP.toNat = 0x403216)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ x, 0x5510dc ≤ x → x < 0x5510e0 → Control.gateByte u x = Control.gateByte s x := by
  intro x lo hi
  have at_ : s.RIP = 0x403216 := BitVec.eq_of_toNat_eq pc
  have rb : (Sub.Kept.PhaseSrc.ctxOf s).get .rbx = 0x44e040 :=
    Sub.Kept.Session.Src.rbx_at _ (Nat.le_refl _) inv src (Sub.Kept.PhaseSrc.ctxOf s)
      (Sub.Kept.PhaseSrc.here_of active)
      ⟨⟨0x403111, 0x4032bb, []⟩, by decide, by show 0x403111 ≤ s.RIP.toNat; omega,
        by show s.RIP.toNat ≤ 0x4032bb; omega, List.nil_prefix⟩
  refine (W4011a0P08.write403216 inv active at_ step).1 x ?_
  rintro ⟨j, jlt, eq⟩
  have g : gpr64 s 3 = 0x44e040 := rb
  rw [g] at eq
  have addr : ((0x44e040 : BitVec 64) + 0x103098 + BitVec.ofNat 64 j).toNat = 0x5510d8 + j := by
    first
      | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (simp [BitVec.toNat_add]; omega)
  rw [addr] at eq
  omega

/-- A store of the exit wipe through `rax` keeps the model descriptor, at a state with source
facts (`storeOk`). -/
theorem storeOkS {a k : BitVec 64}
    (spec : WriteSpec a (.regDisp 0 k 1)) (sh : RegShape) (kn : Nat)
    (far : ∀ v, RegFact sh v → v.a + kn < 0x5510dc) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Control.selected s)
    (pc : s.RIP.toNat = a.toNat) (step : Engine.step P s (.run i) = .next u es)
    (look : postTable.lookup a.toNat = some (.reg sh) := by decide)
    (kv : k.toNat = kn := by rfl) :
    ∀ x, 0x5510dc ≤ x → x < 0x5510e0 → Control.gateByte u x = Control.gateByte s x := by
  intro x lo hi
  have at_ : s.RIP = a := BitVec.eq_of_toNat_eq pc
  have c : Clause postTable a.toNat (ctxOf s) := by
    rw [← pc]
    exact postInvS inv src (ctxOf s) (Control.activeContext active.1 active.2)
  have fact : RegFact sh (vals (ctxOf s)) := source look c
  have below := far _ fact
  refine (spec inv active at_ step).1 x ?_
  rintro ⟨j, jlt, eq⟩
  obtain rfl : j = 0 := by omega
  have g : (gpr64 s 0).toNat = rv (ctxOf s) .rax := rfl
  have z : (BitVec.ofNat 64 0 : BitVec 64).toNat = 0 := rfl
  have addr : (gpr64 s 0 + k + BitVec.ofNat 64 0).toNat = rv (ctxOf s) .rax + kn := by
    simp only [vals] at below
    rw [BitVec.toNat_add, BitVec.toNat_add, kv, g, z, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [addr] at eq
  simp only [vals] at below
  omega

/-- The `gate_phase` stores of the WEIGHTS tail keep the model descriptor, at a state with source
facts (`phaseStoresKeep_of` without its global premises). -/
theorem phaseStoresKeepS {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (mem : s.RIP.toNat ∈ Tail.phaseStores)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, 0x5510dc ≤ a → a < 0x5510e0 → Control.gateByte u a = Control.gateByte s a := by
  simp only [Tail.phaseStores, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with e | e | e | e | e | e | e | e | e | e <;>
    first
    | exact store403216S inv src active e step
    | exact storeOkS W4011a0P00.write4013c0 .tail 0 tailFar inv src active e step
    | exact storeOkS W4011a0P00.write4013d0 .word 0 (wordFar 0 (by decide)) inv src active e step
    | exact storeOkS W4011a0P00.write4013d3 .word 1 (wordFar 1 (by decide)) inv src active e step
    | exact storeOkS W4011a0P00.write4013d7 .word 2 (wordFar 2 (by decide)) inv src active e step
    | exact storeOkS W4011a0P00.write4013db .word 3 (wordFar 3 (by decide)) inv src active e step
    | exact storeOkS W4011a0P00.write4013df .word 4 (wordFar 4 (by decide)) inv src active e step
    | exact storeOkS W4011a0P00.write4013e3 .word 5 (wordFar 5 (by decide)) inv src active e step
    | exact storeOkS W4011a0P00.write4013e7 .word 6 (wordFar 6 (by decide)) inv src active e step
    | exact storeOkS W4011a0P00.write4013eb .word 7 (wordFar 7 (by decide)) inv src active e step

end ProvableZdr.Gate.Proof.Pid1Entries.Wipe

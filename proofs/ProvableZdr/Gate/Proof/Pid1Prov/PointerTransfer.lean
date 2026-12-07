import ProvableZdr.Gate.Proof.Pid1Prov.TransferEdges
import ProvableZdr.Gate.Census.Prov.FixedTable

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov CallSetup WriteCensus X86.Syntax

/-- The ordinary register-store rows have a single contiguous footprint.
The base of the footprint is the machine's modular effective address. -/
def registerFootprint (kind : WriteKind) (s : KernelState) : Option (BitVec 64 × Nat) :=
  match kind with
  | .regDisp r d w => some (gpr64 s r + d, w)
  | .regIdx r index scale d w => some (gpr64 s r + (gpr64 s index <<< scale) + d, w)
  | .rep w => if s.regValue .rcx = 0 then none else some (s.regValue .rdi, w)
  | _ => none

theorem registerFootprint_byte {kind : WriteKind} {s : KernelState} {b width byte}
    (footprint : registerFootprint kind s = some (b, width)) (inside : kind.MayWrite s byte) :
    ∃ j < width, byte = (b + BitVec.ofNat 64 j).toNat := by
  cases kind <;> simp only [registerFootprint] at footprint
  all_goals try contradiction
  case regDisp =>
    injection footprint with pair
    cases pair
    exact inside
  case regIdx =>
    injection footprint with pair
    cases pair
    exact inside
  case rep =>
    split at footprint
    · contradiction
    · injection footprint with pair
      cases pair
      exact inside.2

/-- A computed interval plus the caller guard supplies the pointer column
for any row selected from the store table. -/
theorem pointerLanding {h s ctx site alt b width a}
    (atRow : pointerStoreAt ctx.RIP.toNat = some site)
    (listed : alt ∈ site.alternatives)
    (operand : HoldsAt operandTable h s ctx)
    (start : alt.object.start.At h a)
    (room : a + alt.object.capacity ≤ 2 ^ 64)
    (footprint : registerFootprint site.kind (ctx.install s) = some (b, width))
    (fits : a ≤ b.toNat ∧ b.toNat + width ≤ a + alt.object.capacity)
    (guard : ∀ p ∈ alt.caller.toList, (returnGuard 0 p).Holds h s ctx) :
    HoldsAt gateTable h s ctx := by
  apply table_of_pointer atRow listed _ operand
  refine ⟨?_, ?_, by simp [PointerAlternative.Case]⟩
  · intro value mem
    obtain ⟨p, m, rfl⟩ := List.mem_map.mp mem
    exact guard p m
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨a, start, room, ?_⟩
    intro byte written
    obtain ⟨j, within, rfl⟩ := registerFootprint_byte footprint written
    change a ≤ (b + BitVec.ofNat 64 j).toNat ∧
      (b + BitVec.ofNat 64 j).toNat < a + alt.object.capacity
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat + j < 2 ^ 64)]
    omega

/-- Whether the computed operand row is the unconditional fixed-store case. -/
def fixedPointerOperand (pc : Nat) : Bool :=
  (wrapperState pc).isNone &&
    !([sessionBlock, drawPrelude, retryBody, sessionIngress, spillLive, sealR15Sites, sealSpillSites,
        [0x401450, 0x401458]].any fun ns => ns.contains pc)

theorem fixedPointerOperand_landing {h s ctx}
    (reached : ReleasePC.reached ctx.RIP.toNat = true)
    (ok : fixedPointerOperand ctx.RIP.toNat = true) : HoldsAt operandTable h s ctx := by
  simp [fixedPointerOperand] at ok
  obtain ⟨wrapper, base, prelude, retry, ingress, spill, r15, output, draw⟩ := ok
  exact fixedLanding reached wrapper base prelude retry ingress spill r15 output draw

def fixedSessionPointer (pc : Nat) : Bool :=
  fixedPointerOperand pc &&
    (pointerStoreAt pc).any fun site => match site.kind with
      | .regDisp r d width => decide (r.val = 3 ∧ d.toNat + width ≤ FixedObject.session.objectBound.capacity) &&
          site.alternatives.any (fun alt => alt.caller.isNone && alt.object == FixedObject.session.objectBound)
      | _ => false

theorem fixedSessionPointerStep {h s i u es} (on : Control.selected s)
    (ord : s.RIP ∉ CallSetup.syscallPCs)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (source : sessionRbxSource s.RIP.toNat = true) (target : fixedSessionPointer u.RIP.toNat = true)
    (base : SessionRbxStep s) (step : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have kept := base source on ord step
  unfold fixedSessionPointer at target
  simp only [Bool.and_eq_true] at target
  obtain ⟨fixed, ptr⟩ := target
  let ctx := ThreadContext.capture u
  have operands : HoldsAt operandTable (h ++ [⟨s, .run i, u, es⟩]) u ctx :=
    fixedPointerOperand_landing reached fixed
  cases found : pointerStoreAt u.RIP.toNat with
  | none => simp [found] at ptr
  | some site =>
    simp only [found, Option.any_some] at ptr
    cases kind : site.kind <;> simp only [kind, Bool.and_eq_true, decide_eq_true_eq] at ptr <;>
      try contradiction
    case regDisp r d width =>
      obtain ⟨⟨reg, bound⟩, alts⟩ := ptr
      obtain rfl : r = (3 : Fin 16) := Fin.ext reg
      obtain ⟨alt, listed, check⟩ := List.any_eq_true.mp alts
      simp only [Bool.and_eq_true, beq_iff_eq] at check
      obtain ⟨noCaller, obj⟩ := check
      obtain ⟨caller, object⟩ := alt
      change caller.isNone = true at noCaller
      obtain rfl := Option.isNone_iff_eq_none.mp noCaller
      obtain rfl : object = FixedObject.session.objectBound := obj
      refine table_of_pointer (ctx := ctx) found listed ?_ operands
      refine ⟨by simp [PointerAlternative.Case], ?_, by simp [PointerAlternative.Case]⟩
      intro pair member
      obtain rfl := List.mem_singleton.mp member
      rw [kind]
      exact sessionDispCovers bound kept
/-- Every byte of the register displacement falls in the selected object.
The checker uses the literal register value, preserving modular x86 arithmetic. -/
def literalDispPointer (pc : Nat) (reg : Reg) (value : BitVec 64)
    (object : ObjectBound) (start : Nat) : Bool :=
  fixedPointerOperand pc &&
    (pointerStoreAt pc).any fun site => match site.kind with
      | .regDisp r d width =>
        let addr := (value + d).toNat
        decide (r = reg.fin ∧ start ≤ addr ∧ addr + width ≤ start + object.capacity) &&
          site.alternatives.any (fun alt => alt.caller.isNone && alt.object == object)
      | _ => false

theorem literalDispLanding {h u reg value object start}
    (ok : literalDispPointer u.RIP.toNat reg value object start = true)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (base : u.regValue reg = value) (denotes : object.start.At h start)
    (room : start + object.capacity ≤ 2^64) :
    HoldsAt gateTable h u (ThreadContext.capture u) := by
  unfold literalDispPointer at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨fixed, ptr⟩ := ok
  let ctx := ThreadContext.capture u
  have operands : HoldsAt operandTable h u ctx := fixedPointerOperand_landing reached fixed
  cases found : pointerStoreAt u.RIP.toNat with
  | none => simp [found] at ptr
  | some site =>
    simp only [found, Option.any_some] at ptr
    cases kind : site.kind <;> simp only [kind, Bool.and_eq_true, decide_eq_true_eq] at ptr <;>
      try contradiction
    case regDisp r d width =>
      obtain ⟨⟨rfl, fits⟩, alts⟩ := ptr
      obtain ⟨alt, listed, check⟩ := List.any_eq_true.mp alts
      simp only [Bool.and_eq_true, beq_iff_eq] at check
      obtain ⟨noCaller, obj⟩ := check
      obtain ⟨caller, obj'⟩ := alt
      change caller.isNone = true at noCaller
      obtain rfl := Option.isNone_iff_eq_none.mp noCaller
      obtain rfl : obj' = object := obj
      refine pointerLanding (ctx := ctx) found listed operands denotes room ?_ fits (by simp)
      rw [kind]
      change some (gpr64 (ctx.install u) reg.fin + d, width) = some (value + d, width)
      have installedReg : gpr64 (ctx.install u) reg.fin = u.regValue reg := by cases reg <;> rfl
      rw [installedReg, base]

/-- Every byte of the displacement fits for the entire permitted register interval. -/
def rangeDispPointer (pc : Nat) (reg : Reg) (lower upper : Nat)
    (object : ObjectBound) (start : Nat) : Bool :=
  fixedPointerOperand pc &&
    (pointerStoreAt pc).any fun site => match site.kind with
      | .regDisp r d width =>
        decide (r = reg.fin ∧ 0 < width ∧ start ≤ lower + d.toNat ∧
          upper + d.toNat + width ≤ start + object.capacity) &&
          site.alternatives.any (fun alt => alt.caller.isNone && alt.object == object)
      | _ => false

theorem rangeDispLanding {h u reg lower upper object start}
    (ok : rangeDispPointer u.RIP.toNat reg lower upper object start = true)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (base : lower ≤ (u.regValue reg).toNat ∧ (u.regValue reg).toNat ≤ upper) (denotes : object.start.At h start)
    (room : start + object.capacity ≤ 2^64) :
    HoldsAt gateTable h u (ThreadContext.capture u) := by
  unfold rangeDispPointer at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨fixed, ptr⟩ := ok
  let ctx := ThreadContext.capture u
  have operands : HoldsAt operandTable h u ctx := fixedPointerOperand_landing reached fixed
  cases found : pointerStoreAt u.RIP.toNat with
  | none => simp [found] at ptr
  | some site =>
    simp only [found, Option.any_some] at ptr
    cases kind : site.kind <;> simp only [kind, Bool.and_eq_true, decide_eq_true_eq] at ptr <;>
      try contradiction
    case regDisp r d width =>
      obtain ⟨⟨rfl, positive, first, last⟩, alts⟩ := ptr
      obtain ⟨alt, listed, check⟩ := List.any_eq_true.mp alts
      simp only [Bool.and_eq_true, beq_iff_eq] at check
      obtain ⟨noCaller, obj⟩ := check
      obtain ⟨caller, obj'⟩ := alt
      change caller.isNone = true at noCaller
      obtain rfl := Option.isNone_iff_eq_none.mp noCaller
      obtain rfl : obj' = object := obj
      refine pointerLanding (ctx := ctx) found listed operands denotes room
        (b := u.regValue reg + d) (width := width) ?_ ?_ (by simp)
      · rw [kind]
        change some (gpr64 (ctx.install u) reg.fin + d, width) = _
        have installedReg : gpr64 (ctx.install u) reg.fin = u.regValue reg := rfl
        rw [installedReg]
      · have nowrap : (u.regValue reg).toNat + d.toNat < 2^64 := by omega
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt nowrap]
        change start ≤ (u.regValue reg).toNat + d.toNat ∧
          (u.regValue reg).toNat + d.toNat + width ≤ start + obj'.capacity
        omega


def dropPointerTarget (pc : Nat) : Bool :=
  literalDispPointer pc .rdi 0x447ac8 FixedObject.phaseLocals.objectBound Control.phaseSP

theorem dropPointerStep {h s i u es} (on : Control.selected s)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (source : dropPointerSource s.RIP.toNat) (target : dropPointerTarget u.RIP.toNat = true)
    (reg : DropRdiStep s) (step : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) :=
  literalDispLanding target reached (reg source on step) ⟨_, rfl, rfl⟩ (by decide)

/-- The reached instruction boundaries of a closed measured interval. -/
def reachedSlice (lo hi : Nat) : List Nat :=
  (List.range' lo (hi + 1 - lo)).filter ReleasePC.reached

def decryptPointerSources : List Nat := reachedSlice 0x40126f 0x4012a6

def decryptPointerTargets : List Nat :=
  (reachedSlice 0x401270 0x40129b).filter fun pc =>
    rangeDispPointer pc .rax 0x4510c8 0x5510d1 FixedObject.session.objectBound 0x44e040

def zeroPointerSources : List Nat := reachedSlice 0x4030a0 0x4030d6

def zeroPointerTargets : List Nat := reachedSlice 0x4030a5 0x4030c8

def phaseLoopPointerPair (source target : Nat) : Bool :=
  (decryptPointerSources.contains source && decryptPointerTargets.contains target) ||
    (zeroPointerSources.contains source && zeroPointerTargets.contains target)

def bodyScrubLoops : List (Nat × Reg) :=
  [(0x400dca, .rcx), (0x400edf, .rax), (0x40100c, .rax), (0x4010ef, .rax)]

def bodyScrubWordSources (base : Nat) : List Nat := [40, 43, 47, 51, 55, 59, 63].map (base + ·)

def bodyScrubSources (base : Nat) : List Nat :=
  [base + 14, base + 25, base + 33, base + 78] ++ bodyScrubWordSources base

def bodyScrubPointerPair (source target : Nat) : Bool :=
  bodyScrubLoops.any fun (base, reg) => (bodyScrubSources base).contains source &&
    rangeDispPointer target reg 0x4510c0 0x5510d0 FixedObject.session.objectBound 0x44e040

def sessionWipePointerPair (source target : Nat) : Bool :=
  (reachedSlice 0x40108a 0x4010e6).contains source && (reachedSlice 0x401091 0x4010d8).contains target

structure BootRepEntry where
  init : Nat
  source : Nat
  target : Nat
  address : Nat
  deriving DecidableEq

def bootRepEntries : List BootRepEntry := [
  ⟨0x40002d, 0x400039, 0x40003b, 0x408000⟩, ⟨0x400049, 0x400057, 0x40005a, 0x300000⟩,
  ⟨0x40005c, 0x40006a, 0x40006d, 0x22000000⟩, ⟨0x40006f, 0x40007d, 0x400080, 0x32000000⟩,
  ⟨0x400096, 0x4000a4, 0x4000a7, 0x408000⟩]

def bootRepPointerPair (source target : Nat) : Bool :=
  bootRepEntries.any fun b => b.source == source && b.target == target

def exitWipeSource : List Nat := reachedSlice 0x4013b7 0x4013f6
def exitWipeTargets : List Nat := (reachedSlice 0x4013c0 0x4013eb).filter fun pc =>
  rangeDispPointer pc .rax 0x4510c0 0x5510d0 FixedObject.session.objectBound 0x44e040

def exitWipePointerPair (source target : Nat) : Bool :=
  exitWipeSource.contains source && exitWipeTargets.contains target

def pipePointers : List (Nat × Nat) :=
  [(0x400484, 0x400487), (0x400696, 0x400699), (0x403a17, 0x403a1a)]

def takeStoreSources : List Nat := [0x406021, 0x406023, 0x40603f, 0x406043]
def takePtrTargets : List Nat := [0x406023, 0x406027, 0x406043, 0x406046]

def takePointerPair (source target : Nat) : Bool :=
  takeStoreSources.contains source && takePtrTargets.contains target

def padStores : List Nat := [0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0, 0x4033c8, 0x4033d0]
def padStable : List (Nat × Nat) := (0x40339e :: padStores).zip (padStores ++ [0x4033d8])
def padSources : List Nat := [0x40339c, 0x4033d8, 0x4033dc, 0x4033e2] ++ padStable.map Prod.fst
def padPointerPair (source target : Nat) : Bool :=
  padSources.contains source && padStores.contains target

def headPointerPairs : List (Nat × Nat) :=
  [(0x405e84, 0x405f1e), (0x405eac, 0x405fdd), (0x405eb8, 0x405ebc), (0x405ebc, 0x405ebf),
   (0x405ecb, 0x405fdd), (0x405ecb, 0x405ed1), (0x405ed1, 0x405ed5), (0x405edb, 0x405fe3),
   (0x405eec, 0x405fdd), (0x405efd, 0x405f1e), (0x405f10, 0x405ebc), (0x405f16, 0x405fdd),
   (0x405f1c, 0x405ebc), (0x405fd7, 0x405ebc), (0x405fd7, 0x405fdd), (0x405fe1, 0x405fe3),
   (0x405ff4, 0x405ff7)]

/-- Measured pairs handled by the pointer, decoder, encoder, and REP transfer proofs. -/
def knownPointerPair (source target : Nat) : Bool :=
  (sessionRbxSource source && fixedSessionPointer target) ||
    (decide (dropPointerSource source) && dropPointerTarget target) || phaseLoopPointerPair source target ||
    bodyScrubPointerPair source target || sessionWipePointerPair source target ||
    exitWipePointerPair source target || pipePointers.contains (source, target) ||
    (source == 0x40042c && target == 0x40042e) || bootRepPointerPair source target || takePointerPair source target ||
    Decoder.phasePointerEdge source target || padPointerPair source target ||
    headPointerPairs.contains (source, target) || sharedRepEntryPairs.contains (source, target) ||
    (repSelfPCs.contains source && source == target) || formatIndexPairs.contains (source, target) ||
    (source == 0x406577 && target == 0x402eb0) || encoderHeadLiteralPairs.contains (source, target) ||
    encoderIndexPairs.contains (source, target) || (source == 0x402e1c && target == 0x402e24)

end ProvableZdr.Gate.Proof.Pid1Prov

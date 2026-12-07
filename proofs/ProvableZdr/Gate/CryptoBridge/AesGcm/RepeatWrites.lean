import ProvableZdr.Gate.CryptoBridge.AesGcm.Provider
import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatStep
import AesGcm.Proofs.CFG.Lift.Rep

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86Proofs
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

/-- The lifted operation accounts for the full repeated transfer in one effect. -/
def RepeatOp.aggregate (op : RepeatOp) (p : BitVec 64) (r : RamState) : Effect :=
  match op with
  | .movsb => repMovsbEffect p r
  | .movsq => repMovsqEffect p r
  | .stosb => repStosbEffect p r
  | .stosq => repStosqEffect p r

private def rowEffect (op : RepeatOp) (p : BitVec 64) (s : KernelState) : Effect :=
  match op with
  | .movsb => Lift.repMovsStepEffect 8 p 2 s
  | .movsq => Lift.repMovsStepEffect 64 p 3 s
  | .stosb => Lift.repStosStepEffect 8 p 2 s
  | .stosq => Lift.repStosStepEffect 64 p 3 s

private theorem repeat_lookup {p op} (site : (p, op) ∈ repeatSites) (s : KernelState) :
    ((AesGcmBody.table.lookup p).map fun row => row.effect s) = some (rowEffect op (BitVec.ofNat 64 p) s) := by
  simp only [repeatSites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at site
  rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

private theorem repeat_row {p op} (site : (p,op) ∈ repeatSites) {k : KernelState} (pc : k.RIP.toNat = p)
    (i : StepInputs) : ∃ row, AesGcmBody.table.lookup k.RIP.toNat = some row ∧
      row.effect (attemptState k i.bits) = rowEffect op k.RIP (attemptState k i.bits) := by
  obtain rfl := pc.symm
  have found := repeat_lookup site (attemptState k i.bits)
  cases lookup : AesGcmBody.table.lookup k.RIP.toNat with
  | none => rw [lookup] at found; contradiction
  | some row =>
    rw [lookup] at found
    have eq := Option.some.inj found
    have address : BitVec.ofNat 64 k.RIP.toNat = k.RIP :=
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt k.RIP.isLt)
    change row.effect (attemptState k i.bits) = rowEffect op (BitVec.ofNat 64 k.RIP.toNat) (attemptState k i.bits) at eq
    rw [address] at eq
    exact ⟨row, rfl, eq⟩

private theorem repeat_writes {p op} (site : (p,op) ∈ repeatSites) {k : KernelState} (pc : k.RIP.toNat = p)
    (i : StepInputs) : writes k i = (rowEffect op k.RIP (attemptState k i.bits)).writes := by
  obtain ⟨row, found, effect⟩ := repeat_row site pc i
  simp only [writes, BodyTable.writes_of_lookup found, Option.getD_some, effect]

/-- A nonempty iteration uses the decoded process effect at the actual RIP. -/
theorem repeat_nonempty_row {p op} (site : (p,op) ∈ repeatSites) {k : KernelState} (pc : k.RIP.toNat = p)
    (i : StepInputs) (nz : rcx.read k ≠ 0) :
    ∃ row, AesGcmBody.table.lookup k.RIP.toNat = some row ∧
      row.effect (attemptState k i.bits) = op.effect k.RIP (attemptState k i.bits) := by
  obtain ⟨row, found, effect⟩ := repeat_row site pc i
  refine ⟨row, found, effect.trans ?_⟩
  have nonzero : rcx.read (attemptState k i.bits) ≠ 0 := nz
  cases op <;> simp only [rowEffect, RepeatOp.effect, Lift.repMovsStepEffect, Lift.repStosStepEffect, nonzero, ↓reduceIte]

/-- The REP zero rule writes its registers back with their old values in the
release table. These are actual register observations on the paired successor. -/
theorem repeat_zero_row {p op} (site : (p,op) ∈ repeatSites) {k u : KernelState} (pc : k.RIP.toNat = p)
    (i : StepInputs) (zero : rcx.read k = 0)
    (step : (repZeroEffect k.RIP op.bytes.length (attemptState k i.bits)).Holds (clearRep k) (clearRep u)) :
    ∃ row, AesGcmBody.table.lookup k.RIP.toNat = some row ∧
      (row.effect (attemptState k i.bits)).Holds (clearRep k) (clearRep u) := by
  obtain ⟨row, found, effect⟩ := repeat_row site pc i
  refine ⟨row, found, effect ▸ ?_⟩
  have nz : rcx.read (attemptState k i.bits) = 0 := zero
  cases op with
  | stosb | stosq => exact Lift.repStosStepEffect_holds_zero nz step rfl rfl
  | movsb | movsq => exact Lift.repMovsStepEffect_holds_zero nz step rfl rfl rfl

/-- The frozen table records register self-writes at RCX zero. They preserve
all memory while keeping the decoder's exact write list in the frame. -/
theorem repeat_zero_frame {p op} (site : (p,op) ∈ repeatSites) {k u : KernelState}
    (pc : k.RIP.toNat = p) (i : StepInputs) (zero : rcx.read k = 0) (inside : Nat → Prop)
    (ext : u.external = k.external) : FootprintFrame (writes k i) inside k u := by
  rw [repeat_writes site pc i]
  apply FootprintFrame.of_noMem _ _ ext
  have z : rcx.read (attemptState k i.bits) = 0 := zero
  cases op <;> simp [rowEffect, Lift.repMovsStepEffect, Lift.repStosStepEffect, z,
    Write.component, Operand.component, Component.isMem]

/-- Every byte of a nonempty mid-REP iteration belongs to the concrete
aggregate memory operand of the lifted instruction. -/
theorem RepeatOp.iter_covered (op : RepeatOp) (p : BitVec 64) (r : RamState) (j : Nat)
    (remaining : j < (rcx.read r).toNat) {address : BitVec 64} (byte : Nat) (hb : byte < op.storeWidth)
    (pos : address = rdi.read r + BitVec.ofNat 64 (op.storeWidth * j) + BitVec.ofNat 64 byte) :
    ∃ wr ∈ (op.aggregate p r).writes, wr.component.Covers address := by
  let co := Component.mem (rdi.read r) (op.storeWidth * (rcx.read r).toNat)
  have member : co ∈ (op.aggregate p r).components := by
    cases op <;> simp [co, RepeatOp.aggregate, RepeatOp.storeWidth,
      repStosbEffect_components, repStosqEffect_components, repMovsbEffect_components, repMovsqEffect_components]
  obtain ⟨wr, chosen, component⟩ | ⟨_, imp⟩ | imp := Effect.mem_components.mp member
  · refine ⟨wr, chosen, ?_⟩
    rw [component]
    refine ⟨op.storeWidth * j + byte, ?_, ?_⟩
    · cases op <;> simp only [RepeatOp.storeWidth] at hb ⊢ <;> omega
    · rw [pos, BitVec.add_assoc, BitVec.ofNat_add]
  · unfold co at imp; cases imp
  · unfold co at imp; cases imp

/-- Destination, optional source and remaining count after exactly `j`
iterations of the lifted repeat on the separately stepped Linux machine. -/
structure RepeatPosition (op : RepeatOp) (r : RamState) (j : Nat) (k : KernelState) : Prop where
  dst : rdi.read k = rdi.read r + BitVec.ofNat 64 (op.storeWidth * j)
  src : op.sourceWidth ≠ 0 → rsi.read k = rsi.read r + BitVec.ofNat 64 (op.sourceWidth * j)
  count : j + (rcx.read k).toNat = (rcx.read r).toNat

theorem RepeatPosition.start {op r k watch} (cpu : Ascon.AtCPU watch r k) : RepeatPosition op r 0 k := by
  have same : r.GPR = k.GPR := cpu.regs
  have gpr (n : BitVec 5) : (Operand.reg n : Operand 64).read k = (Operand.reg n).read r := by
    simp only [Operand.read, same]
  have zero (x : BitVec 64) (w : Nat) : x + BitVec.ofNat 64 (w * 0) = x := by
    rw [Nat.mul_zero]; exact BitVec.add_zero x
  exact ⟨(gpr 7).trans (zero _ _).symm, fun _ => (gpr 6).trans (zero _ _).symm,
    by simpa only [Nat.zero_add] using congrArg BitVec.toNat (gpr 1)⟩

theorem RepeatPosition.remaining {op r j k} (h : RepeatPosition op r j k) (nz : rcx.read k ≠ 0) :
    j < (rcx.read r).toNat := by
  have pos : 0 < (rcx.read k).toNat := by
    apply Nat.pos_of_ne_zero
    exact fun eq => nz (BitVec.eq_of_toNat_eq eq)
  have count := h.count
  omega

theorem RepeatPosition.next {op r j k u} (h : RepeatPosition op r j k) (p : BitVec 64) (i : StepInputs)
    (nz : rcx.read k ≠ 0) (step : (op.effect p (attemptState k i.bits)).Holds (clearRep k) (clearRep u)) :
    RepeatPosition op r (j + 1) u := by
  have values := step.writes
  have dst : rdi.read u = rdi.read k + BitVec.ofNat 64 op.storeWidth := by
    cases op <;> first | exact values.1 | exact values.2.1
  have cx : rcx.read u = rcx.read k - 1 := by
    cases op <;> first | exact values.2.1 | exact values.2.2.1
  have src (used : op.sourceWidth ≠ 0) : rsi.read u = rsi.read k + BitVec.ofNat 64 op.sourceWidth := by
    cases op <;> first | exact False.elim (used rfl) | exact values.1
  have positive : (1 : BitVec 64) ≤ rcx.read k := by
    change 1 ≤ (rcx.read k).toNat
    exact Nat.pos_of_ne_zero fun eq => nz (BitVec.eq_of_toNat_eq eq)
  refine ⟨?_, ?_, ?_⟩
  · rw [dst, h.dst, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  · intro used
    rw [src used, h.src used, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [cx, BitVec.toNat_sub_of_le positive]
    have count := h.count
    change 1 ≤ (rcx.read k).toNat at positive
    change j + 1 + ((rcx.read k).toNat - 1) = _
    omega

/-- Re-index a nonempty iteration's frame by the six release rows, using the
aggregate's bound only for its destination bytes. -/
theorem repeat_iter_frame {p op} (site : (p,op) ∈ repeatSites) {k u : KernelState}
    (pc : k.RIP.toNat = p) (i : StepInputs) (nonempty : rcx.read k ≠ 0)
    {r : RamState} {j : Nat} (position : RepeatPosition op r j k) (inside : Nat → Prop)
    (bound : ∀ wr ∈ (op.aggregate k.RIP r).writes, ∀ a, wr.component.Covers a → inside a.toNat)
    (effect : (op.effect k.RIP (attemptState k i.bits)).Holds (clearRep k) (clearRep u))
    (exactMem : u.external = (applyWrites k (op.effect k.RIP (attemptState k i.bits)).writes).external)
    (apart : SeparateBacking (LinuxUserProofs.Memory.space k.external)) : FootprintFrame (writes k i) inside k u := by
  have frame := op.iter_frame k.RIP i inside effect exactMem (by
    intro b hb
    obtain ⟨wr, chosen, covers⟩ := op.iter_covered k.RIP r j (position.remaining nonempty) b hb
      (congrArg (· + BitVec.ofNat 64 b) position.dst)
    exact bound _ chosen _ covers) (fun _ _ => apart.noWriteAlias _ _)
  rw [repeat_writes site pc i]
  have nz : rcx.read (attemptState k i.bits) ≠ 0 := nonempty
  cases op <;> simpa only [rowEffect, RepeatOp.effect, Lift.repMovsStepEffect, Lift.repStosStepEffect, nz, ↓reduceIte] using frame

end ProvableZdr.Gate.CryptoBridge.AesGcm

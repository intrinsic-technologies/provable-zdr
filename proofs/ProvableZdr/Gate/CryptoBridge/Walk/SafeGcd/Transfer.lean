import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Facts

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field.Inverse
attribute [local instance] bodyBindings

theorem offsetAdd (base : BitVec 64) {start delta result : BitVec 64} (value : start+delta = result) :
    BitVec.add (base+start) delta = base+result :=
  (BitVec.add_assoc base start delta).trans (congrArg (base + ·) value)

theorem offsetSub (base : BitVec 64) {start delta result : BitVec 64} (value : start+(-delta) = result) :
    BitVec.sub (base+start) delta = base+result := by
  change (base+start)-delta = base+result
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,value]

structure Slice where
  area : Area
  offset : Nat
  bytes : Nat
  deriving DecidableEq

def Slice.addr (entry : RamState) (d : Slice) := d.area.base entry + BitVec.ofNat 64 d.offset

structure Changes where
  regs : List (BitVec 5)
  store : Option Slice

def Changes.allows (c : Changes) (s : RamState) : Component → Prop
  | .reg r => r ∈ c.regs
  | .mem a n => ∃ d, c.store = some d ∧ a = d.addr s ∧ n = d.bytes
  | .flags | .rip => True
  | _ => False

def Changes.writes (c : Changes) (s : RamState) : List Write → Prop
  | [] => True
  | w :: rest => c.allows s w.component ∧ c.writes s rest

theorem Changes.component {c : Changes} {entry : RamState} {eff : Effect} (ok : c.writes entry eff.writes)
    {item : Component} (member : item ∈ eff.components) : c.allows entry item := by
  rcases Effect.mem_components.mp member with ⟨wr,hw,rfl⟩ | ⟨_,rfl⟩ | rfl
  · have get {ws} (h : c.writes entry ws) (mem : wr ∈ ws) : c.allows entry wr.component := by
      induction ws with
      | nil => cases mem
      | cons a ws ih =>
        rcases List.mem_cons.mp mem with rfl | rest
        · exact h.1
        · exact ih h.2 rest
    exact get ok hw
  · trivial
  · trivial

def Changes.keeps (c : Changes) : Place → Bool
  | .reg n => !(c.regs.contains n)
  | .slot d => match c.store with
    | none => true
    | some loc => decide (d+8 ≤ 712 ∧ loc.area.writes = true ∧ loc.offset+loc.bytes ≤ loc.area.size ∧
        (loc.area ≠ .stack ∨ d+8 ≤ loc.offset ∨ loc.offset+loc.bytes ≤ d))

theorem Changes.read {c : Changes} {s r t : RamState} {b} (pre : SafeGcdPre s b)
    {eff : Effect} (held : eff.Holds r t) (allowed : c.writes s eff.writes) (p : Place)
    (kept : c.keeps p = true) : p.read s t = p.read s r := by
  cases p with
  | reg n =>
    apply keepReg held
    intro gone
    have yes : n ∈ c.regs := c.component allowed gone
    simp [keeps,yes] at kept
  | slot d =>
    apply keepSlot held
    intro i hi comp member hit
    have which := c.component allowed member
    cases comp <;> try exact hit.elim
    obtain ⟨loc,store,rfl,rfl⟩ := which
    simp only [keeps,store,decide_eq_true_eq] at kept
    obtain ⟨fits,edit,span,away⟩ := kept
    exact slotAway pre fits span edit (fun same => away.resolve_left (not_not_intro same)) i hi hit

/-- Transport every saved word and pointer needed at a successor. A row
explicitly derives the facts it changes. The remaining facts follow from its
decoded write components and the disjoint output and stack regions. -/
theorem Facts.transfer {before added after : Facts} {c : Changes} {s r t : RamState} {b} (pre : SafeGcdPre s b)
    {eff : Effect} (held : eff.Holds r t) (writes : c.writes s eff.writes)
    (old : before.Hold s r) (changed : added.Hold s t)
    (cover : ∀ f ∈ after, f ∈ added ∨ f ∈ before ∧ c.keeps f.1 = true) : after.Hold s t := by
  intro f hf
  rcases cover f hf with new | ⟨prev,kept⟩
  · exact changed f new
  · exact (c.read pre held writes f.1 kept).trans (old f prev)

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk

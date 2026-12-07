import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransfer
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept

/-- The top frame of a non-root function names its measured incoming CALL. -/
theorem selectedCaller {h s w callee} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (reached : ReleasePC.reached s.RIP.toNat = true)
    (ip : fnOf s.RIP.toNat = callee) (notRoot : callee ∉ rootFns) :
    ∃ f, (callStack h).head? = some f ∧
      (f.edge.before.RIP.toNat, .call callee f.continuation.toNat) ∈ successors := by
  have top := (fnTop_of_parts inv (parts_of_src src) (past_of_src src)).selected sel reached
  rw [ip] at top
  cases cs : callStack h with
  | nil => rw [cs] at top; exact (notRoot top).elim
  | cons f rest =>
    rw [cs] at top
    have member : f ∈ callStack h := cs ▸ List.mem_cons_self
    have target : Sub.Kept.callTarget (Sub.Pid1Stack.callPC f) = some callee := top
    obtain ⟨p, pt, direct⟩ := frame_flow inv member
    have cont := (frame_fn inv member).choose_spec.2.2
    have same := Option.some.inj (pt.symm.trans target)
    rw [same, ← cont] at direct
    exact ⟨f, rfl, direct⟩

private theorem frameGuard {h u f pc ret} (first : (callStack h).head? = some f)
    (atSite : f.edge.before.RIP.toNat = pc) (atRet : f.continuation.toNat = ret)
    (slot : f.slot.toNat + 8 ≤ 0x554728) (live : LiveFrames h u) :
    (returnGuard 0 (pc, ret)).Holds h u (ThreadContext.capture u) := by
  have index : (callStack h)[0]? = some f := by
    obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp first
    rw [eq]
    rfl
  have member := List.mem_of_getElem? index
  have addr : (f.slot.toNat : Int) = (f.edge.before.regValue .rsp).toNat - 8 := by
    change (((f.edge.before.regValue .rsp - 8).toNat : Nat) : Int) = _
    change (f.edge.before.regValue .rsp - 8).toNat + 8 ≤ 0x554728 at slot
    bv_omega
  apply returnGuard_iff.mpr
  refine ⟨f, f.slot.toNat, index, atSite, addr, ?_⟩
  have ripSmall := f.continuation.isLt
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  have noWrap : (f.slot + BitVec.ofNat 64 j).toNat = f.slot.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega : f.slot.toNat + j < 2^64)]
  rw [← noWrap, ← atRet]
  exact live f member j hj

/-- An ordinary instruction keeps the top caller's return guard. -/
theorem callerGuard_after {h s w i u es f pc ret} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (first : (callStack h).head? = some f) (atSite : f.edge.before.RIP.toNat = pc)
    (atRet : f.continuation.toNat = ret) (keeps : gateKeepsFrames s.RIP.toNat = true)
    (step : Engine.step P s (.run i) = .next u es) :
    (returnGuard 0 (pc, ret)).Holds (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have same : callStack (h ++ [e]) = callStack h := by
    rw [callStack_snoc, stackChange_of_keepPC (e := e) keeps]; rfl
  have live := (Sub.Pid1Stack.stack_step_of_source inv src step).1
  obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp first
  have member : f ∈ callStack h := eq ▸ List.mem_cons_self
  have slot := (Sub.Pid1Stack.frame_slot_bounds inv (fun split => (src.past split).1.2.pid1Frames.2.1) member).2
  exact frameGuard (same.symm ▸ first) atSite atRet slot live

open X86.Syntax WriteCensus

def argumentDispPointer (pc : Nat) (reg : Reg) (call : Nat × Nat) (offset size : Nat) : Bool :=
  fixedPointerOperand pc && (pointerStoreAt pc).any fun site => match site.kind with
    | .regDisp r d width => decide (r = reg.fin ∧ 0 < width ∧ d.toNat + width ≤ size) &&
      site.alternatives.any (fun alt => alt.caller == some call &&
        alt.object == ⟨⟨.argument 0 call.1 .rsp, offset⟩, size⟩)
    | _ => false

theorem argumentDispLanding {h u reg call offset size a}
    (ok : argumentDispPointer u.RIP.toNat reg call offset size = true)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (value : (u.regValue reg).toNat = a)
    (bounds : a + size ≤ 2^64)
    (origin : (⟨.argument 0 call.1 .rsp, offset⟩ : Slot).At h a)
    (guard : (returnGuard 0 call).Holds h u (ThreadContext.capture u)) :
    HoldsAt gateTable h u (ThreadContext.capture u) := by
  simp only [argumentDispPointer, Bool.and_eq_true] at ok
  obtain ⟨fixed, ptr⟩ := ok
  cases found : pointerStoreAt u.RIP.toNat with
  | none => simp [found] at ptr
  | some site =>
    simp only [found, Option.any_some] at ptr
    cases kind : site.kind <;> simp only [kind, Bool.and_eq_true, decide_eq_true_eq] at ptr <;>
      try contradiction
    case regDisp r d width =>
      obtain ⟨⟨rfl, positive, fits⟩, alts⟩ := ptr
      obtain ⟨alt, listed, part⟩ := List.any_eq_true.mp alts
      simp only [Bool.and_eq_true, beq_iff_eq] at part
      obtain ⟨caller, object⟩ := part
      let ctx := ThreadContext.capture u
      have room : a + alt.object.capacity ≤ 2^64 := by rw [object]; exact bounds
      refine pointerLanding (ctx := ctx) found listed (fixedPointerOperand_landing reached fixed)
        (object ▸ origin) room (b := u.regValue reg + d) (width := width) ?_ ?_ ?_
      · rw [kind]
        rfl
      · rw [BitVec.toNat_add, value]
        rw [object]
        have noWrap : a + d.toNat < 2^64 := by omega
        rw [Nat.mod_eq_of_lt noWrap]
        change a ≤ a + d.toNat ∧ a + d.toNat + width ≤ a + size
        omega
      · rw [caller]
        intro c hit
        obtain rfl := List.mem_singleton.mp hit
        exact guard

end ProvableZdr.Gate.Proof.Pid1Prov

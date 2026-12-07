import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.LoadWindow
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Reach

/-! # The step into a residue PC comes from a known PC

`RunAfter.prev_of_into`: if every step-spec row whose PC is outside `srcs` has no successor in
`targets` (`notInto`, one kernel check over `All.allEntries`), and no CALL row's continuation is in
`targets` (`contNotInto`), then a run whose successor PC is in `targets` started at a PC in `srcs`.
The same argument as `switch_prev`, for any pair of lists. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup Census

/-- A step-spec row outside `srcs` has no successor in `targets`. -/
def notInto (srcs targets : List Nat) (p : BitVec 64 × StepKind) : Bool :=
  let pc := p.1.toNat
  if srcs.contains pc then true
  else
    match p.2 with
    | .sys => true
    | .ord _ np =>
      match np with
      | .fall nxt => !targets.contains nxt.toNat
      | .branch tgt none => !targets.contains tgt.toNat
      | .branch tgt (some fl) => !targets.contains tgt.toNat && !targets.contains fl.toNat
      | .callDirect tgt => !targets.contains tgt.toNat
      | .callIndirect tgt => !targets.contains tgt.toNat
      | .rep fl => !targets.contains pc && !targets.contains fl.toNat
      | .switch j => (List.range j.count).all fun k =>
          !targets.contains (rodataTarget (j.offset + 8 * k)).toNat
      | .ret => true

/-- No CALL row's continuation is in `targets`. -/
def contNotInto (targets : List Nat) (p : BitVec 64 × StepKind) : Bool :=
  match p.2 with
  | .ord (.callPush n) _ => !targets.contains (p.1.toNat + n)
  | _ => true

private theorem not_in {targets : List Nat} {n : Nat} (h : (!targets.contains n) = true) :
    n ∉ targets := by
  intro m
  simp at h
  exact h m

/-- A run into `targets` starts in `srcs`. -/
theorem RunAfter.prev_of_into {h s w i u} (r : RunAfter h s w i u) {srcs targets : List Nat}
    (rows : All.allEntries.all (notInto srcs targets) = true)
    (conts : All.allEntries.all (contNotInto targets) = true)
    (intoT : u.RIP.toNat ∈ targets) : s.RIP.toNat ∈ srcs := by
  apply Classical.byContradiction
  intro out
  have off : srcs.contains s.RIP.toNat = false := by
    cases c : srcs.contains s.RIP.toNat with
    | false => rfl
    | true => exact (out (List.contains_iff_mem.mp c)).elim
  have pcS := Census.gate_reached_of_gateInstruction r.gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached pcS
  have spec := specFn r.inv r.on rfl r.step
  have ok := List.all_eq_true.mp rows _ mem
  simp only [notInto, off, Bool.false_eq_true, ↓reduceIte] at ok
  apply (show u.RIP.toNat ∉ targets from ?_) intoT
  cases kind with
  | sys =>
    obtain ⟨_, _, _, _, issued, _⟩ := spec
    exact (r.ordinary issued.site).elim
  | ord se np =>
    obtain ⟨_, _, next⟩ := spec
    cases np with
    | fall n =>
      rw [next.1]
      exact not_in ok
    | branch t fo =>
      obtain ⟨_, _, _, _, dest⟩ := next
      cases fo with
      | none =>
        rcases dest with d | ⟨_, bad, _⟩
        · rw [d]; exact not_in ok
        · cases bad
      | some fl =>
        simp only [Bool.and_eq_true] at ok
        rcases dest with d | ⟨_, same, d, _⟩
        · rw [d]; exact not_in ok.1
        · cases same
          rw [d]; exact not_in ok.2
    | callDirect t =>
      rw [next.1]; exact not_in ok
    | callIndirect t =>
      rw [next.1]; exact not_in ok
    | rep fl =>
      simp only [Bool.and_eq_true] at ok
      rcases next.2.2.2 with d | d
      · rw [d]; exact not_in ok.1
      · rw [d]; exact not_in ok.2
    | switch j =>
      obtain ⟨hripJ, hbound⟩ := next
      have hlt := r.src.extra.stack.toSS.switch.bound r.on j hripJ
      rw [(hbound hlt).1]
      exact not_in (List.all_eq_true.mp ok _ (List.mem_range.mpr hlt))
    | ret =>
      have frOk := List.all_eq_true.mp FrameTable.allEntries_frameOk _ mem
      simp only [FrameTable.entryFrameOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at frOk
      have good : FrameTable.frameOf s.RIP.toNat = .rel 0 .main ∨
          FrameTable.frameOf s.RIP.toNat = .rel 0 .shared ∨
          FrameTable.frameOf s.RIP.toNat = .phaseEpi 0 := by
        rcases frOk.2 with (m | sh) | ⟨_, e⟩
        · exact .inl m
        · exact .inr (.inl sh)
        · exact .inr (.inr e)
      have shownS := Control.activeContext r.on.1 r.on.2
      obtain ⟨f, tail, hcs, hrsp, _⟩ :=
        Sub.Pid1Stack.ret_top (r.src.extra.stack.toSS.visible _ shownS) good
      have hrsp' : stackPtr s = f.slot := hrsp
      have member : f ∈ callStack h := hcs ▸ List.mem_cons_self
      have top : stackTop s = f.continuation :=
        (r.src.extra.liveFrames f member).stackTop_eq r.on hrsp'
      rw [next.2.trans top]
      obtain ⟨np', row⟩ := Sub.Pid1Stack.frame_row r.inv member
      obtain ⟨_, _, _, cont⟩ := Sub.Kept.frame_fn r.inv member
      have outside := List.all_eq_true.mp conts _ row
      simp only [contNotInto] at outside
      rw [cont]
      exact not_in outside

/-- A run into the single PC `q` starts at the single PC `p`. -/
theorem RunAfter.prev_at {h s w i u} (r : RunAfter h s w i u) {p q : Nat}
    (rows : All.allEntries.all (notInto [p] [q]) = true)
    (conts : All.allEntries.all (contNotInto [q]) = true)
    (small : p < 2 ^ 64) (at_ : u.RIP.toNat = q) : s.RIP = BitVec.ofNat 64 p := by
  have m := r.prev_of_into rows conts (by rw [at_]; exact List.mem_singleton_self q)
  rw [List.mem_singleton] at m
  apply BitVec.eq_of_toNat_eq
  rw [m]
  exact (Nat.mod_eq_of_lt small).symm

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

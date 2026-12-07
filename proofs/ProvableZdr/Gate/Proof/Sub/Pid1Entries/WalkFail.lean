import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkCalm
import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival

/-! # The read-section walk: the jumps to the fail entry

Five conditional jumps of the read section lead to the fail entry `0x40105c`: the state check
(`0x400d1b`) and the kind checks of the four arms (`0x400d2c`, `0x400da2`, `0x400e83`,
`0x400fb2`). At each of them the walk's clause holds `Done`: a complete frame has been read
since the last record-point visit, and `r14` holds a length the monitor accepts there. The jump
keeps the registers and the kernel data, so after it the trail still holds, with the same `r14`
and with no child outstanding.

Both theorems take the walk's invariant at every reached state as a hypothesis. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Contracts.Wire

/-- The five jumps of the read section to the fail entry. -/
def failJumps : List (BitVec 64 × JumpForm) := [
  (0x400d1b, .jcc32 7 0x0000033b),
  (0x400d2c, .jcc32 5 0x0000032a),
  (0x400da2, .jcc32 5 0x000002b4),
  (0x400e83, .jcc32 5 0x000001d3),
  (0x400fb2, .jcc32 5 0x000000a4)]

set_option maxRecDepth 16384 in
private theorem failJumps_valid :
    failJumps.all (fun p =>
      decide (0x400000 ≤ p.1.toNat) && decide (p.1.toNat < 0x407000) && p.2.check p.1) = true := by
  decide +kernel

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

theorem zeros_size (n : Nat) : (zeros n).size = n := by
  simp [zeros, ByteArray.size]

/-- At a selected source of the fail entry, from the walk at that state: the trail, the
completed frame, and the jump. -/
theorem fail_source_on {h s} (walk : Walk h s) (active : Control.selected s)
    (src : s.RIP.toNat ∈ [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2]) :
    ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧ Done h0 h s (Machine.ThreadContext.capture s) ∧
      ∃ f, (s.RIP, f) ∈ failJumps := by
  have vis := walk.visible _ (Control.activeContext active.1 active.2)
  change Vis s.RIP.toNat h s (Machine.ThreadContext.capture s) at vis
  simp only [List.mem_cons, List.not_mem_nil, or_false] at src
  rcases src with pc | pc | pc | pc | pc <;> rw [pc] at vis <;> unfold Vis at vis
  · rw [show locTable.lookup 0x400d1b = some .stateJa from by decide] at vis
    obtain ⟨h0, s0, w0, trail, clause⟩ := vis
    simp only [Clause] at clause
    have rip : s.RIP = 0x400d1b := BitVec.eq_of_toNat_eq pc
    exact ⟨h0, s0, w0, trail, clause.1.done, .jcc32 7 0x0000033b, by rw [rip]; simp [failJumps]⟩
  · rw [show locTable.lookup 0x400d2c = some .attestJne from by decide] at vis
    obtain ⟨h0, s0, w0, trail, clause⟩ := vis
    simp only [Clause] at clause
    have rip : s.RIP = 0x400d2c := BitVec.eq_of_toNat_eq pc
    exact ⟨h0, s0, w0, trail, clause.1.done, .jcc32 5 0x0000032a, by rw [rip]; simp [failJumps]⟩
  · rw [show locTable.lookup 0x400da2 = some .weightsJne from by decide] at vis
    obtain ⟨h0, s0, w0, trail, clause⟩ := vis
    simp only [Clause] at clause
    have rip : s.RIP = 0x400da2 := BitVec.eq_of_toNat_eq pc
    exact ⟨h0, s0, w0, trail, clause.1.done, .jcc32 5 0x000002b4, by rw [rip]; simp [failJumps]⟩
  · rw [show locTable.lookup 0x400e83 = some .reqJne from by decide] at vis
    obtain ⟨h0, s0, w0, trail, clause⟩ := vis
    simp only [Clause] at clause
    have rip : s.RIP = 0x400e83 := BitVec.eq_of_toNat_eq pc
    exact ⟨h0, s0, w0, trail, clause.1.done, .jcc32 5 0x000001d3, by rw [rip]; simp [failJumps]⟩
  · rw [show locTable.lookup 0x400fb2 = some .loadJne from by decide] at vis
    obtain ⟨h0, s0, w0, trail, clause⟩ := vis
    simp only [Clause] at clause
    have rip : s.RIP = 0x400fb2 := BitVec.eq_of_toNat_eq pc
    exact ⟨h0, s0, w0, trail, clause.1.done, .jcc32 5 0x000000a4, by rw [rip]; simp [failJumps]⟩

/-- One of the five jumps keeps the kernel data and the registers, and is calm, from the
machine invariant at its source. -/
theorem fail_jump_on {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    {f : JumpForm} (mem : (s.RIP, f) ∈ failJumps) :
    Calm h ⟨s, .run i, u, es⟩ ∧ u.GPR = s.GPR := by
  have ok := List.all_eq_true.mp failJumps_valid (s.RIP, f) mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨lo, hi⟩, checked⟩ := ok
  obtain ⟨ext, regs, _⟩ := f.step inv.endpoint.refined.machine active lo hi checked step
  exact ⟨Calm.run_ext mi active step ext, regs⟩

/-- A read-site jump to the fail entry arrives after a record-point visit, with a length the
monitor accepts there in `r14`, from the walk and the machine invariant at the jump's source.
The facts hold after the jump whether or not it is taken. -/
theorem failArrival_on {h s w i u es} (inv : Invariant installed h s w) (walk : Walk h s)
    (mi : MachineInv s) (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (src : s.RIP.toNat ∈ [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2]) :
    ∃ h0 s0 w0, ∃ (tag : UInt8) (body : ByteArray),
      Since h0 s0 w0 (h ++ [⟨s, .run i, u, es⟩]) u ∧
      lengthOk (monAt installed h0).session.phase tag body.size = true ∧
      u.regValue .r14 = BitVec.ofNat 64 body.size := by
  obtain ⟨h0, s0, w0, trail, done, f, mem⟩ := fail_source_on walk active src
  obtain ⟨calm, regs⟩ := fail_jump_on inv mi active step mem
  obtain ⟨_, _, ⟨tag, n, ok, len⟩, _⟩ := done
  refine ⟨h0, s0, w0, tag, zeros n, Since.calm (e := ⟨s, .run i, u, es⟩) trail.since calm, ?_, ?_⟩
  · rw [zeros_size]
    exact ok
  · rw [zeros_size, ← len]
    change (Machine.ThreadContext.capture u).get .r14 = (Machine.ThreadContext.capture s).get .r14
    simp only [Machine.ThreadContext.get, Machine.ThreadContext.capture, regs]

/-- A read-site jump to the fail entry arrives after a record-point visit, with a length the
monitor accepts there in `r14`. The landing PC is not used: the facts hold after the jump
whether or not it is taken. -/
theorem failArrival_of_walk (p : Premises)
    (walk : ∀ {h s w}, Invariant installed h s w → Walk h s) :
    ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
      Engine.step P s (.run i) = .next u es → u.RIP = 0x40105c →
      s.RIP.toNat ∈ [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2] →
      ∃ h0 s0 w0, ∃ (tag : UInt8) (body : ByteArray),
        Since h0 s0 w0 (h ++ [⟨s, .run i, u, es⟩]) u ∧
        lengthOk (monAt installed h0).session.phase tag body.size = true ∧
        u.regValue .r14 = BitVec.ofNat 64 body.size :=
  fun inv active step _ src => failArrival_on inv (walk inv) (p.machine inv) active step src

/-- No child is outstanding when the read site jumps to the fail entry, from the walk and the
machine invariant at the jump's source. -/
theorem failNoChild_on {h s w i u es} (inv : Invariant installed h s w) (walk : Walk h s)
    (mi : MachineInv s) (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (src : s.RIP.toNat ∈ [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2]) :
    outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none := by
  obtain ⟨h0, s0, w0, trail, _, f, mem⟩ := fail_source_on walk active src
  exact (fail_jump_on inv mi active step mem).1.child trail.noChild

/-- No child is outstanding when the read site jumps to the fail entry. -/
theorem failNoChild_of_walk (p : Premises)
    (walk : ∀ {h s w}, Invariant installed h s w → Walk h s) :
    ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
      Engine.step P s (.run i) = .next u es → u.RIP = 0x40105c →
      s.RIP.toNat ∈ [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2] →
      outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none :=
  fun inv active step _ src => failNoChild_on inv (walk inv) (p.machine inv) active step src

end ProvableZdr.Gate.Proof.Pid1Entries

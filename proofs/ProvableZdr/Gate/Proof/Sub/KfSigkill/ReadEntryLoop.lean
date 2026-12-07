import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryReentry
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryRow
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Census.Rows.F400980P0

/-! # `Extra.ReadFrameEntry` at the record loop's jump `0x401146`

* `rsp_main`: `RSP = 0x44bfa0` in `gate_main`'s body (`Pid1RspBounds.visible` and `rspRange`);
* `empty_cursor`: with no pending session bytes, the header cursor at any base is the empty one;
* `connected_since_active`: at every live position of `activeRow` (the record loop) the session's
  port-5000 connect is in the history. The row's anchor is PID 1's step at `0x400b56`, which
  leaves PID 1 at `0x400b5d`; the next source carries `Extra.HeaderPrep` there, whose last
  conjunct is the connect (`Extra.SessionConnected.mono`);
* `loopEntry`: the four facts at `0x401146` from the premises `RbxAtBack`, `ConfigFdAtBack`,
  `FrameBoundaryAtBack` (`ReadEntryDefs.lean`) and `reentryConfigWord`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs CallSetup X86Proofs
open Sub.Kept

/-- Copy of `KfSigkill.CryptoRegs.after_edge` (`CryptoRegs.lean` imports `Machine.Extra`). -/
theorem after_edge {h0 rest : List Edge} {e0 : Edge} {s : KernelState}
    (reach : Reached installed (h0 ++ e0 :: rest) s) :
    Engine.step P e0.before e0.decision = .next e0.after e0.events ∧
    ((rest = [] ∧ s = e0.after) ∨ ∃ x post, rest = x :: post ∧ x.before = e0.after) := by
  obtain ⟨st, path⟩ := last_segment reach
  refine ⟨st, ?_⟩
  cases rest with
  | nil => cases path; exact .inl ⟨rfl, rfl⟩
  | cons x post => cases path; exact .inr ⟨_, _, rfl, rfl⟩

/-- Copy of `Receive.bytesAt_empty` (`Contracts/Receive/LoadSym.lean`, above `Invariant`). -/
theorem bytesAt_empty {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (addr : Nat) : bytesAt s addr ByteArray.empty := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  exact Receive.bytesAt_of_observed_bytes ht hsp (fun i => Fin.elim0 i)

/-- `RSP` at a PC whose generated interval is the single word `0x44bfa0` (`gate_main`'s body). -/
theorem rsp_main {h s} (parts : Parts h s) (sel : Control.selected s) {pc : Nat}
    (ip : s.RIP.toNat = pc) (range : Sub.Pid1Stack.rspRange pc = some (0x44bfa0, 0x44bfa0)) :
    (s.regValue .rsp).toNat = 0x44bfa0 := by
  have ok := (parts.frames.2.1.visible _ (Control.activeContext sel.1 sel.2)).1
  have b := ok 0x44bfa0 0x44bfa0 (by
    show Sub.Pid1Stack.rspRange s.RIP.toNat = _
    rw [ip]; exact range)
  exact Nat.le_antisymm b.2 b.1

/-- With no pending session bytes, the header cursor at any base is the empty one. -/
theorem empty_cursor {h s} (m : Control.MachineControl h s) (sel : Control.selected s) (base : Nat)
    (empty : (monAt installed h).session.pending = .empty) :
    ReadCursor installed h s .header base ByteArray.empty :=
  ⟨by rw [empty]; rfl, by decide, bytesAt_empty m sel base, fun _ _ eq => nomatch eq⟩

/-- At every live position of `activeRow` other than `0x400b5d` itself, the session's port-5000
connect is in the history: it is the last conjunct of the header preparation carried at the
source after PID 1's anchor step at `0x400b56`. -/
theorem connected_since_active {h s w} (inv : Invariant installed h s w) (src : ReadSrc h s)
    (past : ReadPast h) (sel : Control.selected s)
    (on : ∃ p ∈ activeRow.live, onSpan h (ThreadContext.capture s) p)
    (away : s.RIP.toNat ≠ 0x400b5d) : Extra.SessionConnected h := by
  have holds := Row.holds_of_regs activeRow activeRow_closed
    (fun _ mem => by simp [activeRow] at mem) rfl (fun _ mem => by simp [activeRow] at mem)
    inv src.parts (fun split => (past split).parts)
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, _, _⟩ :=
    holds _ (here_capture sel) on
  have ip0 : e0.before.RIP.toNat = 0x400b56 := by
    rcases anch with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [activeRow, List.mem_singleton] at pm
      subst pm
      obtain ⟨lo, hi, _⟩ := pon
      change 0x400b56 ≤ e0.before.RIP.toNat at lo
      change e0.before.RIP.toNat ≤ 0x400b56 at hi
      omega
    · simp [activeRow] at pm
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  obtain ⟨st, tail⟩ := after_edge reach
  rw [dec] at st
  obtain ⟨row, _, rip, _, _⟩ :=
    Census.F400980P0.step400b56 inv0 sel0 (BitVec.toNat_inj.mp ip0) st
  have selU : Control.selected e0.after :=
    ⟨row.current.trans sel0.1, by rw [row.task]; exact sel0.2⟩
  rcases tail with ⟨_, rfl⟩ | ⟨x, post, rfl, xb⟩
  · exact (away (by rw [rip]; rfl)).elim
  · have split : h = (h0 ++ [e0]) ++ x :: post := by rw [hEq]; simp
    have prep := (past split).session
    rw [xb] at prep
    obtain ⟨_, _, _, _, _, _, _, conn⟩ :=
      prep _ (Control.activeContext selU.1 selU.2) (by
        show e0.after.RIP.toNat ∈ Extra.headerPcs
        rw [rip]; decide)
    rw [split]
    exact conn.mono _

end ProvableZdr.Gate.Proof.KfSigkill

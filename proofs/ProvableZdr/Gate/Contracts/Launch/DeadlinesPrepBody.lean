import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepFormat
import ProvableZdr.Gate.Contracts.Launch.DeadlinesForward

/-! # Write, buffer-wipe, input-pipe close, and pre-clock stages (`0x403370..0x4036db`)

Completes the forward simulation of request preparation from `0x402bdf` to `ReleasePC.clock = 0x4036db`:
* `WriteSetupState`: `0x403370..0x403379` (argument setup + `call 0x400160` for `write(fd0, buf, len)`).
* `InWritePre` / `InWritePending` / `InWriteRet`: `f_400160` syscall wrapper, kernel reply (never
  blocking, never `-4`, splitting cleanly into `failed = true` with `StartingPost` vs `failed = false`
  with `rax = count`), and wrapper `ret` back to `0x40337e`.
* `PostWriteState`: `0x40337e..0x40339a` (deterministic `failed : Bool` status flags -> `cl = failed`).
* `WipeCloseState`: `0x40339c..0x403409` (7-byte-stride zero wipe preserving `Pipe0CloseSlot`,
  `failed = true` jump to `0x4036ab`, `failed = false` load `fd0` + store `-1` + `call 0x400220`).
* `InClosePre` / `InClosePending` / `InCloseRet`: `f_400220` syscall wrapper, kernel reply setting
  `q.inputClosed = true` (`StartingPost.of_closed`), and wrapper `ret` back to `0x40340e`.
* `ToClockState`: `0x40340e..0x403415`, `0x4036a8..0x4036d3`, exiting at `0x4036d3` (`lea rdi, [rsp+0x1e0]`)
  to `0x4036db` with `Solo pid1`, `NoPrepFrames`, and `DeadlinesEntryCut`.

Combines `PipeStage`, `FormatStage`, and these post-format stages into `PrepStage` and proves
`prepStage_step` across all accepted engine decisions. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CryptoBridge CallSetup

/-! ## Stage predicates (`0x403370..0x4036d3`) -/

/-- Argument setup and call to `write(fd0, 0x447bb0, r13)` at `0x403370..0x403379`. -/
structure WriteSetupState (h : List Edge) (s : KernelState) : Prop where
  solo : Solo pid1 s
  nf : NoPrepFrames h
  inPCs : s.RIP ∈ ([0x403370, 0x403373, 0x403376, 0x403379] : List (BitVec 64))
  rbx : s.regValue .rbx = 0x44e040
  rsp : s.regValue .rsp = 0x4479d0
  r12 : s.regValue .r12 = 0x447bb0
  r13Pos : 1 ≤ (s.regValue .r13).toNat ∧ (s.regValue .r13).toNat ≤ 0x3fe
  p3 : ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0Slot s id0 fd0 ∧
    s.regValue .rbp = BitVec.ofNat 64 fd0 ∧
    (s.RIP ∈ ([0x403373, 0x403376, 0x403379] : List (BitVec 64)) →
      s.regValue .rdi = BitVec.ofNat 64 fd0)
  hrsi : s.RIP ∈ ([0x403376, 0x403379] : List (BitVec 64)) → s.regValue .rsi = 0x447bb0
  hrdx : s.RIP = 0x403379 → s.regValue .rdx = s.regValue .r13

/-- Post-`write` status evaluation at `0x40337e..0x40339a`, parameterized by `failed : Bool`. -/
structure PostWriteState (failed : Bool) (h : List Edge) (s : KernelState) : Prop where
  solo : Solo pid1 s
  nf : NoPrepFrames h
  inPCs : s.RIP ∈ ([0x40337e, 0x403382, 0x403384, 0x403387, 0x40338a, 0x40338d, 0x403390,
    0x403392, 0x403394, 0x403397, 0x40339a] : List (BitVec 64))
  rbx : s.regValue .rbx = 0x44e040
  rsp : s.regValue .rsp = 0x4479d0
  mon : if failed then StartingPost h else ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0CloseSlot s id0 fd0
  hr13Pos : s.RIP ∈ ([0x40337e, 0x403382, 0x403384, 0x403387, 0x40338a] : List (BitVec 64)) →
    1 ≤ (s.regValue .r13).toNat ∧ (s.regValue .r13).toNat ≤ 0x3fe
  hrax : s.RIP ∈ ([0x40337e, 0x403382, 0x403384, 0x403387, 0x40338a] : List (BitVec 64)) →
    if failed then (s.regValue .rax).msb = true ∧ s.regValue .rax ≠ BitVec.ofInt 64 (-4)
    else s.regValue .rax = s.regValue .r13
  h382 : s.RIP = 0x403382 → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false
  h387 : s.RIP = 0x403387 → condHolds 14 (StatusFlags.ofRFLAGS s.RFLAGS) = failed
  hdl : s.RIP ∈ ([0x40338a, 0x40338d, 0x403390] : List (BitVec 64)) →
    (s.regValue .rdx).extractLsb' 0 8 = if failed then 1 else 0
  h38d : s.RIP = 0x40338d → condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS) = failed
  hr13Zero : s.RIP ∈ ([0x40338d, 0x403390, 0x403392, 0x403394, 0x403397] : List (BitVec 64)) →
    failed = false → s.regValue .r13 = 0
  hcl : s.RIP ∈ ([0x403390, 0x403392, 0x403394, 0x403397, 0x40339a] : List (BitVec 64)) →
    (s.regValue .rcx).extractLsb' 0 8 = if failed then 1 else 0
  h392 : s.RIP = 0x403392 → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = !failed
  hfall : s.RIP ∈ ([0x403394, 0x403397, 0x40339a] : List (BitVec 64)) → failed = false
  h39a : s.RIP = 0x40339a → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true

/-- Buffer zero-wipe and conditional `close(fd0)` setup at `0x40339c..0x403409`. -/
structure WipeCloseState (failed : Bool) (h : List Edge) (s : KernelState) : Prop where
  solo : Solo pid1 s
  nf : NoPrepFrames h
  inPCs : s.RIP ∈ ([0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0,
    0x4033c8, 0x4033d0, 0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7, 0x4033e9,
    0x4033ef, 0x4033f6, 0x403400, 0x403403, 0x403409] : List (BitVec 64))
  rbx : s.regValue .rbx = 0x44e040
  rsp : s.regValue .rsp = 0x4479d0
  hcl : s.RIP ∈ ([0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0,
    0x4033c8, 0x4033d0, 0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7] : List (BitVec 64)) →
    (s.regValue .rcx).extractLsb' 0 8 = if failed then 1 else 0
  h39e : s.RIP = 0x40339e → s.regValue .rax = 0
  hloop : s.RIP ∈ ([0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0, 0x4033c8, 0x4033d0,
    0x4033d8] : List (BitVec 64)) →
    (s.regValue .rax).toNat < 0x3fe ∧ (s.regValue .rax).toNat % 7 = 0
  hpostAdd : s.RIP ∈ ([0x4033dc, 0x4033e2] : List (BitVec 64)) →
    (s.regValue .rax).toNat ≤ 0x3fe ∧ (s.regValue .rax).toNat % 7 = 0
  h3e2 : s.RIP = 0x4033e2 → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = (s.regValue .rax == 0x3fe)
  h3e9 : s.RIP = 0x4033e9 → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = !failed
  hcloseOnly : s.RIP ∈ ([0x4033ef, 0x4033f6, 0x403400, 0x403403, 0x403409] : List (BitVec 64)) →
    failed = false
  monPre : s.RIP ∈ ([0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0,
    0x4033c8, 0x4033d0, 0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7, 0x4033e9,
    0x4033ef] : List (BitVec 64)) →
    if failed then StartingPost h else ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0CloseSlot s id0 fd0
  monClose : s.RIP ∈ ([0x4033f6, 0x403400, 0x403403, 0x403409] : List (BitVec 64)) →
    ∃ id0 fd0, PipesState h 3 id0 ∧ fd0 < 8 ∧ s.regValue .rdi = BitVec.ofNat 64 fd0 ∧
      ∃ wrFile : OpenFile, descriptorFile? s pid1 fd0 = some wrFile ∧
        wrFile.target = .pipe id0 ∧ wrFile.Writable
  h403 : s.RIP = 0x403403 → (StatusFlags.ofRFLAGS s.RFLAGS).SF = false

/-- Post-close and pre-clock tail (`0x40340e..0x403415`, `0x4036a8..0x4036d3`), exiting to `0x4036db`. -/
structure ToClockState (h : List Edge) (s : KernelState) : Prop where
  solo : Solo pid1 s
  nf : NoPrepFrames h
  inPCs : s.RIP ∈ ([0x40340e, 0x403411, 0x403415, 0x4036a8, 0x4036ab, 0x4036b3, 0x4036b7,
    0x4036bb, 0x4036c7, 0x4036d3] : List (BitVec 64))
  rsp : s.regValue .rsp = 0x4479d0
  post : StartingPost h

/-- Full request-preparation forward stage from `0x402bdf` to `ReleasePC.clock = 0x4036db`. -/
inductive PrepStage (h : List Edge) (s : KernelState) : Prop where
  | pipes (st : PipeStage h s)
  | format (st : FormatStage h s)
  | writeSetup (st : WriteSetupState h s)
  | inWritePre (solo : Solo pid1 s) (hf : HasPrepFrame h 0x40337e)
      (ex : ∃ id0 fd0 count, 1 ≤ count.toNat ∧ count.toNat ≤ 0x3fe ∧
        PipesState h 3 id0 ∧ Pipe0Slot s id0 fd0 ∧ WritePreState fd0 count s ∧
        SlotWord s 0x40337e)
  | inWritePending (hf : HasPrepFrame h 0x40337e)
      (ex : ∃ id0 fd0 count, PipesState h 3 id0 ∧ PendingPipeWrite id0 fd0 count s)
  | inWriteRet (failed : Bool) (solo : Solo pid1 s) (hf : HasPrepFrame h 0x40337e)
      (rip : s.RIP = 0x400170) (rbx : s.regValue .rbx = 0x44e040)
      (rsp : s.regValue .rsp = 0x4479c8) (slot : SlotWord s 0x40337e)
      (r13Pos : 1 ≤ (s.regValue .r13).toNat ∧ (s.regValue .r13).toNat ≤ 0x3fe)
      (rax : if failed then (s.regValue .rax).msb = true ∧ s.regValue .rax ≠ BitVec.ofInt 64 (-4)
        else s.regValue .rax = s.regValue .r13)
      (mon : if failed then StartingPost h else ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0CloseSlot s id0 fd0)
  | postWrite (failed : Bool) (st : PostWriteState failed h s)
  | wipeClose (failed : Bool) (st : WipeCloseState failed h s)
  | inClosePre (solo : Solo pid1 s) (hf : HasPrepFrame h 0x40340e)
      (ex : ∃ id0 fd0, PipesState h 3 id0 ∧ fd0 < 8 ∧
        (∃ wrFile : OpenFile, descriptorFile? s pid1 fd0 = some wrFile ∧
          wrFile.target = .pipe id0 ∧ wrFile.Writable) ∧
        ClosePreState fd0 s ∧ SlotWord s 0x40340e)
  | inClosePending (hf : HasPrepFrame h 0x40340e)
      (ex : ∃ id0 fd0, PipesState h 3 id0 ∧ PendingPipeClose id0 fd0 s)
  | inCloseRet (solo : Solo pid1 s) (hf : HasPrepFrame h 0x40340e)
      (rip : s.RIP = 0x400234) (rsp : s.regValue .rsp = 0x4479c8)
      (slot : SlotWord s 0x40340e) (post : StartingPost h)
  | toClock (st : ToClockState h s)

/-- Enter `PrepStage` at `0x402bdf`. -/
theorem PrepStage.of_entry {h s} (solo : Solo pid1 s) (nf : NoPrepFrames h)
    (rip : s.RIP = 0x402bdf) (rbx : s.regValue .rbx = 0x44e040)
    (rsp : s.regValue .rsp = 0x4479d0) : PrepStage h s :=
  .pipes (.of_entry solo nf rip rbx rsp)

/-- No selected state inside `PrepStage` is at `ReleasePC.clock = 0x4036db`. -/
theorem PrepStage.ne_clock {h s} (st : PrepStage h s) (sel : Control.selected s) :
    s.RIP ≠ 0x4036db := by
  intro hEq
  cases st with
  | pipes p =>
    cases p with
    | prePipe1 _ _ inP _ _ _ _ _ _ _ => rw [hEq] at inP; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) inP
    | inMemset1 _ _ ms _ _ _ _ _ =>
      cases ms <;> simp_all
    | inPipe2Pre _ _ _ pre _ _ =>
      have := pre.pc; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) this
    | inPipe2Pending _ _ pend _ =>
      obtain ⟨c, _, _, _, _, _, _, _, _⟩ := pend.call
      have ht : s.external.task? pid1 = some c.task := Option.get_mem c.present
      have hsel := sel.2; rw [ht] at hsel; simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at hsel
    | inPipe2Ret _ _ _ rip _ _ _ _ _ => rw [hEq] at rip; cases rip
    | postPipe which _ _ _ _ _ body =>
      cases which with
      | first => have := body.1; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) this
      | second => have := body.1; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) this
      | third => have := body.1; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) this
    | inMemset2 _ _ ms _ _ _ _ _ =>
      cases ms <;> simp_all
  | format f =>
    cases f with
    | f1 s1 => have := s1.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ format1PCs) this
    | f2 s2 => have := s2.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ format2PCs) this
  | writeSetup ws =>
    have := ws.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) this
  | inWritePre _ _ ex =>
    obtain ⟨_, _, _, _, _, _, _, wp, _⟩ := ex
    have := wp.pc; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) this
  | inWritePending _ ex =>
    obtain ⟨_, _, _, _, pend⟩ := ex
    obtain ⟨c, _, _, _, _, _, _, _, _, _, _, _⟩ := pend.call
    have ht : s.external.task? pid1 = some c.task := Option.get_mem c.present
    have hsel := sel.2; rw [ht] at hsel; simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at hsel
  | inWriteRet _ _ _ rip _ _ _ _ _ _ => rw [hEq] at rip; cases rip
  | postWrite _ pw =>
    have := pw.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) this
  | wipeClose _ wc =>
    have := wc.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) this
  | inClosePre _ _ ex =>
    obtain ⟨_, _, _, _, _, cp, _⟩ := ex
    have := cp.pc; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) this
  | inClosePending _ ex =>
    obtain ⟨_, _, _, pend⟩ := ex
    obtain ⟨c, _, _, _, _, _, _⟩ := pend.call
    have ht : s.external.task? pid1 = some c.task := Option.get_mem c.present
    have hsel := sel.2; rw [ht] at hsel; simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at hsel
  | inCloseRet _ _ rip _ _ _ => rw [hEq] at rip; cases rip
  | toClock tc =>
    have := tc.inPCs; rw [hEq] at this; exact (by decide : ¬ (0x4036db : BitVec 64) ∈ _) this

/-! ## Quiet-view preservation helpers -/

private theorem writeSetup_quiet {h s d u w' es}
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (qv : PrepQuietView s u) (noCall : (Edge.mk s d u es).call = none)
    (sc : stackChange ⟨s, d, u, es⟩ = .keep)
    (st : WriteSetupState h s) : WriteSetupState (h ++ [⟨s, d, u, es⟩]) u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  obtain ⟨id0, fd0, ps, p0, hbp, hdi⟩ := st.p3
  exact ⟨solo_of_quietView qv st.solo, st.nf.of_keep sc, hrip ▸ st.inPCs,
    (hreg .rbx).trans st.rbx, (hreg .rsp).trans st.rsp, (hreg .r12).trans st.r12,
    by rw [hreg]; exact st.r13Pos,
    ⟨id0, fd0, ps.of_silent inv' noCall qv.nsm, p0.of_quietView qv, (hreg .rbp).trans hbp,
      fun p => (hreg .rdi).trans (hdi (hrip ▸ p))⟩,
    fun p => (hreg .rsi).trans (st.hrsi (hrip ▸ p)),
    fun p => (hreg .rdx).trans ((st.hrdx (hrip ▸ p)).trans (hreg .r13).symm)⟩

private theorem postWrite_quiet {failed h s d u w' es}
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (qv : PrepQuietView s u) (noCall : (Edge.mk s d u es).call = none)
    (sc : stackChange ⟨s, d, u, es⟩ = .keep)
    (st : PostWriteState failed h s) : PostWriteState failed (h ++ [⟨s, d, u, es⟩]) u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
  have hrf : u.RFLAGS = s.RFLAGS := congrArg (·.RFLAGS) qv.view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  refine ⟨solo_of_quietView qv st.solo, st.nf.of_keep sc, hrip ▸ st.inPCs,
    (hreg .rbx).trans st.rbx, (hreg .rsp).trans st.rsp, ?_,
    (fun p => by rw [hreg]; exact st.hr13Pos (hrip ▸ p)),
    (fun p => by
      have hra := st.hrax (hrip ▸ p)
      cases failed with
      | true => rw [hreg .rax]; exact hra
      | false => rw [hreg .rax, hreg .r13]; exact hra),
    (fun p => by rw [hrf]; exact st.h382 (hrip ▸ p)),
    (fun p => by rw [hrf]; exact st.h387 (hrip ▸ p)),
    (fun p => by rw [hreg]; exact st.hdl (hrip ▸ p)),
    (fun p => by rw [hrf]; exact st.h38d (hrip ▸ p)),
    (fun p hf => (hreg .r13).trans (st.hr13Zero (hrip ▸ p) hf)),
    (fun p => by rw [hreg]; exact st.hcl (hrip ▸ p)),
    (fun p => by rw [hrf]; exact st.h392 (hrip ▸ p)),
    (fun p => st.hfall (hrip ▸ p)),
    (fun p => by rw [hrf]; exact st.h39a (hrip ▸ p))⟩
  have hm := st.mon
  cases failed with
  | true => exact hm.of_silent inv' noCall qv.nsm
  | false =>
    obtain ⟨id0, fd0, ps, p0⟩ := hm
    exact ⟨id0, fd0, ps.of_silent inv' noCall qv.nsm, p0.of_quietView qv⟩

private theorem wipeClose_quiet {failed h s d u w' es}
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (qv : PrepQuietView s u) (noCall : (Edge.mk s d u es).call = none)
    (sc : stackChange ⟨s, d, u, es⟩ = .keep)
    (st : WipeCloseState failed h s) : WipeCloseState failed (h ++ [⟨s, d, u, es⟩]) u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
  have hrf : u.RFLAGS = s.RFLAGS := congrArg (·.RFLAGS) qv.view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  refine ⟨solo_of_quietView qv st.solo, st.nf.of_keep sc, hrip ▸ st.inPCs,
    (hreg .rbx).trans st.rbx, (hreg .rsp).trans st.rsp,
    (fun p => by rw [hreg]; exact st.hcl (hrip ▸ p)),
    (fun p => (hreg .rax).trans (st.h39e (hrip ▸ p))),
    (fun p => by rw [hreg]; exact st.hloop (hrip ▸ p)),
    (fun p => by rw [hreg]; exact st.hpostAdd (hrip ▸ p)),
    (fun p => by rw [hrf, hreg]; exact st.h3e2 (hrip ▸ p)),
    (fun p => by rw [hrf]; exact st.h3e9 (hrip ▸ p)),
    (fun p => st.hcloseOnly (hrip ▸ p)), ?_, ?_,
    (fun p => by rw [hrf]; exact st.h403 (hrip ▸ p))⟩
  · intro p
    have hm := st.monPre (hrip ▸ p)
    cases failed with
    | true => exact hm.of_silent inv' noCall qv.nsm
    | false =>
      obtain ⟨id0, fd0, ps, p0⟩ := hm
      exact ⟨id0, fd0, ps.of_silent inv' noCall qv.nsm, p0.of_quietView qv⟩
  · intro p
    obtain ⟨id0, fd0, ps, hlt, hdi, wrFile, wrAt, wrT, wrW⟩ := st.monClose (hrip ▸ p)
    exact ⟨id0, fd0, ps.of_silent inv' noCall qv.nsm, hlt, (hreg .rdi).trans hdi,
      wrFile, qv.descriptorFile_pipe wrAt wrT, wrT, wrW⟩

private theorem toClock_quiet {h s d u w' es}
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (qv : PrepQuietView s u) (noCall : (Edge.mk s d u es).call = none)
    (sc : stackChange ⟨s, d, u, es⟩ = .keep)
    (st : ToClockState h s) : ToClockState (h ++ [⟨s, d, u, es⟩]) u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  exact ⟨solo_of_quietView qv st.solo, st.nf.of_keep sc, hrip ▸ st.inPCs,
    (hreg .rsp).trans st.rsp, st.post.of_silent inv' noCall qv.nsm⟩

/-! ## Step theorems for each post-format stage -/

private theorem writeSetup_run_step {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : WriteSetupState h s) (step : Engine.step P s (.run i) = .next u es) :
    PrepStage (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have hin := st.inPCs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  obtain ⟨id0, fd0, ps, p0, hbp, hdi⟩ := st.p3
  rcases hin with hpc | hpc | hpc | hpc
  · -- 0x403370: mov rdi, rbp
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403370 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403373 := holds.rip
    have urdi : u.regValue .rdi = BitVec.ofNat 64 fd0 := Eq.trans holds.writes hbp
    exact .writeSetup ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403370, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403370, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow403370, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      by have ur13 : u.regValue .r13 = s.regValue .r13 := holds.agrees.agree (.reg 13) (by simp [prepRow403370, DeadlinesGateSite.ofModels]; decide) rfl; rw [ur13]; exact st.r13Pos,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext,
        Eq.trans (holds.agrees.agree (.reg 5) (by simp [prepRow403370, DeadlinesGateSite.ofModels]; decide) rfl) hbp,
        fun _ => urdi⟩,
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403373 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403373: mov rsi, r12
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403373 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403376 := holds.rip
    have ursi : u.regValue .rsi = 0x447bb0 := Eq.trans holds.writes st.r12
    exact .writeSetup ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403373, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403373, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow403373, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      by have ur13 : u.regValue .r13 = s.regValue .r13 := holds.agrees.agree (.reg 13) (by simp [prepRow403373, DeadlinesGateSite.ofModels]; decide) rfl; rw [ur13]; exact st.r13Pos,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext,
        Eq.trans (holds.agrees.agree (.reg 5) (by simp [prepRow403373, DeadlinesGateSite.ofModels]; decide) rfl) hbp,
        fun _ => Eq.trans (holds.agrees.agree (.reg 7) (by simp [prepRow403373, DeadlinesGateSite.ofModels]; decide) rfl) (hdi (by rw [hpc]; decide))⟩,
      (fun _ => ursi),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403376: mov rdx, r13
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403376 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403379 := holds.rip
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403376, DeadlinesGateSite.ofModels]; decide) rfl
    have urdx : u.regValue .rdx = u.regValue .r13 := Eq.trans holds.writes ur13.symm
    exact .writeSetup ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403376, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403376, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow403376, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      by rw [ur13]; exact st.r13Pos,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext,
        Eq.trans (holds.agrees.agree (.reg 5) (by simp [prepRow403376, DeadlinesGateSite.ofModels]; decide) rfl) hbp,
        fun _ => Eq.trans (holds.agrees.agree (.reg 7) (by simp [prepRow403376, DeadlinesGateSite.ofModels]; decide) rfl) (hdi (by rw [hpc]; decide))⟩,
      (fun _ => Eq.trans (holds.agrees.agree (.reg 6) (by simp [prepRow403376, DeadlinesGateSite.ofModels]; decide) rfl) (st.hrsi (by rw [hpc]; decide))),
      (fun _ => urdx)⟩
  · -- 0x403379: call 0x400160 (`write`)
    obtain ⟨su, urip, ursp, slot, regs, ⟨xs, hext, hbounds⟩, sc, rfl⟩ :=
      prep_direct_call_step (target := 0x400160) (retPC := 0x40337e)
        m st.solo hpc st.rsp (by decide +kernel) (by decide +kernel) (by decide) (by decide) step
    have p0' : Pipe0Slot u id0 fd0 := p0.of_store_list m (selected_of_solo_prep st.solo) hext
      (fun j hj x hx => by have := hbounds x hx; omega)
    have hf : HasPrepFrame (h ++ [⟨s, .run i, u, []⟩]) 0x40337e :=
      HasPrepFrame.of_push st.nf sc (by simp [CallFrame.continuation, hpc])
    have hreg : ∀ (r : Syntax.Reg) (g : BitVec 5), g ≠ 4 → (gprIndex g).val = r.fin.val → u.regValue r = s.regValue r := by
      intro r g hg hgf; have h : u.GPR[(gprIndex g).val] = s.GPR[(gprIndex g).val] := regs g hg; simp only [State.regValue]; simpa only [hgf] using h
    exact .inWritePre su hf ⟨id0, fd0, s.regValue .r13, st.r13Pos.1, st.r13Pos.2,
      ps.of_silent inv' rfl (by rw [hext]), p0',
      ⟨by rw [urip]; decide,
       (hreg .rdi 7 (by decide) rfl).trans (hdi (by rw [hpc]; decide)),
       (hreg .rsi 6 (by decide) rfl).trans (st.hrsi (by rw [hpc]; decide)),
       (hreg .rdx 2 (by decide) rfl).trans (st.hrdx hpc),
       (fun h => by rw [urip] at h; cases h),
       (hreg .rbx 3 (by decide) rfl).trans st.rbx,
       (hreg .rbp 5 (by decide) rfl).trans hbp,
       (hreg .r12 12 (by decide) rfl).trans st.r12,
       (hreg .r13 13 (by decide) rfl),
       ursp⟩, slot⟩

private theorem postWrite_run_step {failed h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : PostWriteState failed h s) (step : Engine.step P s (.run i) = .next u es) :
    PrepStage (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have hin := st.inPCs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  have monSilent : ∀ (inv0 : Invariant installed (h ++ [⟨s, .run i, u, []⟩]) u w')
      (ext : u.external = s.external),
      if failed then StartingPost (h ++ [⟨s, .run i, u, []⟩])
      else ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, []⟩]) 3 id0 ∧ Pipe0CloseSlot u id0 fd0 := by
    intro inv0 ext
    have hm := st.mon
    cases failed with
    | true => exact hm.of_silent inv0 rfl (congrArg (·.drivers.nsmRequests) ext)
    | false =>
      obtain ⟨id0, fd0, ps, p0⟩ := hm
      exact ⟨id0, fd0, ps.of_silent inv0 rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x40337e: cmp rax, -4
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow40337e m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403382 := holds.rip
    have urax : u.regValue .rax = s.regValue .rax :=
      holds.agrees.agree (.reg 0) (by simp [prepRow40337e, DeadlinesGateSite.ofModels]) rfl
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow40337e, DeadlinesGateSite.ofModels]) rfl
    have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := by
      have hz := (cmpSpec_flags holds.flags).2
      rw [hz]
      have hne : s.regValue .rax ≠ (0xfc : BitVec 8).signExtend 64 := by
        have hra := st.hrax (by rw [hpc]; decide)
        cases failed with
        | true =>
          change s.regValue .rax ≠ BitVec.ofInt 64 (-4)
          exact hra.2
        | false =>
          have hpos := st.hr13Pos (by rw [hpc]; decide)
          intro heq
          have hnat := congrArg BitVec.toNat (hra.symm.trans heq)
          have hfc : ((0xfc : BitVec 8).signExtend 64).toNat = 2^64 - 4 := by decide
          omega
      exact beq_false_of_ne hne
    exact .postWrite failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow40337e, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow40337e, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      monSilent inv' ext,
      (fun _ => by rw [ur13]; exact st.hr13Pos (by rw [hpc]; decide)),
      (fun _ => by have hra := st.hrax (by rw [hpc]; decide); cases failed with | true => rw [urax]; exact hra | false => rw [urax, ur13]; exact hra),
      (fun _ => hzf),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403382 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403382 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403382 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403382 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403382: je 0x403370 (ZF = false -> always falls through to 0x403384)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc8_exact_step 4 0xec m (selected_of_solo_prep st.solo) hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    rcases dest with ⟨ht, _⟩ | ⟨_, fall⟩
    · have hzf := st.h382 hpc
      simp only [condHolds, hzf] at ht; cases ht
    · have urip : u.RIP = 0x403384 := fall.trans (by decide)
      have urax : u.regValue .rax = s.regValue .rax := by simp [State.regValue, gprs]
      have ur13 : u.regValue .r13 = s.regValue .r13 := by simp [State.regValue, gprs]
      exact .postWrite failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        monSilent inv' ext,
        (fun _ => by rw [ur13]; exact st.hr13Pos (by rw [hpc]; decide)),
        (fun _ => by have hra := st.hrax (by rw [hpc]; decide); cases failed with | true => rw [urax]; exact hra | false => rw [urax, ur13]; exact hra),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403384 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403384 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403384 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403384 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403384: test rax, rax -> condHolds 14 = failed
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403384 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403387 := holds.rip
    have urax : u.regValue .rax = s.regValue .rax :=
      holds.agrees.agree (.reg 0) (by simp [prepRow403384, DeadlinesGateSite.ofModels]) rfl
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403384, DeadlinesGateSite.ofModels]) rfl
    obtain ⟨hsf, hzf, hof⟩ : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb ∧ (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax == 0) ∧ (StatusFlags.ofRFLAGS u.RFLAGS).OF = false := testFlags_self_s_z_o holds.flags
    have hle : condHolds 14 (StatusFlags.ofRFLAGS u.RFLAGS) = failed := by
      simp only [condHolds, hsf, hzf, hof, Bool.bne_false]
      have hra := st.hrax (by rw [hpc]; decide)
      cases failed with
      | true => simp [hra.1]
      | false =>
        have hpos := st.hr13Pos (by rw [hpc]; decide)
        have hmsb : (s.regValue .rax).msb = false := by
          rw [hra, BitVec.msb_eq_decide]; simp; omega
        have hne0 : s.regValue .rax ≠ 0 := fun h0 => by
          have := congrArg BitVec.toNat (hra.symm.trans h0); simp at this; omega
        simp [hmsb]; exact hne0
    exact .postWrite failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403384, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403384, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      monSilent inv' ext,
      (fun _ => by rw [ur13]; exact st.hr13Pos (by rw [hpc]; decide)),
      (fun _ => by have hra := st.hrax (by rw [hpc]; decide); cases failed with | true => rw [urax]; exact hra | false => rw [urax, ur13]; exact hra),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => hle),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403387 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403387 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403387 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403387 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403387: setle dl
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403387 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x40338a := holds.rip
    have urax : u.regValue .rax = s.regValue .rax :=
      holds.agrees.agree (.reg 0) (by simp [prepRow403387, DeadlinesGateSite.ofModels, atFlags]; decide) rfl
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403387, DeadlinesGateSite.ofModels, atFlags]; decide) rfl
    have udl : (u.regValue .rdx).extractLsb' 0 8 = if failed then 1 else 0 := by
      have hw : u.regValue .rdx = mergeGPR 8 (if condHolds 14 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0) (s.regValue .rdx) :=
        holds.writes
      rw [hw, mergeGPR8_extract, st.h387 hpc]
    exact .postWrite failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403387, DeadlinesGateSite.ofModels, atFlags]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403387, DeadlinesGateSite.ofModels, atFlags]; decide) rfl) st.rsp,
      monSilent inv' ext,
      (fun _ => by rw [ur13]; exact st.hr13Pos (by rw [hpc]; decide)),
      (fun _ => by have hra := st.hrax (by rw [hpc]; decide); cases failed with | true => rw [urax]; exact hra | false => rw [urax, ur13]; exact hra),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => udl),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40338a : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40338a : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40338a : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x40338a: sub r13, rax -> CF = failed, failed = false -> r13 = 0
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow40338a m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x40338d := holds.rip
    have urdx : u.regValue .rdx = s.regValue .rdx :=
      holds.agrees.agree (.reg 2) (by simp [prepRow40338a, DeadlinesGateSite.ofModels]; decide) rfl
    have hw : u.regValue .r13 = s.regValue .r13 - s.regValue .rax := holds.writes
    have hcf : condHolds 2 (StatusFlags.ofRFLAGS u.RFLAGS) = failed := by
      change (StatusFlags.ofRFLAGS u.RFLAGS).CF = failed
      have hcf0 : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
          decide ((s.regValue .r13).toNat < (s.regValue .rax).toNat) := (subSpec_flags holds.flags).1
      rw [hcf0]
      have hra := st.hrax (by rw [hpc]; decide)
      have hpos := st.hr13Pos (by rw [hpc]; decide)
      cases failed with
      | true =>
        have hmsb : 2^63 ≤ (s.regValue .rax).toNat := by
          have := hra.1; rw [BitVec.msb_eq_decide] at this; simp at this; exact this
        simp [show (s.regValue .r13).toNat < (s.regValue .rax).toNat by omega]
      | false =>
        rw [hra]; simp
    have hr13z : failed = false → u.regValue .r13 = 0 := by
      intro hf; subst hf
      have hra : s.regValue .rax = s.regValue .r13 := st.hrax (by rw [hpc]; decide)
      rw [hw, hra, BitVec.sub_self]; rfl
    exact .postWrite failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow40338a, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow40338a, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      monSilent inv' ext,
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40338d : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40338d : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => by rw [urdx]; exact st.hdl (by rw [hpc]; decide)),
      (fun _ => hcf),
      (fun _ => hr13z),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40338d : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40338d : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x40338d: setb cl
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow40338d m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403390 := holds.rip
    have urdx : u.regValue .rdx = s.regValue .rdx :=
      holds.agrees.agree (.reg 2) (by simp [prepRow40338d, DeadlinesGateSite.ofModels, atFlags]; decide) rfl
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow40338d, DeadlinesGateSite.ofModels, atFlags]; decide) rfl
    have ucl : (u.regValue .rcx).extractLsb' 0 8 = if failed then 1 else 0 := by
      have hw : u.regValue .rcx = mergeGPR 8 (if condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0) (s.regValue .rcx) :=
        holds.writes
      rw [hw, mergeGPR8_extract, st.h38d hpc]
    exact .postWrite failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow40338d, DeadlinesGateSite.ofModels, atFlags]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow40338d, DeadlinesGateSite.ofModels, atFlags]; decide) rfl) st.rsp,
      monSilent inv' ext,
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403390 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403390 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => by rw [urdx]; exact st.hdl (by rw [hpc]; decide)),
      (fun p => by rw [urip] at p; cases p),
      (fun _ hf => ur13.trans (st.hr13Zero (by rw [hpc]; decide) hf)),
      (fun _ => ucl),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403390 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403390: or cl, dl
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403390 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403392 := holds.rip
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403390, DeadlinesGateSite.ofModels]; decide) rfl
    have hcl0 : (s.regValue .rcx).extractLsb' 0 8 = if failed then 1 else 0 := st.hcl (by rw [hpc]; decide)
    have hdl0 : (s.regValue .rdx).extractLsb' 0 8 = if failed then 1 else 0 := st.hdl (by rw [hpc]; decide)
    have horVal : (s.regValue .rcx).extractLsb' 0 8 ||| (s.regValue .rdx).extractLsb' 0 8 =
        if failed then 1 else 0 := by rw [hcl0, hdl0]; cases failed <;> decide
    have ucl : (u.regValue .rcx).extractLsb' 0 8 = if failed then 1 else 0 := by
      have hw : u.regValue .rcx = mergeGPR 8
          (((Operand.reg 1 : Operand 8).read (attemptState s i.bits)) |||
           ((Operand.reg 2 : Operand 8).read (attemptState s i.bits))) (s.regValue .rcx) := holds.writes
      rw [hw, mergeGPR8_extract]; exact horVal
    have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = !failed := by
      have hz := orFlags8_z holds.flags
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
        (((s.regValue .rcx).extractLsb' 0 8 ||| (s.regValue .rdx).extractLsb' 0 8) == 0) at hz
      rw [hz, horVal]; cases failed <;> decide
    exact .postWrite failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403390, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403390, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      monSilent inv' ext,
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403392 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403392 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403392 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ hf => ur13.trans (st.hr13Zero (by rw [hpc]; decide) hf)),
      (fun _ => ucl),
      (fun _ => hzf),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403392 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403392: jne 0x40339c (taken iff failed = true)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc8_exact_step 5 0x8 m (selected_of_solo_prep st.solo) hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    have urcx : u.regValue .rcx = s.regValue .rcx := by simp [State.regValue, gprs]
    have ur13 : u.regValue .r13 = s.regValue .r13 := by simp [State.regValue, gprs]
    have hzf := st.h392 hpc
    rcases dest with ⟨ht, taken⟩ | ⟨hf0, fall⟩
    · have hft : failed = true := by
        simp only [condHolds, hzf, Bool.not_not] at ht; exact ht
      have urip : u.RIP = 0x40339c := taken.trans (by decide)
      exact .wipeClose failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339c : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339c : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339c : BitVec 64) ∈ _) p),
        (fun _ => monSilent inv' ext),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339c : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
    · have hff : failed = false := by
        simp only [condHolds, hzf, Bool.not_not] at hf0; exact hf0
      have urip : u.RIP = 0x403394 := fall.trans (by decide)
      exact .postWrite failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        monSilent inv' ext,
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403394 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403394 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403394 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun _ hf => ur13.trans (st.hr13Zero (by rw [hpc]; decide) hf)),
        (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
        (fun p => by rw [urip] at p; cases p),
        (fun _ => hff),
        (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403394: add r12, rax
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403394 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403397 := holds.rip
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow403394, DeadlinesGateSite.ofModels]; decide) rfl
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403394, DeadlinesGateSite.ofModels]; decide) rfl
    exact .postWrite failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403394, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403394, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      monSilent inv' ext,
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403397 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403397 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403397 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ hf => ur13.trans (st.hr13Zero (by rw [hpc]; decide) hf)),
      (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => st.hfall (by rw [hpc]; decide)),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403397: test r13, r13 (failed = false, r13 = 0 -> ZF = true)
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403397 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x40339a := holds.rip
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow403397, DeadlinesGateSite.ofModels]) rfl
    have hff := st.hfall (by rw [hpc]; decide)
    have hr13z := st.hr13Zero (by rw [hpc]; decide) hff
    have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true := by
      have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r13 == 0) :=
        (testFlags_self_s_z_o holds.flags).2.1
      rw [hz, hr13z]; rfl
    exact .postWrite failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403397, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403397, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      monSilent inv' ext,
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339a : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339a : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339a : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339a : BitVec 64) ∈ _) p),
      (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => hff),
      (fun _ => hzf)⟩
  · -- 0x40339a: jne 0x403370 (ZF = true -> always falls through to 0x40339c)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc8_exact_step 5 0xd4 m (selected_of_solo_prep st.solo) hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    rcases dest with ⟨ht, _⟩ | ⟨_, fall⟩
    · have hzf := st.h39a hpc
      simp only [condHolds, hzf] at ht; cases ht
    · have urip : u.RIP = 0x40339c := fall.trans (by decide)
      have urcx : u.regValue .rcx = s.regValue .rcx := by simp [State.regValue, gprs]
      exact .wipeClose failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339c : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339c : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339c : BitVec 64) ∈ _) p),
        (fun _ => monSilent inv' ext),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339c : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩

/-- Helper for each of the 7 zero-wipe byte stores `mov byte [rsp+rax+disp], 0`. -/
private theorem wipe_byte_step {failed h s w i u w' es} (row : DeadlinesGateSite)
    (nextPC : BitVec 64) (disp : Nat)
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : WipeCloseState failed h s) (hpc : s.RIP = row.pc)
    (hnext : (row.effect (attemptState s i.bits)).rip = nextPC)
    (hkeep : gateKeepsFrames row.pc.toNat = true)
    (h0 : Component.reg 0 ∉ (row.effect (attemptState s i.bits)).components)
    (h1 : Component.reg 1 ∉ (row.effect (attemptState s i.bits)).components)
    (h3 : Component.reg 3 ∉ (row.effect (attemptState s i.bits)).components)
    (h4 : Component.reg 4 ∉ (row.effect (attemptState s i.bits)).components)
    (hsrcIn : row.pc ∈ ([0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0, 0x4033c8, 0x4033d0] : List (BitVec 64)))
    (hdstIn : nextPC ∈ ([0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0, 0x4033c8, 0x4033d0, 0x4033d8] : List (BitVec 64)))
    (hdisp : 0x1e0 ≤ disp ∧ disp ≤ 0x1e6)
    (haway : ∀ j < 4, ∀ x ∈ ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes,
      x.1 ≠ 0x451084 + j)
    (step : Engine.step P s (.run i) = .next u es) :
    PrepStage (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  obtain ⟨holds, su, ext, sc, rfl⟩ := prep_store_step row m st.solo hpc hkeep step
  have urip : u.RIP = nextPC := holds.rip.trans hnext
  have urax : u.regValue .rax = s.regValue .rax := holds.agrees.agree (.reg 0) h0 rfl
  have urcx : u.regValue .rcx = s.regValue .rcx := holds.agrees.agree (.reg 1) h1 rfl
  have hsrcPre : row.pc ∈ ([0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0,
      0x4033c8, 0x4033d0, 0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7, 0x4033e9,
      0x4033ef] : List (BitVec 64)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsrcIn
    rcases hsrcIn with h | h | h | h | h | h | h <;> (rw [h]; decide)
  have hsrcCl : row.pc ∈ ([0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0,
      0x4033c8, 0x4033d0, 0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7] : List (BitVec 64)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsrcIn
    rcases hsrcIn with h | h | h | h | h | h | h <;> (rw [h]; decide)
  have hsrcLp : row.pc ∈ ([0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0, 0x4033c8, 0x4033d0,
      0x4033d8] : List (BitVec 64)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsrcIn
    rcases hsrcIn with h | h | h | h | h | h | h <;> (rw [h]; decide)
  have hdstAll : nextPC ∈ ([0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0,
      0x4033c8, 0x4033d0, 0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7, 0x4033e9,
      0x4033ef, 0x4033f6, 0x403400, 0x403403, 0x403409] : List (BitVec 64)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdstIn
    rcases hdstIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnot39e : nextPC ≠ 0x40339e := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdstIn
    rcases hdstIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnotPost : nextPC ∉ ([0x4033dc, 0x4033e2] : List (BitVec 64)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdstIn
    rcases hdstIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnot3e2 : nextPC ≠ 0x4033e2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdstIn
    rcases hdstIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnot3e9 : nextPC ≠ 0x4033e9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdstIn
    rcases hdstIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnotClose : nextPC ∉ ([0x4033ef, 0x4033f6, 0x403400, 0x403403, 0x403409] : List (BitVec 64)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdstIn
    rcases hdstIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnotClose2 : nextPC ∉ ([0x4033f6, 0x403400, 0x403403, 0x403409] : List (BitVec 64)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdstIn
    rcases hdstIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hnot403 : nextPC ≠ 0x403403 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdstIn
    rcases hdstIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have _ := hdisp
  refine .wipeClose failed ⟨su, st.nf.of_keep sc, urip ▸ hdstAll,
    Eq.trans (holds.agrees.agree (.reg 3) h3 rfl) st.rbx,
    Eq.trans (holds.agrees.agree (.reg 4) h4 rfl) st.rsp,
    (fun _ => by rw [urcx]; exact st.hcl (hpc ▸ hsrcCl)),
    (fun p => (hnot39e (urip.symm.trans p)).elim),
    (fun _ => by rw [urax]; exact st.hloop (hpc ▸ hsrcLp)),
    (fun p => (hnotPost (urip ▸ p)).elim),
    (fun p => (hnot3e2 (urip.symm.trans p)).elim),
    (fun p => (hnot3e9 (urip.symm.trans p)).elim),
    (fun p => (hnotClose (urip ▸ p)).elim),
    (fun _ => ?_),
    (fun p => (hnotClose2 (urip ▸ p)).elim),
    (fun p => (hnot403 (urip.symm.trans p)).elim)⟩
  have hm := st.monPre (hpc ▸ hsrcPre)
  cases failed with
  | true => exact hm.of_silent inv' rfl (by rw [ext])
  | false =>
    obtain ⟨id0, fd0, ps, p0⟩ := hm
    exact ⟨id0, fd0, ps.of_silent inv' rfl (by rw [ext]),
      p0.of_store_list m (selected_of_solo_prep st.solo) ext haway⟩

private theorem wipeClose_run_part1 {failed h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : WipeCloseState failed h s)
    (hin : s.RIP ∈ ([0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0,
      0x4033c8, 0x4033d0] : List (BitVec 64)))
    (step : Engine.step P s (.run i) = .next u es) :
    PrepStage (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x40339c: xor eax, eax -> rax = 0
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow40339c m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x40339e := holds.rip
    have urax : u.regValue .rax = 0 := by
      have hw : u.regValue .rax = (((Operand.reg 0 : Operand 32).read (attemptState s i.bits)) ^^^
          ((Operand.reg 0 : Operand 32).read (attemptState s i.bits))).setWidth 64 := holds.writes
      rw [hw, BitVec.xor_self]; decide
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow40339c, DeadlinesGateSite.ofModels]; decide) rfl
    refine .wipeClose failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow40339c, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow40339c, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
      (fun _ => urax),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339e : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339e : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339e : BitVec 64) ∈ _) p),
      (fun _ => ?_),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40339e : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
    have hm := st.monPre (by rw [hpc]; decide)
    cases failed with
    | true => exact hm.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)
    | false =>
      obtain ⟨id0, fd0, ps, p0⟩ := hm
      exact ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
  · -- 0x40339e: nop -> 0x4033a0
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow40339e m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4033a0 := holds.rip
    have urax : u.regValue .rax = 0 :=
      Eq.trans (holds.agrees.agree (.reg 0) (by simp [prepRow40339e, DeadlinesGateSite.ofModels]) rfl) (st.h39e hpc)
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow40339e, DeadlinesGateSite.ofModels]) rfl
    refine .wipeClose failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow40339e, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow40339e, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => by rw [urax]; decide),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033a0 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033a0 : BitVec 64) ∈ _) p),
      (fun _ => ?_),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033a0 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
    have hm := st.monPre (by rw [hpc]; decide)
    cases failed with
    | true => exact hm.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)
    | false =>
      obtain ⟨id0, fd0, ps, p0⟩ := hm
      exact ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
  -- 7 byte stores 0x4033a0..0x4033d0
  · obtain ⟨hlt, hmod⟩ := st.hloop (by rw [hpc]; decide)
    exact wipe_byte_step prepRow4033a0 0x4033a8 0x1e0 inv inv' st hpc rfl (by decide +kernel)
      (by simp [prepRow4033a0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033a0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033a0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033a0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by decide) (by decide) (by omega) (fun j hj x hx => by
        simp only [prepRow4033a0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, storeAddrAt,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
        exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .rax) (disp := 0x1e0)
          (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj) step
  · obtain ⟨hlt, hmod⟩ := st.hloop (by rw [hpc]; decide)
    exact wipe_byte_step prepRow4033a8 0x4033b0 0x1e1 inv inv' st hpc rfl (by decide +kernel)
      (by simp [prepRow4033a8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033a8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033a8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033a8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by decide) (by decide) (by omega) (fun j hj x hx => by
        simp only [prepRow4033a8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, storeAddrAt,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
        exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .rax) (disp := 0x1e1)
          (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj) step
  · obtain ⟨hlt, hmod⟩ := st.hloop (by rw [hpc]; decide)
    exact wipe_byte_step prepRow4033b0 0x4033b8 0x1e2 inv inv' st hpc rfl (by decide +kernel)
      (by simp [prepRow4033b0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033b0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033b0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033b0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by decide) (by decide) (by omega) (fun j hj x hx => by
        simp only [prepRow4033b0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, storeAddrAt,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
        exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .rax) (disp := 0x1e2)
          (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj) step
  · obtain ⟨hlt, hmod⟩ := st.hloop (by rw [hpc]; decide)
    exact wipe_byte_step prepRow4033b8 0x4033c0 0x1e3 inv inv' st hpc rfl (by decide +kernel)
      (by simp [prepRow4033b8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033b8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033b8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033b8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by decide) (by decide) (by omega) (fun j hj x hx => by
        simp only [prepRow4033b8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, storeAddrAt,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
        exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .rax) (disp := 0x1e3)
          (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj) step
  · obtain ⟨hlt, hmod⟩ := st.hloop (by rw [hpc]; decide)
    exact wipe_byte_step prepRow4033c0 0x4033c8 0x1e4 inv inv' st hpc rfl (by decide +kernel)
      (by simp [prepRow4033c0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033c0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033c0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033c0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by decide) (by decide) (by omega) (fun j hj x hx => by
        simp only [prepRow4033c0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, storeAddrAt,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
        exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .rax) (disp := 0x1e4)
          (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj) step
  · obtain ⟨hlt, hmod⟩ := st.hloop (by rw [hpc]; decide)
    exact wipe_byte_step prepRow4033c8 0x4033d0 0x1e5 inv inv' st hpc rfl (by decide +kernel)
      (by simp [prepRow4033c8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033c8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033c8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033c8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by decide) (by decide) (by omega) (fun j hj x hx => by
        simp only [prepRow4033c8, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, storeAddrAt,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
        exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .rax) (disp := 0x1e5)
          (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj) step
  · obtain ⟨hlt, hmod⟩ := st.hloop (by rw [hpc]; decide)
    exact wipe_byte_step prepRow4033d0 0x4033d8 0x1e6 inv inv' st hpc rfl (by decide +kernel)
      (by simp [prepRow4033d0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033d0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033d0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by simp [prepRow4033d0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, Effect.components])
      (by decide) (by decide) (by omega) (fun j hj x hx => by
        simp only [prepRow4033d0, DeadlinesGateSite.ofModels, movM8Imm8Effect, storeEffect, storeAddrAt,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
        exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .rax) (disp := 0x1e6)
          (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj) step

private theorem wipeClose_run_part2 {failed h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : WipeCloseState failed h s)
    (hin : s.RIP ∈ ([0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7, 0x4033e9,
      0x4033ef, 0x4033f6, 0x403400, 0x403403, 0x403409] : List (BitVec 64)))
    (step : Engine.step P s (.run i) = .next u es) :
    PrepStage (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x4033d8: add rax, 7
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4033d8 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4033dc := holds.rip
    obtain ⟨hlt, hmod⟩ := st.hloop (by rw [hpc]; decide)
    have uraxNat : (u.regValue .rax).toNat = (s.regValue .rax).toNat + 7 := by
      have hw : u.regValue .rax = s.regValue .rax + (7 : BitVec 8).signExtend 64 := holds.writes
      rw [hw, BitVec.toNat_add]; change ((s.regValue .rax).toNat + 7) % 2^64 = _; omega
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow4033d8, DeadlinesGateSite.ofModels]; decide) rfl
    refine .wipeClose failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow4033d8, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4033d8, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033dc : BitVec 64) ∈ _) p),
      (fun _ => ⟨by omega, by omega⟩),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033dc : BitVec 64) ∈ _) p),
      (fun _ => ?_),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033dc : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
    have hm := st.monPre (by rw [hpc]; decide)
    cases failed with
    | true => exact hm.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)
    | false =>
      obtain ⟨id0, fd0, ps, p0⟩ := hm
      exact ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
  · -- 0x4033dc: cmp rax, 0x3fe
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4033dc m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4033e2 := holds.rip
    have urax : u.regValue .rax = s.regValue .rax :=
      holds.agrees.agree (.reg 0) (by simp [prepRow4033dc, DeadlinesGateSite.ofModels]) rfl
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow4033dc, DeadlinesGateSite.ofModels]) rfl
    have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (u.regValue .rax == 0x3fe) := by
      have hz := (cmpSpec_flags holds.flags).2
      rw [hz, urax]; rfl
    refine .wipeClose failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow4033dc, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4033dc, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e2 : BitVec 64) ∈ _) p),
      (fun _ => by rw [urax]; exact st.hpostAdd (by rw [hpc]; decide)),
      (fun _ => hzf),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e2 : BitVec 64) ∈ _) p),
      (fun _ => ?_),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e2 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
    have hm := st.monPre (by rw [hpc]; decide)
    cases failed with
    | true => exact hm.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)
    | false =>
      obtain ⟨id0, fd0, ps, p0⟩ := hm
      exact ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
  · -- 0x4033e2: jne 0x4033a0 (fallthrough 0x4033e4)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc8_exact_step 5 0xbc m (selected_of_solo_prep st.solo) hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    have urax : u.regValue .rax = s.regValue .rax := by simp [State.regValue, gprs]
    have urcx : u.regValue .rcx = s.regValue .rcx := by simp [State.regValue, gprs]
    have hmon : if failed then StartingPost (h ++ [⟨s, .run i, u, []⟩])
        else ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, []⟩]) 3 id0 ∧ Pipe0CloseSlot u id0 fd0 := by
      have hm := st.monPre (by rw [hpc]; decide)
      cases failed with
      | true => exact hm.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)
      | false =>
        obtain ⟨id0, fd0, ps, p0⟩ := hm
        exact ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
    rcases dest with ⟨ht, taken⟩ | ⟨_, fall⟩
    · have urip : u.RIP = 0x4033a0 := taken.trans (by decide)
      obtain ⟨hle, hmod⟩ := st.hpostAdd (by rw [hpc]; decide)
      have hne : s.regValue .rax ≠ 0x3fe := by
        intro heq
        have hz := st.h3e2 hpc
        simp only [condHolds, hz, heq, beq_self_eq_true] at ht; cases ht
      have hneNat : (s.regValue .rax).toNat ≠ 0x3fe := fun hn =>
        hne (BitVec.eq_of_toNat_eq (by rw [hn]; decide))
      exact .wipeClose failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
        (fun p => by rw [urip] at p; cases p),
        (fun _ => by rw [urax]; exact ⟨by omega, hmod⟩),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033a0 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033a0 : BitVec 64) ∈ _) p),
        (fun _ => hmon),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033a0 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
    · have urip : u.RIP = 0x4033e4 := fall.trans (by decide)
      exact .wipeClose failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e4 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e4 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e4 : BitVec 64) ∈ _) p),
        (fun _ => hmon),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e4 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x4033e4: mov r13b, 1
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4033e4 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4033e7 := holds.rip
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow4033e4, DeadlinesGateSite.ofModels]; decide) rfl
    refine .wipeClose failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow4033e4, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4033e4, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      (fun _ => by rw [urcx]; exact st.hcl (by rw [hpc]; decide)),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e7 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e7 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e7 : BitVec 64) ∈ _) p),
      (fun _ => ?_),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e7 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
    have hm := st.monPre (by rw [hpc]; decide)
    cases failed with
    | true => exact hm.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)
    | false =>
      obtain ⟨id0, fd0, ps, p0⟩ := hm
      exact ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
  · -- 0x4033e7: test cl, cl -> ZF = !failed
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4033e7 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4033e9 := holds.rip
    have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = !failed := by
      have hz := testFlags8_self_z holds.flags
      change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rcx).extractLsb' 0 8 == 0) at hz
      rw [hz, st.hcl (by rw [hpc]; decide)]
      cases failed <;> decide
    refine .wipeClose failed ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow4033e7, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4033e7, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e9 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e9 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e9 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => hzf),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e9 : BitVec 64) ∈ _) p),
      (fun _ => ?_),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033e9 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
    have hm := st.monPre (by rw [hpc]; decide)
    cases failed with
    | true => exact hm.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)
    | false =>
      obtain ⟨id0, fd0, ps, p0⟩ := hm
      exact ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
  · -- 0x4033e9: jne 0x4036ab (taken iff failed = true; fallthrough 0x4033ef iff failed = false)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc32_exact_step 5 0x2bc m (selected_of_solo_prep st.solo) hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    have hzf := st.h3e9 hpc
    rcases dest with ⟨ht, taken⟩ | ⟨hf0, fall⟩
    · have hft : failed = true := by simp only [condHolds, hzf, Bool.not_not] at ht; exact ht
      subst hft
      have urip : u.RIP = 0x4036ab := taken.trans (by decide)
      have hm : StartingPost h := st.monPre (by rw [hpc]; decide)
      exact .toClock ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rsp,
        hm.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)⟩
    · have hff : failed = false := by simp only [condHolds, hzf, Bool.not_not] at hf0; exact hf0
      subst hff
      have urip : u.RIP = 0x4033ef := fall.trans (by decide)
      obtain ⟨id0, fd0, ps, p0⟩ := st.monPre (by rw [hpc]; decide)
      exact .wipeClose false ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033ef : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033ef : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033ef : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p),
        (fun _ => rfl),
        (fun _ => ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033ef : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x4033ef: movsxd rdi, dword [rbx+0x3044]
    have hff := st.hcloseOnly (by rw [hpc]; decide)
    subst hff
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4033ef m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4033f6 := holds.rip
    obtain ⟨id0, fd0, ps, p0⟩ := st.monPre (by rw [hpc]; decide)
    have hload : memLoad s.external (s.regValue .rbx + (0x3044 : BitVec 32).signExtend 64) 32 = BitVec.ofNat 32 fd0 := by
      have haddr : s.regValue .rbx + (0x3044 : BitVec 32).signExtend 64 = 0x451084 := by rw [st.rbx]; decide
      rw [haddr]
      exact p0.memLoad32 (selected_of_solo_prep st.solo)
    have urdi : u.regValue .rdi = BitVec.ofNat 64 fd0 := by
      have hw : u.regValue .rdi = (memLoad s.external (s.regValue .rbx + (0x3044 : BitVec 32).signExtend 64) 32).signExtend 64 := holds.writes
      rw [hw, hload]
      exact (fd0_signExtend64 p0.fd0Lt).1
    obtain ⟨wrFile, wrAt, wrT, wrW⟩ := p0.wrExist
    exact .wipeClose false ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow4033ef, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4033ef, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033f6 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033f6 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033f6 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => rfl),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4033f6 : BitVec 64) ∈ _) p),
      (fun _ => ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.fd0Lt, urdi,
        wrFile, by simpa only [descriptorFile?, ext] using wrAt, wrT, wrW⟩),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x4033f6: mov dword [rbx+0x3044], -1 (backing-only store; keeps descriptorFile?, PipesState, rdi)
    have hff := st.hcloseOnly (by rw [hpc]; decide)
    subst hff
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_store_step prepRow4033f6 m st.solo hpc (by decide +kernel) step
    have urip : u.RIP = 0x403400 := holds.rip
    obtain ⟨id0, fd0, ps, hlt, hdi, wrFile, wrAt, wrT, wrW⟩ := st.monClose (by rw [hpc]; decide)
    have urdi : u.regValue .rdi = BitVec.ofNat 64 fd0 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by simp [prepRow4033f6, DeadlinesGateSite.ofModels, movM32Imm32Effect, storeEffect, Effect.components]) rfl) hdi
    exact .wipeClose false ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow4033f6, DeadlinesGateSite.ofModels, movM32Imm32Effect, storeEffect, Effect.components]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4033f6, DeadlinesGateSite.ofModels, movM32Imm32Effect, storeEffect, Effect.components]) rfl) st.rsp,
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403400 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403400 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403400 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => rfl),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403400 : BitVec 64) ∈ _) p),
      (fun _ => ⟨id0, fd0, ps.of_silent inv' rfl (by rw [ext]), hlt, urdi,
        wrFile, by unfold descriptorFile?; rw [ext]; exact wrAt, wrT, wrW⟩),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403400: test rdi, rdi -> SF = false
    have hff := st.hcloseOnly (by rw [hpc]; decide)
    subst hff
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403400 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403403 := holds.rip
    obtain ⟨id0, fd0, ps, hlt, hdi, wrFile, wrAt, wrT, wrW⟩ := st.monClose (by rw [hpc]; decide)
    have urdi : u.regValue .rdi = BitVec.ofNat 64 fd0 :=
      Eq.trans (holds.agrees.agree (.reg 7) (by simp [prepRow403400, DeadlinesGateSite.ofModels]) rfl) hdi
    have hsf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = false := by
      have hs : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi).msb :=
        (testFlags_self_s_z_o holds.flags).1
      rw [hs, hdi]
      exact (fd0_signExtend64 hlt).2
    exact .wipeClose false ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403400, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403400, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403403 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403403 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403403 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => rfl),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403403 : BitVec 64) ∈ _) p),
      (fun _ => ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), hlt, urdi,
        wrFile, by simpa only [descriptorFile?, ext] using wrAt, wrT, wrW⟩),
      (fun _ => hsf)⟩
  · -- 0x403403: js 0x4036a8 (SF = false -> always falls through to 0x403409)
    have hff := st.hcloseOnly (by rw [hpc]; decide)
    subst hff
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc32_exact_step 8 0x29f m (selected_of_solo_prep st.solo) hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    rcases dest with ⟨ht, _⟩ | ⟨_, fall⟩
    · have hsf := st.h403 hpc
      simp only [condHolds, hsf] at ht; cases ht
    · have urip : u.RIP = 0x403409 := fall.trans (by decide)
      obtain ⟨id0, fd0, ps, hlt, hdi, wrFile, wrAt, wrT, wrW⟩ := st.monClose (by rw [hpc]; decide)
      exact .wipeClose false ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403409 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403409 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403409 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p),
        (fun _ => rfl),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403409 : BitVec 64) ∈ _) p),
        (fun _ => ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), hlt,
          by simp [State.regValue, gprs]; exact hdi,
          wrFile, by simpa only [descriptorFile?, ext] using wrAt, wrT, wrW⟩),
        (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403409: call 0x400220 (`close`)
    have hff := st.hcloseOnly (by rw [hpc]; decide)
    subst hff
    obtain ⟨id0, fd0, ps, hlt, hdi, wrFile, wrAt, wrT, wrW⟩ := st.monClose (by rw [hpc]; decide)
    obtain ⟨su, urip, ursp, slot, regs, ⟨xs, hext, _⟩, sc, rfl⟩ :=
      prep_direct_call_step (target := 0x400220) (retPC := 0x40340e)
        m st.solo hpc st.rsp (by decide +kernel) (by decide +kernel) (by decide) (by decide) step
    have hf : HasPrepFrame (h ++ [⟨s, .run i, u, []⟩]) 0x40340e :=
      HasPrepFrame.of_push st.nf sc (by simp [CallFrame.continuation, hpc])
    have hreg : ∀ (r : Syntax.Reg) (g : BitVec 5), g ≠ 4 → (gprIndex g).val = r.fin.val → u.regValue r = s.regValue r := by
      intro r g hg hgf; have h : u.GPR[(gprIndex g).val] = s.GPR[(gprIndex g).val] := regs g hg; simp only [State.regValue]; simpa only [hgf] using h
    exact .inClosePre su hf ⟨id0, fd0, ps.of_silent inv' rfl (by rw [hext]), hlt,
      ⟨wrFile, by unfold descriptorFile?; rw [hext]; exact wrAt, wrT, wrW⟩,
      ⟨by rw [urip]; decide,
       (hreg .rdi 7 (by decide) rfl).trans hdi,
       (fun h => by rw [urip] at h; cases h),
       (hreg .rbx 3 (by decide) rfl).trans st.rbx,
       ursp⟩, slot⟩

private theorem toClock_run_step {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (mi' : MachineInv u) (st : ToClockState h s) (step : Engine.step P s (.run i) = .next u es) :
    PrepStage (h ++ [⟨s, .run i, u, es⟩]) u ∨
      (Solo pid1 u ∧ NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧
        u.RIP = 0x4036db ∧ DeadlinesEntryCut (h ++ [⟨s, .run i, u, es⟩]) u) := by
  have m := inv.endpoint.refined.machine
  have hin := st.inPCs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x40340e: mov r13, rax
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow40340e m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403411 := holds.rip
    exact .inl (.toClock ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow40340e, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      st.post.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)⟩)
  · -- 0x403411: shr r13, 0x3f
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403411 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403415 := holds.rip
    exact .inl (.toClock ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403411, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      st.post.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)⟩)
  · -- 0x403415: jmp 0x4036ab
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jmp32_exact_step 0x291 m (selected_of_solo_prep st.solo) hpc (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    have urip : u.RIP = 0x4036ab := dest.trans (by decide)
    exact .inl (.toClock ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      by simp [State.regValue, gprs]; exact st.rsp,
      st.post.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)⟩)
  · -- 0x4036a8: xor r13d, r13d
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4036a8 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4036ab := holds.rip
    exact .inl (.toClock ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4036a8, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      st.post.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)⟩)
  · -- 0x4036ab: mov rax, [rsp+0xc8]
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4036ab m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4036b3 := holds.rip
    exact .inl (.toClock ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4036ab, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      st.post.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)⟩)
  · -- 0x4036b3: mov r15, [rax+0x28]
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4036b3 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4036b7 := holds.rip
    exact .inl (.toClock ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4036b3, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      st.post.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)⟩)
  · -- 0x4036b7: mov rbp, [rax+0x30]
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4036b7 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4036bb := holds.rip
    exact .inl (.toClock ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4036b7, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      st.post.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)⟩)
  · -- 0x4036bb: mov qword [rsp+0x1e8], 0
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_store_step prepRow4036bb m st.solo hpc (by decide +kernel) step
    have urip : u.RIP = 0x4036c7 := holds.rip
    exact .inl (.toClock ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4036bb, DeadlinesGateSite.ofModels, movM64Imm32Effect, storeEffect, Effect.components]) rfl) st.rsp,
      st.post.of_silent inv' rfl (by rw [ext])⟩)
  · -- 0x4036c7: mov qword [rsp+0x1e0], 0
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_store_step prepRow4036c7 m st.solo hpc (by decide +kernel) step
    have urip : u.RIP = 0x4036d3 := holds.rip
    exact .inl (.toClock ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4036c7, DeadlinesGateSite.ofModels, movM64Imm32Effect, storeEffect, Effect.components]) rfl) st.rsp,
      st.post.of_silent inv' rfl (by rw [ext])⟩)
  · -- 0x4036d3: lea rdi, [rsp+0x1e0] -> 0x4036db with DeadlinesEntryCut!
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4036d3 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4036db := holds.rip
    have urdi : u.regValue .rdi = 0x447bb0 := by
      have hw : u.regValue .rdi = s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64 := holds.writes
      rw [hw, st.rsp]; decide
    exact .inr ⟨su, st.nf.of_keep sc, urip,
      ⟨urdi, fun _ ht => noNotify_of_machineInv mi' ht, st.post.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)⟩⟩

/-! ## Unified step theorem for `PrepStage` -/

/-- Advance any `PrepStage` across any accepted decision `d`. Exits either to the error-abort sites
`0x405df7`/`0x405e01` (with `NoPrepFrames`) or to `ReleasePC.clock = 0x4036db` with a complete
`DeadlinesEntryCut`. -/
theorem prepStage_step {h s w d u w' es}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w') (mi' : MachineInv u)
    (st : PrepStage h s) (step : Engine.step P s d = .next u es) :
    PrepStage (h ++ [⟨s, d, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, d, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) ∨
      (Solo pid1 u ∧ NoPrepFrames (h ++ [⟨s, d, u, es⟩]) ∧
        u.RIP = 0x4036db ∧ DeadlinesEntryCut (h ++ [⟨s, d, u, es⟩]) u) := by
  cases st with
  | pipes p =>
    rcases pipeStage_step inv mi inv' mi' p step with p' | ⟨su, nf, rip, rbx, rsp, r12, r13, p3⟩ | ⟨su, nf, rip, rsp, post⟩
    · exact .inl (.pipes p')
    · obtain ⟨id0, fd0, ps, p0⟩ := p3
      exact .inl (.format (FormatStage.of_entry su nf rip rbx rsp r12 r13 ps p0))
    · exact .inl (.toClock ⟨su, nf, by rw [rip]; decide, rsp, post⟩)
  | format f =>
    rcases formatStage_step inv mi inv' f step with f' | exErr | ⟨su, nf, rip, rbx, rsp, r12, h1, h2, id0, fd0, ps, p0, hbp⟩
    · exact .inl (.format f')
    · exact .inr (.inl exErr)
    · exact .inl (.writeSetup ⟨su, nf, by rw [rip]; decide, rbx, rsp, r12, ⟨h1, h2⟩,
        ⟨id0, fd0, ps, p0, hbp, fun p => by rw [rip] at p; cases (by decide : ¬ (0x403370 : BitVec 64) ∈ _) p⟩,
        (fun p => by rw [rip] at p; cases (by decide : ¬ (0x403370 : BitVec 64) ∈ _) p),
        (fun p => by rw [rip] at p; cases p)⟩)
  | writeSetup ws =>
    cases d with
    | run i => exact .inl (writeSetup_run_step inv inv' ws step)
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi ws.solo (by intro _ h; cases h) step
      exact .inl (.writeSetup (writeSetup_quiet inv' qv nc sc ws))
  | inWritePre solo hf ex =>
    obtain ⟨id0, fd0, count, hge1, hle, ps, p0, wp, sw⟩ := ex
    cases d with
    | run i =>
      by_cases hsys : s.RIP = 0x40016e
      · obtain ⟨pend, hnsm, sc, rfl⟩ := write_syscall_step inv solo wp hsys ⟨hge1, hle⟩ p0 sw step
        exact .inl (.inWritePending (hf.of_keep sc) ⟨id0, fd0, count, ps.of_silent inv' rfl hnsm, pend⟩)
      · obtain ⟨su, wp', ext, sc, rfl⟩ := write_prelude_step inv solo wp hsys step
        exact .inl (.inWritePre su (hf.of_keep sc) ⟨id0, fd0, count, hge1, hle,
          ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext, wp',
          sw.of_external_eq ext⟩)
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (by intro _ h; cases h) step
      exact .inl (.inWritePre (solo_of_quietView qv solo) (hf.of_keep sc) ⟨id0, fd0, count, hge1, hle,
        ps.of_silent inv' nc qv.nsm, p0.of_quietView qv, wp.of_quietView qv, sw.of_quietView qv⟩)
  | inWritePending hf ex =>
    obtain ⟨id0, fd0, count, ps, pend⟩ := ex
    cases d with
    | reply answers =>
      obtain ⟨keys, idx, q, hph, hqAt, hqGe, hqEq, hq3⟩ := ps
      obtain ⟨hqLen, hq0⟩ := hq3 rfl
      obtain ⟨su, rip, rbx, _, _, r13, rsp, sw, p0c, sc, rfl, hph', hres⟩ :=
        pipe_write_reply_step inv mi inv' hph hqAt hq0 pend step
      rcases hres with ⟨hmsb, hne4, q', hqAt', hfail'⟩ | ⟨hrax, hqAt'⟩
      · exact .inl (.inWriteRet true su (hf.of_keep sc) rip rbx rsp sw
          (r13 ▸ pend.countPos) ⟨hmsb, hne4⟩ (StartingPost.of_setupFailed hph' hqAt' hfail'))
      · exact .inl (.inWriteRet false su (hf.of_keep sc) rip rbx rsp sw
          (r13 ▸ pend.countPos) (hrax.trans r13.symm)
          ⟨id0, fd0, ⟨keys, idx, q, hph', hqAt', hqGe, hqEq, hq3⟩, p0c⟩)
    | _ =>
      obtain ⟨c, _, _, _, _, _, _, _, _, _, _, _⟩ := pend.call
      obtain ⟨qv, nc, sc⟩ := pending_nonreply_silent_prep mi c.selected (Option.get_mem c.present)
        (Cleanup.phase_of_pending c) pend.zombies (by intro _ h; cases h) step
      exact .inl (.inWritePending (hf.of_keep sc) ⟨id0, fd0, count, ps.of_silent inv' nc qv.nsm,
        pend.of_quietView qv⟩)
  | inWriteRet failed solo hf rip rbx rsp sw r13Pos hrax hmon =>
    cases d with
    | run i =>
      obtain ⟨su, urip, ursp, regs, ext, sc, rfl⟩ :=
        wrapper_ret_step inv solo (by decide) rip rsp sw step
      have hreg : ∀ (r : Syntax.Reg) (g : BitVec 5), g ≠ 4 → (gprIndex g).val = r.fin.val → u.regValue r = s.regValue r := by
        intro r g hg hgf; have h : u.GPR[(gprIndex g).val] = s.GPR[(gprIndex g).val] := regs g hg; simp only [State.regValue]; simpa only [hgf] using h
      have urax := hreg .rax 0 (by decide) rfl
      have ur13 := hreg .r13 13 (by decide) rfl
      refine .inl (.postWrite failed ⟨su, NoPrepFrames.of_pop hf sc, by rw [urip]; decide,
        (hreg .rbx 3 (by decide) rfl).trans rbx, ursp, ?_,
        (fun _ => by rw [ur13]; exact r13Pos),
        (fun _ => by cases failed with | true => rw [urax]; exact hrax | false => rw [urax, ur13]; exact hrax),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40337e : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40337e : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40337e : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40337e : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩)
      cases failed with
      | true => exact hmon.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)
      | false =>
        obtain ⟨id0, fd0, ps, p0⟩ := hmon
        exact ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (by intro _ h; cases h) step
      have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
      have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
      refine .inl (.inWriteRet failed (solo_of_quietView qv solo) (hf.of_keep sc)
        (hrip.trans rip) ((hreg .rbx).trans rbx) ((hreg .rsp).trans rsp) (sw.of_quietView qv)
        (by rw [hreg]; exact r13Pos)
        (by cases failed with | true => rw [hreg .rax]; exact hrax | false => rw [hreg .rax, hreg .r13]; exact hrax) ?_)
      cases failed with
      | true => exact hmon.of_silent inv' nc qv.nsm
      | false =>
        obtain ⟨id0, fd0, ps, p0⟩ := hmon
        exact ⟨id0, fd0, ps.of_silent inv' nc qv.nsm, p0.of_quietView qv⟩
  | postWrite failed pw =>
    cases d with
    | run i => exact .inl (postWrite_run_step inv inv' pw step)
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi pw.solo (by intro _ h; cases h) step
      exact .inl (.postWrite failed (postWrite_quiet inv' qv nc sc pw))
  | wipeClose failed wc =>
    cases d with
    | run i =>
      have hsplit : ∀ pc ∈ ([0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0,
          0x4033c8, 0x4033d0, 0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7, 0x4033e9,
          0x4033ef, 0x4033f6, 0x403400, 0x403403, 0x403409] : List (BitVec 64)),
          pc ∈ ([0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0,
            0x4033c8, 0x4033d0] : List (BitVec 64)) ∨
          pc ∈ ([0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7, 0x4033e9,
            0x4033ef, 0x4033f6, 0x403400, 0x403403, 0x403409] : List (BitVec 64)) := by
        intro pc hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rcases hsplit _ wc.inPCs with h1 | h2
      · exact .inl (wipeClose_run_part1 inv inv' wc h1 step)
      · exact .inl (wipeClose_run_part2 inv inv' wc h2 step)
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi wc.solo (by intro _ h; cases h) step
      exact .inl (.wipeClose failed (wipeClose_quiet inv' qv nc sc wc))
  | inClosePre solo hf ex =>
    obtain ⟨id0, fd0, ps, hlt, hwr, cp, sw⟩ := ex
    cases d with
    | run i =>
      by_cases hsys : s.RIP = 0x400232
      · obtain ⟨pend, hnsm, sc, rfl⟩ := close_syscall_step inv solo cp hsys hlt hwr sw step
        exact .inl (.inClosePending (hf.of_keep sc) ⟨id0, fd0, ps.of_silent inv' rfl hnsm, pend⟩)
      · obtain ⟨su, cp', ext, sc, rfl⟩ := close_prelude_step inv solo cp hsys step
        obtain ⟨wrFile, wrAt, wrT, wrW⟩ := hwr
        exact .inl (.inClosePre su (hf.of_keep sc) ⟨id0, fd0,
          ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), hlt,
          ⟨wrFile, by simpa only [descriptorFile?, ext] using wrAt, wrT, wrW⟩, cp',
          sw.of_external_eq ext⟩)
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (by intro _ h; cases h) step
      obtain ⟨wrFile, wrAt, wrT, wrW⟩ := hwr
      exact .inl (.inClosePre (solo_of_quietView qv solo) (hf.of_keep sc) ⟨id0, fd0,
        ps.of_silent inv' nc qv.nsm, hlt,
        ⟨wrFile, qv.descriptorFile_pipe wrAt wrT, wrT, wrW⟩, cp.of_quietView qv, sw.of_quietView qv⟩)
  | inClosePending hf ex =>
    obtain ⟨id0, fd0, ps, pend⟩ := ex
    cases d with
    | reply answers =>
      obtain ⟨keys, idx, q, hph, hqAt, _, _, hq3⟩ := ps
      obtain ⟨hqLen, hq0⟩ := hq3 rfl
      obtain ⟨su, rip, _, rsp, sw, sc, rfl, hph', q', hqAt', hpipes', _, hclosed'⟩ :=
        pipe_close_reply_step inv mi inv' hph hqAt hq0 pend step
      exact .inl (.inCloseRet su (hf.of_keep sc) rip rsp sw
        (StartingPost.of_closed hph' hqAt' (hpipes' ▸ hqLen) hclosed'))
    | _ =>
      obtain ⟨c, _, _, _, _, _, _⟩ := pend.call
      obtain ⟨qv, nc, sc⟩ := pending_nonreply_silent_prep mi c.selected (Option.get_mem c.present)
        (Cleanup.phase_of_pending c) pend.zombies (by intro _ h; cases h) step
      exact .inl (.inClosePending (hf.of_keep sc) ⟨id0, fd0, ps.of_silent inv' nc qv.nsm,
        pend.of_quietView qv⟩)
  | inCloseRet solo hf rip rsp sw post =>
    cases d with
    | run i =>
      obtain ⟨su, urip, ursp, _, ext, sc, rfl⟩ :=
        wrapper_ret_step inv solo (by decide) rip rsp sw step
      exact .inl (.toClock ⟨su, NoPrepFrames.of_pop hf sc, by rw [urip]; decide, ursp,
        post.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)⟩)
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (by intro _ h; cases h) step
      have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
      have hrsp : u.regValue .rsp = s.regValue .rsp := congrArg (fun x => x.regValue .rsp) qv.view.cpu
      exact .inl (.inCloseRet (solo_of_quietView qv solo) (hf.of_keep sc) (hrip.trans rip)
        (hrsp.trans rsp) (sw.of_quietView qv) (post.of_silent inv' nc qv.nsm))
  | toClock tc =>
    cases d with
    | run i =>
      rcases toClock_run_step inv inv' mi' tc step with h1 | h2
      · exact .inl h1
      · exact .inr (.inr h2)
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi tc.solo (by intro _ h; cases h) step
      exact .inl (.toClock (toClock_quiet inv' qv nc sc tc))

end ProvableZdr.Gate.Proof.Launch

import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkAll
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkBody
import ProvableZdr.Gate.Contracts.Receive.MainRowsA
import ProvableZdr.Gate.Contracts.Receive.WeightsHeader
import ProvableZdr.Gate.Contracts.Receive.ReadFrameMonitor
import ProvableZdr.Gate.Contracts.Wire.Entry
import ProvableZdr.Gate.Census.RunCensus

/-! # The read-section walk: one selected PID-1 instruction

`Walk.run_of` preserves the read-section invariant across a selected PID-1 instruction using
the machine, stack and control facts at its source. The instruction cases are

* outside `sourcePCs`: the target carries no fact (`into_walk`) and no read call is on top;
* the record point `0x400b5d`: the trail starts here;
* the main body (`mainPCs`): the step lemmas of `WalkRows.lean`, `WalkParse.lean` and
  `WalkBody.lean`, with the trace facts moved along the edge (`Walk.plain`);
* the two read calls `0x400b79`, `0x400ceb`: the pending read's facts enter the wrapper;
* the wrapper's rows before its SYSCALL, the SYSCALL (the facts move to the saved entry) and its
  RET (the returned read's facts land at `0x400b7e` or `0x400cf0`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Contracts.Wire
open Sub.SealSite (Kept kept_of_effect regIx writesOnly)

/-! ### Trace facts across a selected instruction -/

/-- A selected PID-1 instruction keeps the monitor's session and reads nothing. -/
theorem sess_run {h : List Edge} {s u : KernelState} {i : StepInputs} {es : List Event}
    (mi : MachineInv s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) : Sess h (h ++ [⟨s, .run i, u, es⟩]) := by
  obtain ⟨nil, nsm⟩ := ReceiveEndSilent.pid1_run_silent mi active.1 step
  subst nil
  exact ⟨(Receive.monAt_snoc_silent (h := h) (run_call_none s u i []) rfl
    (Receive.nsm_silent_of_eq (e := ⟨s, .run i, u, []⟩) nsm)).1,
    reads_snoc_nocall (run_call_none s u i [])⟩

/-- The origin of a trail is in a receiving phase. -/
theorem Since.receiving {h0 : List Edge} {s0 : KernelState} {w0 : Cursor} {h : List Edge}
    {s : KernelState} (since : Since h0 s0 w0 h s) :
    Receiving (monAt installed h0).session.phase := by
  have stored := since.record
  generalize (monAt installed h0).session.phase = ph at stored
  cases ph <;> first | constructor | exact False.elim stored

/-- A selected PID 1 at the record point is in the read site. -/
theorem site_record {h : List Edge} {s : KernelState} (sel : Control.selected s)
    (pc : s.RIP = 0x400b5d) : siteAt h s = .readFrame := by
  have guard : (s.external.current != some pid1 ||
      !(s.external.task? pid1).any (fun t => t.phase.isUser)) = false := by
    simp [sel.1, sel.2]
  unfold siteAt enterSite
  rw [guard, pc]
  rfl

/-! ### Facts at a visible context and facts owed at a target -/

theorem arms_checked : locTable.all (fun x =>
    (x.2 != .load || x.1 == 0x400fb8) && (x.2 != .weights || x.1 == 0x400da8) &&
      (x.2 != .request || x.1 == 0x400e89) && (x.2 != .attest || x.1 == 0x400d32)) = true := by
  decide

/-- The fact at a visible context of the read section, away from the four arm entries. -/
theorem Vis.post {pc : Nat} {h : List Edge} {s : KernelState} {ctx : Ctx} {loc : Loc}
    (vis : Vis pc h s ctx) (look : locTable.lookup pc = some loc)
    (notLoad : pc ≠ 0x400fb8) (notWeights : pc ≠ 0x400da8) (notReq : pc ≠ 0x400e89)
    (notAtt : pc ≠ 0x400d32) :
    ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧ Post (some loc) h0 h s ctx := by
  have ok := List.all_eq_true.mp arms_checked _ (mem_of_lookup look)
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at ok
  unfold Vis at vis
  rw [look] at vis
  cases loc <;> first
    | exact absurd (ok.1.1.1.resolve_left fun x => x rfl) notLoad
    | exact absurd (ok.1.1.2.resolve_left fun x => x rfl) notWeights
    | exact absurd (ok.1.2.resolve_left fun x => x rfl) notReq
    | exact absurd (ok.2.resolve_left fun x => x rfl) notAtt
    | exact vis

/-- The fact owed at a PC, with the trace facts, is the fact at a visible context there. -/
theorem Vis.of_post {pc : Nat} {h0 : List Edge} {s0 : KernelState} {w0 : Cursor} {h : List Edge}
    {s : KernelState} {ctx : Ctx} (since : Since h0 s0 w0 h s)
    (noChild : outstandingChild h = none)
    (fresh : (monAt installed h0).session.pending = .empty)
    (site : pc ∈ walkPCs → pc ≠ 0x400fb8 → pc ≠ 0x400da8 → pc ≠ 0x400e89 → pc ≠ 0x400d32 →
      siteAt h s = .readFrame)
    (c : Post (locTable.lookup pc) h0 h s ctx) : Vis pc h s ctx := by
  unfold Vis
  cases look : locTable.lookup pc with
  | none => trivial
  | some loc =>
    rw [look] at c
    by_cases l : loc = .load
    · subst l
      obtain ⟨body, ok, fed, buffer, len, byte⟩ := c
      exact ⟨⟨h0, s0, w0, body, since, ok, fed, buffer, len, byte⟩, noChild⟩
    by_cases wt : loc = .weights
    · subst wt
      obtain ⟨body, ok, fed, buffer, len, byte⟩ := c
      exact ⟨⟨h0, s0, w0, body, since, ok, fed, buffer, len, byte⟩, noChild⟩
    by_cases rq : loc = .request
    · subst rq
      obtain ⟨t, req, r12, body, ok, fed, buffer, len, byte⟩ := c
      exact ⟨⟨t, req, r12, h0, s0, w0, body, since, ok, fed, buffer, len, byte⟩, noChild⟩
    by_cases at_ : loc = .attest
    · subst at_
      obtain ⟨body, ok, fed, buffer, len, byte⟩ := c
      exact ⟨⟨h0, s0, w0, body, since, ok, fed, buffer, len, byte⟩, noChild⟩
    have notLoad : pc ≠ 0x400fb8 := by
      rintro rfl
      rw [lookup_load] at look
      exact l (Option.some.inj look).symm
    have notWeights : pc ≠ 0x400da8 := by
      rintro rfl
      rw [lookup_weights] at look
      exact wt (Option.some.inj look).symm
    have notReq : pc ≠ 0x400e89 := by
      rintro rfl
      rw [lookup_request] at look
      exact rq (Option.some.inj look).symm
    have notAtt : pc ≠ 0x400d32 := by
      rintro rfl
      rw [lookup_attest] at look
      exact at_ (Option.some.inj look).symm
    have trail : Trail h0 s0 w0 h s :=
      ⟨since, site (walkPC_of_lookup look) notLoad notWeights notReq notAtt, noChild, fresh⟩
    cases loc <;> first
      | exact (l rfl).elim
      | exact (wt rfl).elim
      | exact (rq rfl).elim
      | exact (at_ rfl).elim
      | exact ⟨h0, s0, w0, trail, c⟩

/-- A PC of the read section that is not an arm entry is inside the read site. -/
theorem inside_of_walk {pc : Nat} (mem : pc ∈ walkPCs) (notLoad : pc ≠ 0x400fb8)
    (notWeights : pc ≠ 0x400da8) (notReq : pc ≠ 0x400e89) (notAtt : pc ≠ 0x400d32) :
    pc ∈ insidePCs := by
  unfold insidePCs
  exact List.mem_append_left _
    (List.mem_filter.mpr ⟨mem, by simp [notLoad, notWeights, notReq, notAtt]⟩)

/-! ### A step of the main body that keeps the call stack -/

/-- The walk across a selected instruction that stays outside the wrapper: the fact owed at its
target, with the trace facts moved along the edge. -/
theorem Walk.plain {h0 : List Edge} {s0 : KernelState} {w0 : Cursor} {h : List Edge}
    {s u : KernelState} {i : StepInputs} {es : List Event} (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (row : Pid1Phase.RunRow s u) (outside : u.RIP.toNat ∉ wrapperPCs)
    (trail : Trail h0 s0 w0 h s) (mem : Mem s u)
    (lands : Lands h0 (h ++ [⟨s, .run i, u, es⟩]) u) : Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  have selU := selected_of_row row active
  have calm : Calm h ⟨s, .run i, u, es⟩ := Calm.run mi active step mem.1 mem.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ctx vis
    cases visible_selected selU vis
    refine Vis.of_post (pc := u.RIP.toNat) (trail.since.calm calm) (calm.child trail.noChild)
      trail.fresh (fun inWalk notLoad notWeights notReq notAtt => ?_) lands
    exact (siteAt_snoc_none (e := ⟨s, .run i, u, es⟩)
      (enterSite_none_of_inside
        (inside_of_walk inWalk notLoad notWeights notReq notAtt))).trans trail.site
  · intro ctx vis inW _
    cases visible_selected selU vis
    exact absurd inW outside
  · intro ctx vis inW _
    cases visible_selected selU vis
    exact absurd inW outside
  · intro task entry found carries
    exact (Sub.Pid1Stack.noCarries_of_selected selU found carries).elim

/-! ### The steps of the main body -/

/-- The PCs whose step needs only the clause at the PC. -/
def plainPCs : List Nat := [
  0x400b66, 0x400b69, 0x400b6f, 0x400b70, 0x400b73, 0x400b76, 0x400b7e, 0x400b82, 0x400b84,
  0x400b87, 0x400b8d, 0x400b90, 0x400b96, 0x400b99, 0x400b9c, 0x400b9e, 0x400ba3, 0x400ba6,
  0x400bab, 0x400bad, 0x400bb3, 0x400bb9, 0x400bbd, 0x400bc1, 0x400bc4, 0x400bc7, 0x400bcd,
  0x400bd2, 0x400bd5, 0x400bde, 0x400be6, 0x400bf1, 0x400bf9, 0x400bfc, 0x400c09, 0x400c10,
  0x400c1b, 0x400c23, 0x400c2e, 0x400c36, 0x400c48, 0x400c4a, 0x400c54, 0x400c59,
  0x400c5e, 0x400c62, 0x400c65, 0x400c6c, 0x400c74, 0x400c7b, 0x400c83, 0x400c8a, 0x400c92,
  0x400c99, 0x400c9e, 0x400ca5, 0x400cad, 0x400caf, 0x400cb7, 0x400cbd, 0x400cc4, 0x400cca,
  0x400ccf, 0x400cd1, 0x400cd8, 0x400cdf, 0x400ce5, 0x400ce8, 0x400cf0, 0x400cf4, 0x400cf6,
  0x400cf9, 0x400cff, 0x400d02, 0x400d08, 0x400d0b, 0x400d0e, 0x400d10, 0x400d17, 0x400d1b,
  0x400d28, 0x400d2c, 0x400d9e, 0x400da2, 0x400e7a, 0x400e7d, 0x400e80, 0x400e83, 0x400fae,
  0x400fb2]

/-- The PCs of the main body whose step keeps the call stack: `plainPCs`, the three switches, the
body loop's top and the WEIGHTS state test (which reads the walk's origin). -/
def mainPCs : List Nat := plainPCs ++ [0x400bd7, 0x400c02, 0x400ce2, 0x400d21, 0x400c41]

theorem plainSteps : ∀ n ∈ plainPCs, StepFrom (BitVec.ofNat 64 n) (locTable.lookup n) := by
  simp only [plainPCs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨s_b66, s_b69, s_b6f, s_b70, s_b73, s_b76, s_b7e, s_b82, s_b84, s_b87, s_b8d, s_b90, s_b96,
    s_b99, s_b9c, s_b9e_magic, s_ba3_magic, s_ba6_magic, s_bab_magic, s_bad_magic, s_bb3_magic, s_bb9, s_bbd, s_bc1, s_bc4, s_bc7,
    s_bcd, s_bd2, s_bd5, s_bde, s_be6, s_bf1, s_bf9, s_bfc, s_c09, s_c10, s_c1b, s_c23, s_c2e,
    s_c36, s_c48, s_c4a, s_c54, s_c59, s_c5e, s_c62, s_c65, s_c6c, s_c74, s_c7b, s_c83,
    s_c8a, s_c92, s_c99, s_c9e, s_ca5, s_cad, s_caf, s_cb7, s_cbd, s_cc4, s_cca, s_ccf, s_cd1,
    s_cd8, s_cdf, s_ce5, s_ce8, s_cf0, s_cf4, s_cf6, s_cf9, s_cff, s_d02, s_d08, s_d0b, s_d0e,
    s_d10, s_d17, s_d1b_flags, s_d28, s_d2c, s_d9e, s_da2, s_e7a, s_e7d, s_e80, s_e83, s_fae, s_fb2⟩

/-- Table facts of `mainPCs`: inside `gate_main`'s body, each with a clause that is not an arm
entry's, outside the wrapper and no CALL. -/
def mainOk (n : Nat) : Bool :=
  decide (0x40098e ≤ n) && decide (n < 0x4011a0) &&
    !(decide (0x4009a6 ≤ n) && decide (n ≤ 0x4009b4)) &&
    (locTable.lookup n).isSome && n != 0x400fb8 && n != 0x400da8 && !wrapperPCs.contains n &&
    n != 0x400e89 && n != 0x400d32

theorem mainPCs_checked : mainPCs.all mainOk = true := by decide

theorem main_body {n : Nat} (ok : mainOk n = true) : Receive.MainRows.InMainBody n := by
  simp only [mainOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at ok
  refine ⟨ok.1.1.1.1.1.1.1.1, ok.1.1.1.1.1.1.1.2, fun bad => ?_⟩
  rcases ok.1.1.1.1.1.1.2 with a | a
  · exact a bad.1
  · exact a bad.2

/-- One instruction of the main body: the fact owed at its target from the fact at its PC. -/
theorem step_main_of {h0 : List Edge} {s0 : KernelState} {w0 : Cursor} {h s w i u es}
    (inv : Invariant installed h s w) (mi : MachineInv s) (rsp : s.regValue .rsp = 0x44bfa0)
    (switch : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (inside : s.RIP.toNat ∈ mainPCs)
    (trail : Trail h0 s0 w0 h s) (c : Post (locTable.lookup s.RIP.toNat) h0 h s (cap s)) :
    Mem s u ∧ Lands h0 (h ++ [⟨s, .run i, u, es⟩]) u := by
  have sess : Sess h (h ++ [⟨s, .run i, u, es⟩]) := sess_run mi active step
  have recv := trail.since.receiving
  rcases List.mem_append.mp inside with plain | special
  · exact plainSteps _ plain inv active step
      (by rw [BitVec.ofNat_toNat]; exact (BitVec.setWidth_eq s.RIP).symm) rsp sess recv c
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at special
    rcases special with pc | pc | pc | pc | pc
    · have rip : s.RIP = 0x400bd7 := BitVec.toNat_inj.mp pc
      rw [pc] at c
      exact s_bd7 inv active step rip sess (switch .mainOp rip) c
    · have rip : s.RIP = 0x400c02 := BitVec.toNat_inj.mp pc
      rw [pc] at c
      exact s_c02 inv active step rip sess (switch .mainTag rip) c
    · have rip : s.RIP = 0x400ce2 := BitVec.toNat_inj.mp pc
      rw [pc] at c
      exact s_ce2 inv active step rip sess trail.site recv c
    · have rip : s.RIP = 0x400d21 := BitVec.toNat_inj.mp pc
      rw [pc] at c
      exact s_d21 inv active step rip sess (switch .mainPhase rip) c
    · have rip : s.RIP = 0x400c41 := BitVec.toNat_inj.mp pc
      rw [pc] at c
      exact s_c41 inv active step rip sess trail.since c

/-! ### The record point -/

theorem buffered_start {h h' : List Edge} (sess : Sess h h')
    (fresh : (monAt installed h).session.pending = .empty) : Buffered h h' .empty := by
  refine ⟨?_, sess.2.trans ByteArray.append_empty.symm⟩
  rw [sess.1]
  generalize (monAt installed h).session = σ at fresh
  cases σ
  cases fresh
  rfl

/-- The record point `0x400b5d` clears the header buffer's first word; the trail starts here. -/
theorem Walk.start_of {h s w i u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (rsp : s.regValue .rsp = 0x44bfa0) (prep : Extra.HeaderPrep h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = 0x400b5d) : Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  obtain ⟨row, _, _⟩ := F400980P0.step400b5d inv active pc step
  obtain ⟨eff, keep, away, files⟩ := storeRow F400980P0.row400b5d m active pc step
    (a := s.regValue .rsp + 8) (v := (0 : BitVec 64)) rfl 0x44bfa8 0x44bfb0 (by rw [rsp]; decide)
  have rip : u.RIP = 0x400b66 := eff.rip.trans rfl
  have recv0 : Receiving (monAt installed h).session.phase := by
    have stored := inv.endpoint.memory.record ⟨active.1, active.2, pc⟩
    generalize (monAt installed h).session.phase = ph at stored
    cases ph <;> first | constructor | exact False.elim stored
  have since : Since h s w h s :=
    ⟨inv, active, pc, ⟨[], by simp, by simp⟩, fun _ _ => rfl, fun _ ready => ready, rfl,
      FreshActive.of_receiving recv0⟩
  have recv := since.receiving
  obtain ⟨_, _, cursor, _⟩ := prep (cap s) (Control.activeContext active.1 active.2)
    (by change s.RIP.toNat ∈ Extra.headerPcs; rw [pc]; decide)
  have fresh : (monAt installed h).session.pending = .empty := cursor.pending.trans (by rfl)
  have trail : Trail h s w h s :=
    ⟨since, site_record active pc, Receive.no_child_when_receiving inv recv, fresh⟩
  have sess : Sess h (h ++ [⟨s, .run i, u, es⟩]) := sess_run mi active step
  exact Walk.plain mi active step row (by rw [rip]; decide) trail
    ⟨fun a st => away a (by rcases st with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), files (by decide)⟩
    (lands_of (x := 0x400b66) (ol := some .setup) rip (by decide) (buffered_start sess fresh))

/-! ### The wrapper before its SYSCALL -/

/-- A wrapper row before the SYSCALL assigns one register, which no pending fact reads. -/
theorem Walk.wrapperRow_of (row : GateEffectSite) (d : X86.Syntax.Reg) (next : BitVec 64)
    (spec : StepSpec row.pc (.ord .keep (.fall next))) {h s w i u es}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = row.pc) (walk : Walk h s)
    (src : row.pc.toNat ∈ wrapperPCs ∧ row.pc.toNat ≠ 0x4000d0 := by decide)
    (tgt : next.toNat ∈ wrapperPCs ∧ next.toNat ≠ 0x4000d0 ∧
      locTable.lookup next.toNat = none := by decide)
    (free : d ∉ [X86.Syntax.Reg.r12, .r13, .r14, .r15] := by decide)
    (noMem : ∀ st, WriteCensus.effectNoMemWrites (row.effect st) = true := by intro _; rfl)
    (only : ∀ st, writesOnly (row.effect st).components d = true := by intro _; rfl) :
    Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨rrow, ⟨_, keep⟩, rip, _⟩ := spec inv active pc step
  obtain ⟨eff, ext⟩ :=
    Pid1Entries.plain row inv.endpoint.refined.machine active pc step noMem
  have k : Kept d s u := kept_of_effect eff (only _)
  have reg : ∀ r ∈ [X86.Syntax.Reg.r12, .r13, .r14, .r15], (cap u).get r = (cap s).get r :=
    fun r mem => k.get r fun eq => free (eq ▸ mem)
  have selU := selected_of_row rrow active
  have calm : Calm h ⟨s, .run i, u, es⟩ := Calm.run_ext mi active step ext
  have sess : Sess h (h ++ [⟨s, .run i, u, es⟩]) := ⟨calm.session, calm.reads⟩
  have visS := Control.activeContext active.1 active.2
  have inS : (cap s).RIP.toNat ∈ wrapperPCs := by
    change s.RIP.toNat ∈ _
    rw [pc]
    exact src.1
  have notRetS : ¬ (cap s).RIP.toNat = 0x4000d0 := by
    change ¬ s.RIP.toNat = _
    rw [pc]
    exact src.2
  have notRetU : ¬ (cap u).RIP.toNat = 0x4000d0 := by
    change ¬ u.RIP.toNat = _
    rw [rip]
    exact tgt.2.1
  have site : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = siteAt h s :=
    siteAt_snoc_none (e := ⟨s, .run i, u, es⟩) (enterSite_none_of_inside (by
      unfold insidePCs
      rw [rip]
      exact List.mem_append_right _ tgt.1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ctx vis
    cases visible_selected selU vis
    refine Vis.off ?_ _ _ _
    change locTable.lookup u.RIP.toNat = none
    rw [rip]
    exact tgt.2.2
  · intro ctx vis inW caller
    cases visible_selected selU vis
    obtain ⟨h0, s0, w0, trail, fact⟩ :=
      walk.header (cap s) visS inS ((caller_keep keep _).mp caller)
    rw [ite_eq_right notRetS] at fact
    refine ⟨h0, s0, w0, Trail.calm (e := ⟨s, .run i, u, es⟩) trail calm (site.trans trail.site), ?_⟩
    rw [ite_eq_right notRetU]
    exact fact.move sess (reg _ (by decide))
  · intro ctx vis inW caller
    cases visible_selected selU vis
    obtain ⟨h0, s0, w0, trail, fact⟩ :=
      walk.body (cap s) visS inS ((caller_keep keep _).mp caller)
    rw [ite_eq_right notRetS] at fact
    refine ⟨h0, s0, w0, Trail.calm (e := ⟨s, .run i, u, es⟩) trail calm (site.trans trail.site), ?_⟩
    rw [ite_eq_right notRetU]
    exact fact.move sess (reg _ (by decide)) (reg _ (by decide)) (reg _ (by decide))
  · intro task entry found carries
    exact (Sub.Pid1Stack.noCarries_of_selected selU found carries).elim


/-! ### The wrapper's SYSCALL -/

/-- `SYSCALL` saves every register but RCX and R11. -/
theorem syscall_reg {s : KernelState} {bits : List Bool} {r : X86.Syntax.Reg}
    (ne1 : 1 ≠ r.fin.val) (ne11 : 11 ≠ r.fin.val) :
    (Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s bits))).get r =
      (cap s).get r := by
  change (Syscall.afterSyscall (attemptState s bits)).GPR[r.fin.val] = s.GPR[r.fin.val]
  rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ ne11, Vector.getElem_set_ne _ _ ne1]

/-- Replacing PID 1's task by one in the same address space keeps its memory. -/
theorem gateByteData_setTask {k : KernelData} {t t' : Task} (found : k.task? pid1 = some t)
    (space : t'.space = t.space) (a : Nat) :
    gateByteData (k.setTask pid1 t') a = gateByteData k a := by
  unfold gateByteData
  rw [task?_setTask]
  simp only [ite_true, KernelData.space?, KernelData.setTask, found, bind, Option.bind, space]

/-- The wrapper's SYSCALL: the pending read's facts move to the saved entry. -/
theorem Walk.syscall_of {h s w i u es} (inv : Invariant installed h s w)
    (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = 0x4000ce) (walk : Walk h s) : Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨task, found, ran⟩ := wire_syscall_entry inv active (.inl pc) i
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans step)
  have foundU : (Syscall.pending s pid1 task i.bits).external.task? pid1 = some
      { task with phase := (.syscall
          ⟨Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))⟩) } := by
    simp [Syscall.pending, task?_setTask]
  have saved : ∀ entry, Coverage.Carries (Task.Phase.syscall
      ⟨Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))⟩) entry →
      entry = ⟨Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))⟩ :=
    fun _ carries => carries_syscall carries
  have hidden := hidden_of_carries foundU (.inl rfl)
  have keep : stackChange ⟨s, .run i, Syscall.pending s pid1 task i.bits, []⟩ = .keep :=
    stackChange_of_keepPC (by
      change gateKeepsFrames s.RIP.toNat = true
      rw [pc]
      decide +kernel)
  have calm : Calm h ⟨s, .run i, Syscall.pending s pid1 task i.bits, []⟩ := by
    refine Calm.run mi active step (fun a _ => ?_) (fun off ready => ?_)
    · change gateByteData (s.external.setTask pid1 _) a = gateByteData s.external a
      exact gateByteData_setTask found (by rfl) a
    · exact Receive.ReadBssRel.modelFileReady (buf := 0) (count := 0)
        (Receive.ReadBssRel.of_setTask_pid1 0 0 s.external task _ found rfl rfl)
        (fun i lt => absurd lt (Nat.not_lt_zero i)) ready
  have sess : Sess h (h ++ [⟨s, .run i, Syscall.pending s pid1 task i.bits, []⟩]) := ⟨calm.session, calm.reads⟩
  have site : siteAt (h ++ [⟨s, .run i, Syscall.pending s pid1 task i.bits, []⟩])
      (Syscall.pending s pid1 task i.bits) = siteAt h s :=
    siteAt_snoc_none (e := ⟨s, .run i, Syscall.pending s pid1 task i.bits, []⟩)
      (enterSite_none_of_unselected fun sel =>
        Sub.Pid1Stack.noCarries_of_selected sel foundU (.inl rfl))
  have visS := Control.activeContext active.1 active.2
  have inS : (cap s).RIP.toNat ∈ wrapperPCs := by
    change s.RIP.toNat ∈ _
    rw [pc]
    decide
  have notRetS : ¬ (cap s).RIP.toNat = 0x4000d0 := by
    change ¬ s.RIP.toNat = _
    rw [pc]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ctx vis
    rw [hidden] at vis
    cases vis
  · intro ctx vis
    rw [hidden] at vis
    cases vis
  · intro ctx vis
    rw [hidden] at vis
    cases vis
  · intro task' entry found' carries
    cases Option.some.inj (foundU.symm.trans found')
    cases saved entry carries
    refine ⟨fun caller => ?_, fun caller => ?_⟩
    · obtain ⟨h0, s0, w0, trail, fact⟩ :=
        walk.header (cap s) visS inS ((caller_keep keep _).mp caller)
      rw [ite_eq_right notRetS] at fact
      exact ⟨h0, s0, w0, Trail.calm (e := ⟨s, .run i, _, []⟩) trail calm (site.trans trail.site),
        fact.move sess (syscall_reg (by decide) (by decide))⟩
    · obtain ⟨h0, s0, w0, trail, fact⟩ :=
        walk.body (cap s) visS inS ((caller_keep keep _).mp caller)
      rw [ite_eq_right notRetS] at fact
      exact ⟨h0, s0, w0, Trail.calm (e := ⟨s, .run i, _, []⟩) trail calm (site.trans trail.site),
        fact.move sess (syscall_reg (by decide) (by decide)) (syscall_reg (by decide) (by decide))
          (syscall_reg (by decide) (by decide))⟩


/-! ### The two read calls -/

theorem push_bytes {a v : BitVec 64} {x : Nat × UInt8}
    (mem : x ∈ writeBytes ⟨(Operand.mem a : Operand 64), v⟩) :
    ∃ j < 8, x.1 = (a + BitVec.ofNat 64 j).toNat := by
  simp only [writeBytes, List.mem_map, List.mem_range] at mem
  obtain ⟨j, lt, rfl⟩ := mem
  exact ⟨j, lt, rfl⟩

/-- A read call enters the wrapper with the pending read's facts. -/
theorem Walk.call_of {h s w i u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (rsp : s.regValue .rsp = 0x44bfa0)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = 0x400b79 ∨ s.RIP = 0x400ceb) (walk : Walk h s) :
    Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have direct : gateCallLength s.RIP.toNat = some 5 := by
    rcases pc with pc | pc <;> rw [pc] <;> decide +kernel
  have target : relativeBranchAt s.RIP.toNat = some 0x4000c0 := by
    rcases pc with pc | pc <;> rw [pc] <;> decide +kernel
  obtain ⟨rfl, selU, rip, _, _, regs, ext, stack⟩ :=
    Receive.direct_call_with_slot m active direct target step
  have range : ∀ j < 8, 0x44bf98 ≤ (s.regValue .rsp - 8 + BitVec.ofNat 64 j).toNat ∧
      (s.regValue .rsp - 8 + BitVec.ofNat 64 j).toNat < 0x44bfa0 := by
    rw [rsp]
    decide
  have calm : Calm h ⟨s, .run i, u, []⟩ := by
    refine Calm.run mi active step (fun a st => ?_) (fun off ready => ?_)
    · refine WriteCensus.gateByte_of_applyByteStores m active ext fun x mem eq => ?_
      obtain ⟨j, lt, at_⟩ := push_bytes mem
      have := range j lt
      rcases st with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · refine Receive.ModelFileReady.of_applyByteStores m active ext (fun x mem j lt eq => ?_) ready
      obtain ⟨k, ltk, at_⟩ := push_bytes mem
      have := range k ltk
      omega
  have sess : Sess h (h ++ [⟨s, .run i, u, []⟩]) := ⟨calm.session, calm.reads⟩
  have visS := Control.activeContext active.1 active.2
  have old := walk.visible (cap s) visS
  have notRetU : ¬ (cap u).RIP.toNat = 0x4000d0 := by
    change ¬ u.RIP.toNat = _
    rw [rip]
    decide
  have site : siteAt (h ++ [⟨s, .run i, u, []⟩]) u = siteAt h s :=
    siteAt_snoc_none (e := ⟨s, .run i, u, []⟩) (enterSite_none_of_inside (by
      rw [rip]
      decide))
  have top : ∀ {n : Nat}, Caller (h ++ [⟨s, .run i, u, []⟩]) n → s.RIP.toNat = n := by
    rintro n ⟨f, head, at_⟩
    rw [stack] at head
    cases Option.some.inj head
    exact at_
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ctx vis
    cases visible_selected selU vis
    refine Vis.off ?_ _ _ _
    change locTable.lookup u.RIP.toNat = none
    rw [rip]
    decide
  · intro ctx vis inW caller
    cases visible_selected selU vis
    have at_ := top caller
    rcases pc with pc | pc
    · obtain ⟨h0, s0, w0, trail, c⟩ := old.post (loc := .hdrPend)
        (by change locTable.lookup s.RIP.toNat = _; rw [pc]; decide)
        (by change s.RIP.toNat ≠ _; rw [pc]; decide) (by change s.RIP.toNat ≠ _; rw [pc]; decide)
        (by change s.RIP.toNat ≠ _; rw [pc]; decide) (by change s.RIP.toNat ≠ _; rw [pc]; decide)
      refine ⟨h0, s0, w0, Trail.calm (e := ⟨s, .run i, u, []⟩) trail calm (site.trans trail.site),
        ?_⟩
      rw [ite_eq_right notRetU]
      exact HeaderPending.move (ctx := cap s) sess (regs 13 (by decide)) c
    · rw [pc] at at_
      exact absurd at_ (by decide)
  · intro ctx vis inW caller
    cases visible_selected selU vis
    have at_ := top caller
    rcases pc with pc | pc
    · rw [pc] at at_
      exact absurd at_ (by decide)
    · obtain ⟨h0, s0, w0, trail, c⟩ := old.post (loc := .bodyPend)
        (by change locTable.lookup s.RIP.toNat = _; rw [pc]; decide)
        (by change s.RIP.toNat ≠ _; rw [pc]; decide) (by change s.RIP.toNat ≠ _; rw [pc]; decide)
        (by change s.RIP.toNat ≠ _; rw [pc]; decide) (by change s.RIP.toNat ≠ _; rw [pc]; decide)
      refine ⟨h0, s0, w0, Trail.calm (e := ⟨s, .run i, u, []⟩) trail calm (site.trans trail.site),
        ?_⟩
      rw [ite_eq_right notRetU]
      exact BodyPending.move (ctx := cap s) sess (regs 12 (by decide)) (regs 14 (by decide))
        (regs 15 (by decide)) c
  · intro task entry found carries
    exact (Sub.Pid1Stack.noCarries_of_selected selU found carries).elim

/-! ### The wrapper's RET -/

open X86 X86.Machine X86.UserProcess X86Proofs.Lift LinuxUserProofs.EngineProjection in
/-- The wrapper's RET keeps RAX and R12 to R15. -/
theorem ret_regs {h s u i es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4000d0) (run : Engine.step P s (.run i) = .next u es) :
    (cap u).get .rax = (cap s).get .rax ∧ (cap u).get .r12 = (cap s).get .r12 ∧
    (cap u).get .r13 = (cap s).get .r13 ∧ (cap u).get .r14 = (cap s).get .r14 ∧
    (cap u).get .r15 = (cap s).get .r15 := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [pc]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [pc]; decide
  have gate := m.gateAt active lo hi
  have site : s.RIP ∈ retGuardRows.map RetGuardRow.pc := by rw [pc]; decide +kernel
  obtain ⟨r, _, atPC⟩ := List.mem_map.mp site
  have pre := r.pre gate atPC.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have text : ∀ x ∈ codeRange s.RIP [0xc3], x ∈ Img.code := by
    rw [pc]
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0xd0 1 <;> decide +kernel
  have fetch := m.fetch active text
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  have single : s.RIP.toNat ∉ ReleasePC.repeatString := by rw [pc]; decide
  obtain ⟨v, step, _, holds, _⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready single i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  cases (Step.Result.next.inj (step.symm.trans run)).1
  exact ⟨holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl,
    holds.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,
    holds.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl,
    holds.agrees.agree (.reg 14) (of_decide_eq_true rfl) rfl,
    holds.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl⟩

set_option maxRecDepth 32768 in
theorem allEntries_callRet : All.allEntries.all (callOk walkPCs) = true := by
  decide +kernel

/-- A RET that lands on one of the walk's PCs returns from a read call. -/
theorem ret_arrival_of {h s w} {u : KernelState} (inv : Invariant installed h s w)
    (retTop : Pid1Phase.RetSuccessor s → ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation)
    (active : Control.selected s) (ret : Pid1Phase.RetSuccessor s) (top : u.RIP = stackTop s)
    (target : u.RIP.toNat ∈ walkPCs) :
    ∃ f tail, callStack h = f :: tail ∧ readCall f ∧ u.RIP = f.continuation := by
  obtain ⟨f, tail, head, cont⟩ := retTop ret
  have live : f ∈ callStack h := head ▸ List.mem_cons_self
  obtain ⟨rowOk, _⟩ := Sub.Pid1Stack.frame_callTop inv live
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin live
  obtain ⟨_, hiPC⟩ := LiveCryptoDF.reached_bounds (Sub.Pid1Stack.reached_of_call len)
  have value := Sub.Pid1Stack.cont_toNat rowOk hiPC
  obtain ⟨np, rowMem⟩ := Sub.Pid1Stack.frame_row inv live
  have ok := List.all_eq_true.mp allEntries_callRet _ rowMem
  have landed : walkPCs.contains (f.edge.before.RIP.toNat + f.length) = true := by
    apply List.contains_iff_mem.mpr
    have eq : u.RIP.toNat = f.edge.before.RIP.toNat + f.length := by
      rw [top, cont]
      exact value
    rw [← eq]
    exact target
  simp only [callOk, landed, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at ok
  exact ⟨f, tail, head, ok, top.trans cont⟩


/-- The wrapper's RET: a returned read's facts land at the PC behind its call. -/
theorem Walk.ret_of {h s w i u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (sk : Skel h s)
    (retTop : Pid1Phase.RetSuccessor s → ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = 0x4000d0) (walk : Walk h s) : Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  obtain ⟨row, ⟨_, pop⟩, retS, top⟩ := F4000c0.step4000d0 inv active pc step
  obtain ⟨_, _, _, _, ext⟩ := gate_ret_execution m active (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  obtain ⟨rax, r12, r13, r14, r15⟩ := ret_regs m active pc step
  have selU := selected_of_row row active
  have calm : Calm h ⟨s, .run i, u, es⟩ := Calm.run_ext mi active step ext
  have sess : Sess h (h ++ [⟨s, .run i, u, es⟩]) := ⟨calm.session, calm.reads⟩
  have visS := Control.activeContext active.1 active.2
  have inS : (cap s).RIP.toNat ∈ wrapperPCs := by
    change s.RIP.toNat ∈ _
    rw [pc]
    decide
  have isRet : (cap s).RIP.toNat = 0x4000d0 := by
    change s.RIP.toNat = _
    rw [pc]
    rfl
  have noCaller : ¬ ReadCaller (h ++ [⟨s, .run i, u, es⟩]) := by
    intro rc
    rcases readCaller_snoc sk.below rc with ⟨keep, _⟩ | ⟨f, push, _⟩
    · rw [pop] at keep
      cases keep
    · rw [pop] at push
      cases push
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ctx vis
    cases visible_selected selU vis
    cases look : locTable.lookup u.RIP.toNat with
    | none => exact Vis.off look _ _ _
    | some loc =>
      obtain ⟨f, tail, head, call, cont⟩ :=
        ret_arrival_of inv retTop active retS top (walkPC_of_lookup look)
      have live : f ∈ callStack h := by
        rw [head]
        exact List.mem_cons_self
      have site : u.RIP.toNat ∈ walkPCs → u.RIP.toNat ≠ 0x400fb8 → u.RIP.toNat ≠ 0x400da8 →
          u.RIP.toNat ≠ 0x400e89 → u.RIP.toNat ≠ 0x400d32 →
          siteAt (h ++ [⟨s, .run i, u, es⟩]) u = siteAt h s :=
        fun inWalk notLoad notWeights notReq notAtt =>
        siteAt_snoc_none (e := ⟨s, .run i, u, es⟩)
          (enterSite_none_of_inside (inside_of_walk inWalk notLoad notWeights notReq notAtt))
      rcases readCall_continuation live call with ⟨at_, dest⟩ | ⟨at_, dest⟩
      · obtain ⟨h0, s0, w0, trail, fact⟩ :=
          walk.header (cap s) visS inS ⟨f, by rw [head]; rfl, at_⟩
        rw [ite_eq_left isRet] at fact
        exact Vis.of_post (pc := u.RIP.toNat) (trail.since.calm calm)
          (calm.child trail.noChild) trail.fresh
          (fun a b c d e => (site a b c d e).trans trail.site)
          (lands_of (x := 0x400b7e) (ol := some .hdrRet) (cont.trans dest) (by decide)
            (HeaderRet.move sess ext rax r13 fact))
      · obtain ⟨h0, s0, w0, trail, fact⟩ :=
          walk.body (cap s) visS inS ⟨f, by rw [head]; rfl, at_⟩
        rw [ite_eq_left isRet] at fact
        exact Vis.of_post (pc := u.RIP.toNat) (trail.since.calm calm)
          (calm.child trail.noChild) trail.fresh
          (fun a b c d e => (site a b c d e).trans trail.site)
          (lands_of (x := 0x400cf0) (ol := some .bodyRet) (cont.trans dest) (by decide)
            (BodyRet.move sess ext rax r12 r14 r15 fact))
  · intro ctx vis inW caller
    exact (noCaller (.inl caller)).elim
  · intro ctx vis inW caller
    exact (noCaller (.inr caller)).elim
  · intro task entry found carries
    exact (Sub.Pid1Stack.noCarries_of_selected selU found carries).elim


/-! ### The run step -/

theorem sources_checked : sourcePCs.all (fun n =>
    n == 0x400b5d || mainPCs.contains n || n == 0x400b79 || n == 0x400ceb ||
      wrapperPCs.contains n) = true := by
  decide

theorem reads_source : ReleasePC.headerRead ∈ sourcePCs ∧ ReleasePC.bodyRead ∈ sourcePCs := by
  decide

/-- One selected PID-1 instruction keeps the walk. -/
theorem Walk.run_of {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (walk : Walk h s) (sk : Skel h s) (prep : Extra.HeaderPrep h s)
    (rsp : s.RIP.toNat ∈ mainPCs ++ [0x400b5d, 0x400b79, 0x400ceb] → s.regValue .rsp = 0x44bfa0)
    (switch : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (retTop : Pid1Phase.RetSuccessor s → ∃ f tail, callStack h = f :: tail ∧ stackTop s = f.continuation)
    (predecessor : Control.selected u → u.RIP.toNat ∈ walkPCs → s.RIP.toNat ∈ sourcePCs) :
    Walk (h ++ [⟨s, .run i, u, es⟩]) u := by
  have visS := Control.activeContext active.1 active.2
  by_cases src : s.RIP.toNat ∈ sourcePCs
  · have ok := List.all_eq_true.mp sources_checked _ src
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
    rcases ok with (((start | main) | hdr) | bdy) | wrap
    · exact Walk.start_of inv mi (rsp (by rw [start]; decide)) prep active step (BitVec.toNat_inj.mp start)
    · have okM := List.all_eq_true.mp mainPCs_checked _ main
      have body := main_body okM
      simp only [mainOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
        Option.isSome_iff_exists] at okM
      obtain ⟨⟨⟨⟨⟨⟨_, loc, look⟩, notLoad⟩, notWeights⟩, notWrapB⟩, notReq⟩, notAtt⟩ := okM
      have notWrap : s.RIP.toNat ∉ wrapperPCs := fun inW => by
        rw [List.contains_iff_mem.mpr inW] at notWrapB
        cases notWrapB
      obtain ⟨h0, s0, w0, trail, c⟩ :=
        (walk.visible (cap s) visS).post look notLoad notWeights notReq notAtt
      have c' : Post (locTable.lookup s.RIP.toNat) h0 h s (cap s) := by
        rw [look]
        exact c
      obtain ⟨mem, lands⟩ := step_main_of inv mi (rsp (List.mem_append_left _ main)) switch active step main trail c'
      cases region_run_of inv active step switch (source_region src) with
      | sys _ _ pc =>
        rw [pc] at notWrap
        exact absurd (by decide) notWrap
      | plain row keep next wrapper =>
        exact Walk.plain mi active step row (fun inU => notWrap (wrapper.mp inU))
          trail mem lands
      | call row len push next outside wrapper =>
        refine Walk.plain mi active step row (fun inU => ?_) trail mem lands
        have calls : mainPCs.all (fun n => n != ReleasePC.headerRead && n != ReleasePC.bodyRead) =
            true := by decide
        have neither := List.all_eq_true.mp calls _ main
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at neither
        rcases wrapper.mp inU with a | a
        · exact neither.1 a
        · exact neither.2 a
      | ret row pop top site pc =>
        rcases pc with pc | pc
        · rw [pc] at notWrap
          exact absurd (by decide) notWrap
        · exact (body.2.2 ⟨by rw [pc]; decide, by rw [pc]; decide⟩).elim
    · exact Walk.call_of inv mi (rsp (by rw [hdr]; decide)) active step (.inl (BitVec.toNat_inj.mp hdr)) walk
    · exact Walk.call_of inv mi (rsp (by rw [bdy]; decide)) active step (.inr (BitVec.toNat_inj.mp bdy)) walk
    · simp only [wrapperPCs, List.mem_cons, List.not_mem_nil, or_false] at wrap
      rcases wrap with a | a | a | a | a | a
      · exact Walk.wrapperRow_of F4000c0.row4000c0 .r10 0x4000c3 F4000c0.step4000c0 inv mi active step
          (BitVec.toNat_inj.mp a) walk
      · exact Walk.wrapperRow_of F4000c0.row4000c3 .r8 0x4000c6 F4000c0.step4000c3 inv mi active step
          (BitVec.toNat_inj.mp a) walk
      · exact Walk.wrapperRow_of F4000c0.row4000c6 .r9 0x4000c9 F4000c0.step4000c6 inv mi active step
          (BitVec.toNat_inj.mp a) walk
      · exact Walk.wrapperRow_of F4000c0.row4000c9 .rax 0x4000ce F4000c0.step4000c9 inv mi active step
          (BitVec.toNat_inj.mp a) walk
      · exact Walk.syscall_of inv mi active step (BitVec.toNat_inj.mp a) walk
      · exact Walk.ret_of inv mi sk retTop active step (BitVec.toNat_inj.mp a) walk
  · -- no fact is owed at the target, and no read call is on top
    have noCaller : ¬ ReadCaller (h ++ [⟨s, .run i, u, es⟩]) := by
      intro rc
      rcases readCaller_snoc sk.below rc with ⟨_, old⟩ | ⟨f, push, call⟩
      · exact src (wrapper_source (sk.inWrapper old _ visS))
      · have at_ : f.edge.before.RIP.toNat = s.RIP.toNat := by rw [(push_edge push).1]
        rcases call with a | a
        · exact src (by rw [← at_, a]; exact reads_source.1)
        · exact src (by rw [← at_, a]; exact reads_source.2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ctx vis
      cases look : locTable.lookup ctx.RIP.toNat with
      | none => exact Vis.off look _ _ _
      | some loc =>
        rcases Census.pid1_run_row_or_syscall inv active step with
          row | ⟨task, entry, found, phase, _⟩
        · have selU := selected_of_row row active
          cases visible_selected selU vis
          exact (src (predecessor selU (walkPC_of_lookup look))).elim
        · rw [hidden_of_carries found (.inl phase)] at vis
          cases vis
    · intro ctx vis inW caller
      exact (noCaller (.inl caller)).elim
    · intro ctx vis inW caller
      exact (noCaller (.inr caller)).elim
    · intro task entry found carries
      exact ⟨fun caller => (noCaller (.inl caller)).elim,
        fun caller => (noCaller (.inr caller)).elim⟩

end ProvableZdr.Gate.Proof.Pid1Entries

import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLength
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArm
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Agree
import ProvableZdr.Gate.Contracts.Reply.WriteDescriptorSite
import ProvableZdr.Gate.Contracts.Cleanup.PauseEdge

/-! # The descriptor class at the four alternative write CALLs

`GateContract.reachedDescriptorAt`, by site:

* child status `0x405dcd`: in the child arm, so PID 1 is never selected there
  (`Sub.Kept.childArm_off`);
* model weights `0x4031e9` and child stdin `0x403379`: two kept-since rows each. The first is
  anchored at the load of the descriptor word (`movsxd r12, model_fd` at `0x4031cb`,
  `movsxd rbp, pipes[1]` at `0x403360`) and is live over the write loop. The second is anchored at
  `mov rdi, r12` / `mov rdi, rbp` and is live up to the CALL. Along both rows PID 1's only call is
  the write, so its descriptor ledger does not move; the load step's ledger entry is the
  supplier fact (`WeightsModelLoad`, `StdinPipeLoad`);
* heartbeat `0x40057f`: pending the boot rows (`bootE4`).

PID 1's table agrees with its ledger by `Sub.Pid1FdSources.agreesAt`, which takes
`Pid1FdsFrame`. -/

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs CallSetup
open X86 X86Proofs X86.UserProcess X86Proofs.Lift
open Sub.Kept Sub.Pid1OpenSites

private theorem here_capture {s : KernelState} (sel : Control.selected s) :
    Here s (ThreadContext.capture s) :=
  .inl (Control.activeContext sel.1 sel.2)

private theorem capture_get (s : KernelState) (r : X86.Syntax.Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by cases r <;> rfl

/-! ## The ledger along a row -/

/-- No measured SYSCALL inside the spans issues one of the four ledger calls. -/
def noFdSyscall (spans : List Span) : Bool :=
  Coverage.syscallRows.all fun p =>
    !(spans.any fun q => decide (q.lo ≤ p.1) && decide (p.1 ≤ q.hi)) ||
      !([2, 3, 41, 293].contains p.2)

theorem syscall_reached : syscallPCs.all (fun p => ReleasePC.reached p.toNat) = true := by
  decide +kernel

/-- An edge on which every reached position of PID 1 lies in spans with no ledger call is not
a ledger edge. -/
theorem fdReply_none {x : Edge} {g : List Edge} {spans : List Span} (mi : MachineInv x.before)
    (stay : ∀ ctx', Here x.before ctx' → ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ spans, onSpan g ctx' p)
    (ok : noFdSyscall spans = true) : fdReply x = none := by
  unfold fdReply
  cases dec : x.decision with
  | reply answers =>
    simp only
    split
    · cases pending : x.before.external.pendingSyscall? pid1 with
      | none => rfl
      | some call =>
        simp only [Option.bind_some]
        split
        · rename_i listed
          exfalso
          have found : x.before.external.task? pid1 = some call.task := Option.get_mem call.present
          have phase := Cleanup.phase_of_pending call
          obtain ⟨pc, ret, regs, _⟩ := mi.pid1Ctx.pending found phase
          have here : Here x.before (Pid1Prov.savedIssueContext call.entry) :=
            .inr ⟨call.task, call.entry, found, .inl phase, rfl⟩
          have ip : (Pid1Prov.savedIssueContext call.entry).RIP = pc := by
            change call.entry.returnPoint.rip - 2 = pc
            rw [ret]
            change pc + 2 - 2 = pc
            exact BitVec.add_sub_cancel pc 2
          have reached : ReleasePC.reached pc.toNat = true :=
            List.all_eq_true.mp syscall_reached pc regs.site
          obtain ⟨q, qm, lo, hi, _⟩ := stay _ here (by rw [ip]; exact reached)
          rw [ip] at lo hi
          have row := List.all_eq_true.mp ok _ regs.row
          have inside : (spans.any fun q => decide (q.lo ≤ pc.toNat) && decide (pc.toNat ≤ q.hi)) = true :=
            List.any_eq_true.mpr ⟨q, qm, by simp [lo, hi]⟩
          simp only [inside, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at row
          simp only [List.contains_eq_mem, decide_eq_false_iff_not] at row
          exact row listed
        · rfl
    · rfl
  | _ => rfl

theorem ledger_const {g : List Edge} {rest : List Edge} (each : ∀ x ∈ rest, fdReply x = none) :
    pid1FdLedger (g ++ rest) = pid1FdLedger g := by
  induction rest generalizing g with
  | nil => simp
  | cons x rest ih =>
    rw [show g ++ x :: rest = (g ++ [x]) ++ rest by simp,
      ih (g := g ++ [x]) (fun y my => each y (List.mem_cons_of_mem _ my)),
      pid1FdLedger_snoc_other (each x List.mem_cons_self)]

/-- The ledger edges after an anchor edge of a row whose spans have no ledger call. -/
theorem rest_fdReply_none {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s : KernelState} {w}
    {spans : List Span} (inv : Invariant installed (h0 ++ e0 :: rest) s w)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true → ∃ p ∈ spans, onSpan (h0 ++ e0 :: pre) ctx' p)
    (ok : noFdSyscall spans = true) : ∀ x ∈ rest, fdReply x = none := by
  intro x mem
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  obtain ⟨_, invx⟩ := inv_split inv (show h0 ++ e0 :: rest = (h0 ++ e0 :: pre) ++ x :: post by
    simp [split])
  exact fdReply_none (reached_machineInv invx) (stay pre x post split) ok

theorem run_fdReply {e : Edge} {i} (dec : e.decision = .run i) : fdReply e = none := by
  unfold fdReply
  rw [dec]

/-! ## Reading a descriptor off the ledger -/

theorem descriptor_of_ledger {h s} (agrees : Agrees (pid1FdLedger h) s) {n : Nat} {g : OpenFile}
    (slot : pid1FdLedger h n = some g) :
    ∃ ofd file, descriptorId s pid1 n = some ofd ∧ s.external.openFiles.openFiles.get? ofd = some file ∧
      TargetKept g.target file.target := by
  obtain ⟨f, read, _, kept⟩ := agrees.held n g slot
  unfold descriptorFile? at read
  unfold descriptorId
  cases task : s.external.task? pid1 with
  | none => simp [task] at read
  | some t =>
    cases table : s.external.fileTable? t.fileTable with
    | none => simp [task, table] at read
    | some tab =>
      cases entry : tab.descriptors[n]? with
      | none => simp [task, table, entry] at read
      | some d =>
        simp [task, table, entry] at read
        exact ⟨d.openFileId, f, by simp [task, table, entry], read, kept⟩

theorem kept_file {t : OpenTarget} (kept : TargetKept (.file 7) t) : t = .file 7 := by
  rcases kept with same | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩
  · exact same
  all_goals cases bad

theorem kept_pipe {t : OpenTarget} {p} (kept : TargetKept (.pipe p) t) : t = .pipe p := by
  rcases kept with same | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩
  · exact same
  all_goals cases bad

/-! ## `mov rdi, r` -/

private theorem mov_rdi_r12 {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = 0x4031e0)
    (actual : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = s.regValue .r12 := by
  let bs : List UInt8 := [0x4c,0x89,0xe7]
  have fetched : CodeIn (codeRange 0x4031e0 bs) s := by
    apply m.fetch active
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x31e0 3 <;> decide +kernel
  have code : CodeIn (codeRange s.RIP bs) s := pc ▸ fetched
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have free := refusal_of_codeAt s bs (by decide) bytes low
  obtain ⟨ref,found,_⟩ := m.user active
  have ready := (m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide +kernel) i
  obtain ⟨v,run,_,effect,_⟩ := engineStep_of_stepExact s pid1 ref i found ready
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4031e0 0x4c 0xe7 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4031e0 0x4c 0xe7 (by decide) (by decide)) _ _)
    fetched pc free
  cases (Step.Result.next.inj (run.symm.trans actual)).1
  exact effect.writes

private theorem mov_rdi_rbp {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = 0x403370)
    (actual : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = s.regValue .rbp := by
  let bs : List UInt8 := [0x48,0x89,0xef]
  have fetched : CodeIn (codeRange 0x403370 bs) s := by
    apply m.fetch active
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x3370 3 <;> decide +kernel
  have code : CodeIn (codeRange s.RIP bs) s := pc ▸ fetched
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have free := refusal_of_codeAt s bs (by decide) bytes low
  obtain ⟨ref,found,_⟩ := m.user active
  have ready := (m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide +kernel) i
  obtain ⟨v,run,_,effect,_⟩ := engineStep_of_stepExact s pid1 ref i found ready
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x403370 0x48 0xef (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x403370 0x48 0xef (by decide) (by decide)) _ _)
    fetched pc free
  cases (Step.Result.next.inj (run.symm.trans actual)).1
  exact effect.writes

/-! ## The rows -/

/-- `r12` from the load of `SESSION.model_fd` at `0x4031cb` through the WEIGHTS write loop. -/
def weightsFdRow : Row where
  anchors := [Span.at 0x4031cb]
  live := [⟨0x4031d2, 0x40320c, []⟩, ⟨0x400160, 0x400170, [0x4031e9]⟩]
  regs := [.r12]

/-- `rdi` from `mov rdi, r12` at `0x4031e0` to the CALL. -/
def weightsArgRow : Row where
  anchors := [Span.at 0x4031e0]
  live := [⟨0x4031e3, 0x4031e9, []⟩]
  regs := [.rdi]

/-- `rbp` from the load of `SESSION.pipes[1]` at `0x403360` through the stdin write loop. -/
def stdinFdRow : Row where
  anchors := [Span.at 0x403360]
  live := [⟨0x403367, 0x40339a, []⟩, ⟨0x400160, 0x400170, [0x403379]⟩]
  regs := [.rbp]

/-- `rdi` from `mov rdi, rbp` at `0x403370` to the CALL. -/
def stdinArgRow : Row where
  anchors := [Span.at 0x403370]
  live := [⟨0x403373, 0x403379, []⟩]
  regs := [.rdi]

theorem weightsFdRow_closed : weightsFdRow.closed = true := by kept_closed weightsFdRow
theorem weightsArgRow_closed : weightsArgRow.closed = true := by kept_closed weightsArgRow
theorem stdinFdRow_closed : stdinFdRow.closed = true := by kept_closed stdinFdRow
theorem stdinArgRow_closed : stdinArgRow.closed = true := by kept_closed stdinArgRow

theorem weightsFd_noFd : noFdSyscall (weightsFdRow.live ++ weightsFdRow.anchors) = true := by
  decide +kernel
theorem weightsArg_noFd : noFdSyscall (weightsArgRow.live ++ weightsArgRow.anchors) = true := by
  decide +kernel
theorem stdinFd_noFd : noFdSyscall (stdinFdRow.live ++ stdinFdRow.anchors) = true := by
  decide +kernel
theorem stdinArg_noFd : noFdSyscall (stdinArgRow.live ++ stdinArgRow.anchors) = true := by
  decide +kernel

/-! ## Supplier facts -/

/-- At PID 1's load of `SESSION.model_fd` in the WEIGHTS loop, the loaded descriptor is the
model file in PID 1's ledger. -/
def WeightsModelLoad : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = 0x4031cb →
    Engine.step P s (.run i) = .next u es →
    ∃ g, pid1FdLedger h ((u.regValue .r12).setWidth 32).toNat = some g ∧ g.target = .file 7

/-- At PID 1's load of `SESSION.pipes[1]` before the stdin write, the loaded descriptor is a
pipe in PID 1's ledger. -/
def StdinPipeLoad : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = 0x403360 →
    Engine.step P s (.run i) = .next u es →
    ∃ g p, pid1FdLedger h ((u.regValue .rbp).setWidth 32).toNat = some g ∧ g.target = .pipe p

/-! ## The two loop sites -/

/-- Two chained register rows: at the CALL, `rdi` is the value the load step left in the
register `r`, and PID 1's ledger is the one at that load. -/
private theorem chain_rows {A B : Row} {r : X86.Syntax.Reg} {ld mv cl : Nat}
    (closedA : A.closed = true) (closedB : B.closed = true)
    (regsA : A.regs = [r]) (regsB : B.regs = [.rdi]) (bytesA : A.bytes = []) (bytesB : B.bytes = [])
    (handA : A.byHand = []) (handB : B.byHand = []) (deadA : A.dead = []) (deadB : B.dead = [])
    (returnsA : A.returns = []) (returnsB : B.returns = [])
    (anchorsA : A.anchors = [Span.at ld]) (anchorsB : B.anchors = [Span.at mv])
    (liveB : ∃ p ∈ B.live, p.lo ≤ cl ∧ cl ≤ p.hi ∧ p.chain = [])
    (liveA : ∃ p ∈ A.live, p.lo ≤ mv ∧ mv ≤ p.hi ∧ p.chain = [])
    (noA : noFdSyscall (A.live ++ A.anchors) = true) (noB : noFdSyscall (B.live ++ B.anchors) = true)
    (mov : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP.toNat = mv →
      Engine.step P s (.run i) = .next u es → u.regValue .rdi = s.regValue r)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP.toNat = cl) :
    ∃ (h0 : List Edge) (e0 : Edge) (w0 : Cursor) (i0 : StepInputs), Invariant installed h0 e0.before w0 ∧ Control.selected e0.before ∧
      e0.before.RIP.toNat = ld ∧ Engine.step P e0.before (.run i0) = .next e0.after e0.events ∧
      s.regValue .rdi = e0.after.regValue r ∧ pid1FdLedger h = pid1FdLedger h0 := by
  have holdsB := Row.holds_regs B closedB (by simp [handB]) bytesB (by simp [deadB]) inv
  obtain ⟨pB, pBm, loB, hiB, chB⟩ := liveB
  obtain ⟨h1, e1, w1, rest1, i1, hEq1, inv1, dec1, sel1, anch1, regs1, _, stay1, _⟩ :=
    holdsB _ (here_capture sel) ⟨pB, pBm, by show pB.lo ≤ s.RIP.toNat; rw [pc]; exact loB,
      by show s.RIP.toNat ≤ pB.hi; rw [pc]; exact hiB, by rw [chB]; exact List.nil_prefix⟩
  rcases anch1 with ⟨_, p1, p1m, p1on⟩ | ⟨p1, p1m, _⟩
  case inr => simp [returnsB] at p1m
  rw [anchorsB, List.mem_singleton] at p1m
  subst p1m
  have ip1 : e1.before.RIP.toNat = mv := (rip_of_on p1on).1
  have step1 := (after_edge (hEq1 ▸ inv.reached)).1
  rw [dec1] at step1
  have rdi1 : s.regValue .rdi = e1.after.regValue .rdi := by
    rw [← capture_get s .rdi]
    exact regs1 .rdi (by simp [regsB])
  have mv1 := mov inv1.endpoint.refined.machine sel1 ip1 step1
  have holdsA := Row.holds_regs A closedA (by simp [handA]) bytesA (by simp [deadA]) inv1
  obtain ⟨pA, pAm, loA, hiA, chA⟩ := liveA
  obtain ⟨h0, e0, w0, rest0, i0, hEq0, inv0, dec0, sel0, anch0, regs0, _, stay0, _⟩ :=
    holdsA _ (here_capture sel1) ⟨pA, pAm,
      by show pA.lo ≤ e1.before.RIP.toNat; rw [ip1]; exact loA,
      by show e1.before.RIP.toNat ≤ pA.hi; rw [ip1]; exact hiA,
      by rw [chA]; exact List.nil_prefix⟩
  rcases anch0 with ⟨_, p0, p0m, p0on⟩ | ⟨p0, p0m, _⟩
  case inr => simp [returnsA] at p0m
  rw [anchorsA, List.mem_singleton] at p0m
  subst p0m
  have ip0 : e0.before.RIP.toNat = ld := (rip_of_on p0on).1
  have step0 := (after_edge (hEq0 ▸ inv1.reached)).1
  rw [dec0] at step0
  have r0 : e1.before.regValue r = e0.after.regValue r := by
    rw [← capture_get e1.before r]
    exact regs0 r (by simp [regsA])
  refine ⟨h0, e0, w0, i0, inv0, sel0, ip0, step0, by rw [rdi1, mv1, r0], ?_⟩
  have noneA := rest_fdReply_none (hEq0 ▸ inv1) stay0 noA
  have noneB := rest_fdReply_none (hEq1 ▸ inv) stay1 noB
  rw [hEq1, hEq0]
  rw [show (h0 ++ e0 :: rest0) ++ e1 :: rest1 = h0 ++ (e0 :: rest0 ++ e1 :: rest1) by simp]
  apply ledger_const
  intro x mem
  simp only [List.mem_cons, List.mem_append] at mem
  rcases mem with (rfl | inA) | (rfl | inB)
  · exact run_fdReply dec0
  · exact noneA x inA
  · exact run_fdReply dec1
  · exact noneB x inB

theorem weights_descriptor (frame : Pid1FdsFrame) (load : WeightsModelLoad)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP.toNat = 0x4031e9) :
    ∃ ofd file, descriptorId s pid1 (s.regValue .rdi |>.setWidth 32).toNat = some ofd ∧
      s.external.openFiles.openFiles.get? ofd = some file ∧ file.target = .file 7 := by
  obtain ⟨h0, e0, w0, i0, inv0, sel0, ip0, step0, rdi, ledger⟩ :=
    chain_rows (A := weightsFdRow) (B := weightsArgRow) (ld := 0x4031cb) (mv := 0x4031e0)
      weightsFdRow_closed weightsArgRow_closed rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨_, List.mem_singleton_self _, by decide, by decide, rfl⟩
      ⟨_, List.mem_cons_self .., by decide, by decide, rfl⟩
      weightsFd_noFd weightsArg_noFd
      (fun m sel ip st => mov_rdi_r12 m sel (BitVec.eq_of_toNat_eq ip) st) inv sel pc
  obtain ⟨g, slot, target⟩ := load inv0 sel0 (BitVec.eq_of_toNat_eq ip0) step0
  rw [← rdi, ← ledger] at slot
  obtain ⟨ofd, file, lookup, opened, kept⟩ :=
    descriptor_of_ledger (Pid1FdSources.agreesAt frame inv inv.sourceFacts) slot
  rw [target] at kept
  exact ⟨ofd, file, lookup, opened, kept_file kept⟩

theorem stdin_descriptor (frame : Pid1FdsFrame) (load : StdinPipeLoad)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP.toNat = 0x403379) :
    ∃ ofd file, descriptorId s pid1 (s.regValue .rdi |>.setWidth 32).toNat = some ofd ∧
      s.external.openFiles.openFiles.get? ofd = some file ∧ ∃ pipe, file.target = .pipe pipe := by
  obtain ⟨h0, e0, w0, i0, inv0, sel0, ip0, step0, rdi, ledger⟩ :=
    chain_rows (A := stdinFdRow) (B := stdinArgRow) (ld := 0x403360) (mv := 0x403370)
      stdinFdRow_closed stdinArgRow_closed rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      ⟨_, List.mem_singleton_self _, by decide, by decide, rfl⟩
      ⟨_, List.mem_cons_self .., by decide, by decide, rfl⟩
      stdinFd_noFd stdinArg_noFd
      (fun m sel ip st => mov_rdi_rbp m sel (BitVec.eq_of_toNat_eq ip) st) inv sel pc
  obtain ⟨g, p, slot, target⟩ := load inv0 sel0 (BitVec.eq_of_toNat_eq ip0) step0
  rw [← rdi, ← ledger] at slot
  obtain ⟨ofd, file, lookup, opened, kept⟩ :=
    descriptor_of_ledger (Pid1FdSources.agreesAt frame inv inv.sourceFacts) slot
  rw [target] at kept
  exact ⟨ofd, file, lookup, opened, p, kept_pipe kept⟩

/-! ## Heartbeat -/

private theorem mov_rdi_rbx {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = 0x400575)
    (actual : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = s.regValue .rbx ∧ u.regValue .rbx = s.regValue .rbx := by
  let bs : List UInt8 := [0x48,0x89,0xdf]
  have fetched : CodeIn (codeRange 0x400575 bs) s := by
    apply m.fetch active
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x575 3 <;> decide +kernel
  have code : CodeIn (codeRange s.RIP bs) s := pc ▸ fetched
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have free := refusal_of_codeAt s bs (by decide) bytes low
  obtain ⟨ref,found,_⟩ := m.user active
  have ready := (m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide +kernel) i
  obtain ⟨v,run,_,effect,_⟩ := engineStep_of_stepExact s pid1 ref i found ready
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400575 0x48 0xdf (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400575 0x48 0xdf (by decide) (by decide)) _ _)
    fetched pc free
  cases (Step.Result.next.inj (run.symm.trans actual)).1
  have other := effect.agrees.agree (.reg (BitVec.ofNat 5 (X86.Syntax.Reg.rbx).fin.val))
  exact ⟨effect.writes, other (by change ¬ _ ∈ [Component.reg _,Component.rip]; decide) rfl⟩

/-- `rdi` from `mov rdi, rbx` at `0x400575` to the heartbeat's CALL. -/
def heartbeatArgRow : Row where
  anchors := [Span.at 0x400575]
  live := [⟨0x400578, 0x40057f, []⟩]
  regs := [.rdi, .rbx]

theorem heartbeatArgRow_closed : heartbeatArgRow.closed = true := by kept_closed heartbeatArgRow

/-- Supplier fact at the heartbeat's write CALL, on `rbx`: the projection of
the `BootLedger` row `heartbeatRow` at `pc ≤ 0x40057f`, `HeartbeatAt .connected h s (reg32 rbx)`
(`Stage.Holds (.connected id)` gives `creations = 1`, `SockFd`, and `PeerFd`'s first half). -/
def HeartbeatSocket : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x40057f →
    (socketHistory installed (history h)).creations = 1 ∧
      ∃ id f, descriptorFile? s pid1 ((s.regValue .rbx).toNat % 2^32) = some f ∧
        installed.vsock.socketId f = some id ∧
        ∀ p, installed.vsock.peer s f = some p → p = (3,9000)

theorem lookup_of_descriptorFile {s : KernelState} {n : Nat} {f : OpenFile}
    (read : descriptorFile? s pid1 n = some f) :
    ∃ ofd, descriptorId s pid1 n = some ofd ∧ s.external.openFiles.openFiles.get? ofd = some f := by
  unfold descriptorFile? at read
  unfold descriptorId
  cases task : s.external.task? pid1 with
  | none => simp [task] at read
  | some t =>
    cases table : s.external.fileTable? t.fileTable with
    | none => simp [task, table] at read
    | some tab =>
      cases entry : tab.descriptors[n]? with
      | none => simp [task, table, entry] at read
      | some d =>
        simp [task, table, entry] at read
        exact ⟨d.openFileId, by simp [task, table, entry], read⟩

theorem heartbeat_rdi {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x40057f) : s.regValue .rdi = s.regValue .rbx := by
  have holds := Row.holds_regs heartbeatArgRow heartbeatArgRow_closed (by simp [heartbeatArgRow]) rfl
    (by simp [heartbeatArgRow]) inv
  obtain ⟨h1, e1, w1, rest1, i1, hEq1, inv1, dec1, sel1, anch1, regs1, _, stay1, _⟩ :=
    holds _ (here_capture sel) ⟨_, List.mem_singleton_self _,
      by show 0x400578 ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x40057f; rw [pc]; decide, List.nil_prefix⟩
  rcases anch1 with ⟨_, p1, p1m, p1on⟩ | ⟨p1, p1m, _⟩
  case inr => simp [heartbeatArgRow] at p1m
  simp only [heartbeatArgRow, List.mem_singleton] at p1m
  subst p1m
  have ip1 : e1.before.RIP.toNat = 0x400575 := (rip_of_on p1on).1
  have step1 := (after_edge (hEq1 ▸ inv.reached)).1
  rw [dec1] at step1
  have rdi1 : s.regValue .rdi = e1.after.regValue .rdi := by
    rw [← capture_get s .rdi]
    exact regs1 .rdi (by simp [heartbeatArgRow])
  have rbx1 : s.regValue .rbx = e1.after.regValue .rbx := by
    rw [← capture_get s .rbx]
    exact regs1 .rbx (by simp [heartbeatArgRow])
  have mv := mov_rdi_rbx inv1.endpoint.refined.machine sel1 (BitVec.eq_of_toNat_eq ip1) step1
  rw [rdi1, rbx1, mv.1, mv.2]

theorem heartbeat_descriptor (hb : HeartbeatSocket) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40057f) :
    ∃ ofd file, descriptorId s pid1 (s.regValue .rdi |>.setWidth 32).toNat = some ofd ∧
      s.external.openFiles.openFiles.get? ofd = some file ∧
      (socketHistory installed (history h)).creations = 1 ∧
      ∃ id, file.target = .socket id ∧ ∀ p, installed.vsock.peer s file = some p → p = (3,9000) := by
  obtain ⟨first, id, f, read, sock, peer⟩ := hb inv sel pc
  rw [heartbeat_rdi inv sel pc, BitVec.toNat_setWidth]
  obtain ⟨ofd, lookup, opened⟩ := lookup_of_descriptorFile read
  refine ⟨ofd, f, lookup, opened, first, id, ?_, peer⟩
  change (match f.target with | .socket n => some n | _ => none) = some id at sock
  cases which : f.target <;> simp_all

/-! ## Assembly -/

/-- `GateContract.reachedDescriptorAt` from the supplier facts. -/
theorem reachedDescriptorAt_of (frame : Pid1FdsFrame) (weights : WeightsModelLoad)
    (stdin : StdinPipeLoad) (hb : HeartbeatSocket) (site : Contracts.Reply.OtherWriteSite) :
    Contracts.Reply.ReachedDescriptorAt site := by
  intro h s w inv sel pc
  cases site with
  | heartbeat => exact heartbeat_descriptor hb inv sel pc
  | weights => exact weights_descriptor frame weights inv sel pc
  | childStdin => exact stdin_descriptor frame stdin inv sel pc
  | childStatus =>
    exact (childArm_off inv sel (by
      change childArmPC s.RIP.toNat = true
      rw [pc]
      decide)).elim

end ProvableZdr.Gate.Proof.Sub.ParkedPid1

import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.FreshPipe
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PathB
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailWalk
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalk
import ProvableZdr.Gate.Proof.Pid1Prov.PrepCloseReturn
import ProvableZdr.Gate.Proof.ReceiveRunSilent
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRet

/-! # `StatusEmptyAtClose`: the walk from the input close back to the third `pipe2`

`statusEmptyAtClose_of`: at the pending input close (top frame continuation `0x40340e`) the
status pipe is empty. It follows from `Fresh` (`Marker/Fresh.lean`), carried by strong induction
on the history over five kinds of state (`WinState`):

* `body`: PID 1 selected at one of the 123 instructions from the third `pipe2` continuation
  `0x402c44` to the close CALL `0x403409` (`closeRegionPCs`). The last PID-1 instruction before
  it is the RET of the third `pipe2` (`0x402c44`, `NoChild.lastWrapperReturn`), the RET of the
  input write (`0x40337e`), the RET of `memset` #2 (`0x402c68`, `lastCallReturn`: its CALL goes
  through the GOT), or an instruction of the region itself (`lastBranch`; `plain_ok` checks the
  predecessors). PID 1 runs alone at the arrival (`solo_of_prepInv`, from the preparation
  invariant there), so `Fresh.after_jump` applies.
* `pipeRet`: PID 1 selected at the `pipe2` wrapper RET `0x400117` under the third `pipe2` frame.
  The edge before it is the reply of that call (`Fresh.pipe2_third`, the base) or a passive edge.
* `memset`, `write`, `close`: the top frame is the `memset` #2, input write or input close frame
  (for the close: not yet returned). The edge before it pushed that frame (the CALL in the body)
  or kept it; every kept edge is call-free and keeps the NSM log (PID 1 runs alone, or waits in
  its call), except the input write's reply (`Fresh.write_reply`). A popped edge would leave two
  preparation frames, which the preparation invariant excludes (`no_second_prep_frame`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CryptoBridge CallSetup Census Census.Prov
open ProvableZdr.Gate.Proof.Launch (PrepInv PrepStage NoPrepFrames HasPrepFrame prepPCs
  bodyTrackedPCs allTrackedPCs rbxPrePCs rbxBodyPCs PendingPipe2 PendingPipeWrite PendingPipeClose
  Pipe2Which Pipe2PreState SlotWord MemsetStage nonrun_solo_silent_prep pending_nonreply_silent_prep
  wrapper_ret_step pipe_close_reply_step selected_of_solo_prep prep_memset2_call)

/-! ## The region -/

/-- The instructions from the third `pipe2` continuation to the close CALL. -/
def closeRegionPCs : List Nat := [
  0x402c44, 0x402c47, 0x402c4d, 0x402c55, 0x402c58, 0x402c5d, 0x402c60, 0x402c62, 0x402c68, 0x402c6f,
  0x402c71, 0x402c75, 0x402c78, 0x402c7d, 0x402c82, 0x402c87, 0x402c8a, 0x402c8d, 0x402c93, 0x402c96,
  0x402c9d, 0x402ca1, 0x402ca8, 0x402caa, 0x402caf, 0x402cb0, 0x402cb7, 0x402cbd, 0x402cc1, 0x402cc5,
  0x402cc8, 0x402ccc, 0x402cd0, 0x402cd3, 0x402cd7, 0x402cdf, 0x402ce2, 0x402ce5, 0x402ceb, 0x402cef,
  0x402cf2, 0x402cf6, 0x402cfa, 0x402cfd, 0x402d01, 0x402d09, 0x402d0d, 0x402d10, 0x402d13, 0x402d15,
  0x402d18, 0x402d1b, 0x4032c7, 0x4032cb, 0x4032d2, 0x4032d8, 0x4032e1, 0x4032e4, 0x4032eb, 0x4032ed,
  0x4032f1, 0x4032f4, 0x4032fa, 0x4032fd, 0x403300, 0x403302, 0x403305, 0x403307, 0x40330c, 0x403310,
  0x403317, 0x40331d, 0x403325, 0x403327, 0x40332b, 0x40332e, 0x403331, 0x403334, 0x40333c, 0x40333f,
  0x403342, 0x403345, 0x403347, 0x40334e, 0x403354, 0x40335d, 0x403360, 0x403367, 0x403370, 0x403373,
  0x403376, 0x403379, 0x40337e, 0x403382, 0x403384, 0x403387, 0x40338a, 0x40338d, 0x403390, 0x403392,
  0x403394, 0x403397, 0x40339a, 0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0,
  0x4033c8, 0x4033d0, 0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7, 0x4033e9, 0x4033ef, 0x4033f6,
  0x403400, 0x403403, 0x403409]

/-- The three CALL continuations of the region. -/
def closeRegionConts : List Nat := [0x402c44, 0x402c68, 0x40337e]

/-- `lastBranch` applies at `t`, and every possible last PID-1 instruction before `t` is in the
region or is the `jmp 0x402bd8` at `0x4032c2` (listed as the address predecessor of `0x4032c7`). -/
def PlainOK (t : Nat) : Prop := 0x400000 < t ∧ t < 0x407000 ∧ savedContinuation t = false ∧
  t ∉ ReleasePC.repeatString ∧ t ∉ indirectTargets ∧ (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ t) ∧
  ∀ p ∈ (previousStart t).toList ++ gateDirectSources t, p ∈ closeRegionPCs ∨ p = 0x4032c2

instance (t : Nat) : Decidable (PlainOK t) := by unfold PlainOK; infer_instance

set_option maxRecDepth 16384 in
theorem plain_ok : ∀ t ∈ closeRegionPCs, t ∉ closeRegionConts → PlainOK t := by decide +kernel

set_option maxRecDepth 16384 in
theorem region_tracked : ∀ n ∈ closeRegionPCs, n ∈ prepPCs := by decide +kernel

/-! ## Small facts -/

/-- The `jmp` at `0x4032c2` goes to `0x402bd8`. -/
theorem jmp_4032c2 {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (ip : s.RIP.toNat = 0x4032c2) (ran : Engine.step P s (.run i) = .next u es) : u.RIP = 0x402bd8 := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [ip]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [ip]; decide
  have known : (jumpAt 0x4032c2).map (fun f => (f.conditional, f.target 0x4032c2)) =
      some (false, 0x402bd8) := by decide +kernel
  cases found : jumpAt 0x4032c2 with
  | none => rw [found] at known; cases known
  | some f =>
    rw [found] at known
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at known
    obtain ⟨cond, tgt⟩ := known
    have ip' : s.RIP = 0x4032c2 := BitVec.eq_of_toNat_eq (by rw [ip]; rfl)
    obtain ⟨_, _, dst⟩ := JumpForm.step f inv.endpoint.refined.machine on lo hi
      (jump_checked lo hi (by rw [ip]; exact found)) ran
    rw [ip'] at dst
    rcases dst with d | ⟨c, _⟩
    · exact d.trans tgt
    · rw [cond] at c; cases c

theorem view_rip {s u : KernelState} (view : SameProcessView s u) : u.RIP = s.RIP :=
  congrArg (·.RIP) view.cpu

theorem pending_not_selected {s : KernelState} (c : KernelData.PendingSyscall s.external pid1)
    (on : Control.selected s) : False := by
  have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have user := on.2
  rw [task] at user
  simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at user

theorem pending_not_solo {s : KernelState} (c : KernelData.PendingSyscall s.external pid1)
    (solo : Solo pid1 s) : False :=
  pending_not_selected c (selected_of_solo_prep solo)

/-- A pending PID-1 call hides PID 1's context. -/
theorem noScrub_of_pending {s : KernelState} (c : KernelData.PendingSyscall s.external pid1) :
    Control.scrubContext s = none := by
  have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
  simp [Control.scrubContext, task, Cleanup.phase_of_pending c, bind, Option.bind]

/-- A RET source is not one of the listed non-RET instructions. -/
theorem not_ret_of_mem {s : KernelState} {pcs : List (BitVec 64)} (op : Pid1Phase.RetSuccessor s)
    (mem : s.RIP ∈ pcs)
    (checked : pcs.all (fun p => Qemu.image.byte (0x23000 + (p.toNat - 0x400000)) != 0xc3) = true) :
    False :=
  (bne_iff_ne.mp (List.all_eq_true.mp checked _ mem)) op.2.2

/-- An edge from a state where PID 1 runs alone records no call and keeps the NSM log. -/
theorem solo_edge_quiet {t d u es} (mi : MachineInv t) (solo : Solo pid1 t)
    (step : Engine.step P t d = .next u es) :
    (Edge.mk t d u es).call = none ∧ u.external.drivers.nsmRequests = t.external.drivers.nsmRequests := by
  by_cases run : ∃ i, d = .run i
  · obtain ⟨i, rfl⟩ := run
    exact ⟨rfl, (Receive.pid1_run_silent mi solo.current step).2⟩
  · obtain ⟨qv, nc, _⟩ := nonrun_solo_silent_prep mi solo (fun i eq => run ⟨i, eq⟩) step
    exact ⟨nc, qv.nsm⟩

theorem no_run_of_idle {t d u es} (idle : parentInstruction (Edge.mk t d u es) = none)
    (solo : Solo pid1 t) : ∀ i, d ≠ .run i := by
  intro i eq
  have selected := selected_of_solo_prep solo
  simp [parentInstruction, eq, selected.1, selected.2] at idle

/-- `Fresh` across one quiet edge. -/
theorem Fresh.step1 {h0 : List Edge} {t u : KernelState} {d es w}
    (inv : Invariant installed (h0 ++ [⟨t, d, u, es⟩]) u w) (src : SourceFacts (h0 ++ [⟨t, d, u, es⟩]) u)
    (quiet : (Edge.mk t d u es).call = none ∧ u.external.drivers.nsmRequests = t.external.drivers.nsmRequests)
    (old : Fresh h0 t) : Fresh (h0 ++ [⟨t, d, u, es⟩]) u :=
  Fresh.along inv src (path_from inv.reached) (fun x mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact quiet) old

/-! ## The preparation invariant at the target of an edge -/

theorem prep_at_after {h s w pre e idle} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (split : h = pre ++ e :: idle) : PrepInv (pre ++ [e]) e.after := by
  subst split
  have path := (last_segment inv.reached).2
  cases idle with
  | nil =>
    cases path
    exact Pid1Prov.prepInv_of_source inv src
  | cons x rest =>
    cases path with
    | @cons _ d' u' es' _ _ _ _ _ =>
      exact Pid1Prov.preparationHistory_of_source inv src (pre := pre ++ [e]) (e := ⟨e.after, d', u', es'⟩)
        (tail := rest) (by simp)

/-- Where PID 1's context shows at a preparation PC, PID 1 runs alone. -/
theorem solo_of_prepInv {h s} {t : BitVec 64} (prep : PrepInv h s) (here : parentAt s t)
    (tracked : t.toNat ∈ prepPCs) : Solo pid1 s := by
  obtain ⟨ctx, found, pc⟩ := here
  cases prep with
  | withChild _ _ _ none =>
    exact (none ctx found (by rw [pc]; simp [bodyTrackedPCs, tracked])).elim
  | outside _ _ none =>
    exact (none ctx found (by rw [pc]; simp [allTrackedPCs, tracked])).elim
  | inRbxPre _ solo _ _ => exact solo
  | inRbxBody _ body => exact body.solo
  | atClockEntry solo _ _ _ => exact solo
  | inPrep st =>
    rcases ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepStage.solo_or_pending st with
      solo | ⟨_, pend⟩ | ⟨_, _, _, _, pend⟩ | ⟨_, _, _, pend⟩
    · exact solo
    all_goals
      obtain ⟨c, _⟩ := pend.call
      rw [noScrub_of_pending c] at found
      cases found

/-! ## Preparation frames -/

theorem prep_frames_shape {h s} (prep : PrepInv h s) : NoPrepFrames h ∨ ∃ ret, HasPrepFrame h ret := by
  cases prep with
  | withChild _ _ nf _ | outside _ nf _ | inRbxPre _ _ nf _ | inRbxBody nf _ | atClockEntry _ nf _ _ =>
    exact .inl nf
  | inPrep stage =>
    cases stage with
    | pipes p =>
      cases p with
      | prePipe1 _ nf _ _ _ _ _ _ _ _ | postPipe _ _ nf _ _ _ _ => exact .inl nf
      | inMemset1 _ fr _ _ _ _ _ _ | inMemset2 _ fr _ _ _ _ _ _ => exact .inr ⟨_, fr⟩
      | inPipe2Pre _ _ fr _ _ _ | inPipe2Ret _ _ fr _ _ _ _ _ _ | inPipe2Pending _ fr _ _ =>
        exact .inr ⟨_, fr⟩
    | format st => cases st with | f1 st | f2 st => exact .inl st.nf
    | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact .inl st.nf
    | inWritePre _ fr _ | inWritePending fr _ | inWriteRet _ _ fr _ _ _ _ _ _ _ => exact .inr ⟨_, fr⟩
    | inClosePre _ fr _ | inClosePending fr _ | inCloseRet _ fr _ _ _ _ => exact .inr ⟨_, fr⟩

theorem no_second_prep_frame {h s g f rest} (prep : PrepInv h s) (stack : callStack h = g :: f :: rest)
    (cont : f.continuation.toNat ∈ ProvableZdr.Gate.Proof.Launch.prepContPCs) : False := by
  rcases prep_frames_shape prep with nf | ⟨_, g', tail, stack', _, clean⟩
  · exact nf f (by rw [stack]; simp) cont
  · rw [stack] at stack'
    obtain ⟨_, rfl⟩ := List.cons.inj stack'
    exact clean f (by simp) cont

theorem popped_into_prep {h s f} (prep : PrepInv h s)
    (head : (adjustStack (callStack h) .pop).head? = some f)
    (cont : f.continuation.toNat ∈ ProvableZdr.Gate.Proof.Launch.prepContPCs) : False := by
  simp only [adjustStack] at head
  cases stack : callStack h with
  | nil => rw [stack] at head; simp at head
  | cons g rest =>
    rw [stack] at head
    cases rest with
    | nil => simp at head
    | cons f' rest' =>
      simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at head
      subst head
      exact no_second_prep_frame prep stack cont

/-- The third `pipe2` frame: before the call, while the kernel holds it (with the monitor's two
earlier pipes), or after its reply at the wrapper RET. -/
inductive Pipe3Stage (h : List Edge) (s : KernelState) : Prop where
  | before (solo : Solo pid1 s) (state : Pipe2PreState Pipe2Which.third.fildes s)
  | pending (call : PendingPipe2 Pipe2Which.third.fildes Pipe2Which.third.retPC s)
      (prior : Pipe2Which.third.priorMon h s)
  | returned (solo : Solo pid1 s) (ret : s.RIP = 0x400117) (sp : s.regValue .rsp = 0x4479c8)
      (slot : SlotWord s 0x402c44)

theorem pipe3Stage_of_table {h s f} (prep : PrepInv h s) (head : (callStack h).head? = some f)
    (cont : f.continuation = 0x402c44) : Pipe3Stage h s := by
  have live : ¬ NoPrepFrames h := fun nf => nf f (List.mem_of_head? head) (cont ▸ (by decide))
  have same {ret} (fr : HasPrepFrame h ret) : ret = 0x402c44 := by
    obtain ⟨g, _, stack, ip, _⟩ := fr
    rw [stack, List.head?_cons, Option.some.injEq] at head
    exact ip.symm.trans (head ▸ cont)
  cases prep with
  | withChild _ _ nf _ | outside _ nf _ | inRbxPre _ _ nf _ | inRbxBody nf _ | atClockEntry _ nf _ _ =>
    exact (live nf).elim
  | inPrep stage =>
    cases stage with
    | pipes p =>
      cases p with
      | prePipe1 _ nf _ _ _ _ _ _ _ _ | postPipe _ _ nf _ _ _ _ => exact (live nf).elim
      | inMemset1 _ fr _ _ _ _ _ _ | inMemset2 _ fr _ _ _ _ _ _ =>
        have eq := same fr; contradiction
      | inPipe2Pre w solo fr st _ _ =>
        have eq := same fr
        cases w with
        | first | second => contradiction
        | third => exact .before solo st
      | inPipe2Pending w fr pend pm =>
        have eq := same fr
        cases w with
        | first | second => contradiction
        | third => exact .pending pend pm
      | inPipe2Ret w solo fr rip _ _ rsp sw _ =>
        have eq := same fr
        cases w with
        | first | second => contradiction
        | third => exact .returned solo rip rsp sw
    | format st => cases st with | f1 st | f2 st => exact (live st.nf).elim
    | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact (live st.nf).elim
    | inWritePre _ fr _ | inWritePending fr _ | inWriteRet _ _ fr _ _ _ _ _ _ _ =>
      have eq := same fr; contradiction
    | inClosePre _ fr _ | inClosePending fr _ | inCloseRet _ fr _ _ _ _ => have eq := same fr; contradiction

/-- Under the `memset` #2 frame PID 1 runs alone. -/
theorem memset2Solo_of_table {h s f} (prep : PrepInv h s) (head : (callStack h).head? = some f)
    (cont : f.continuation = 0x402c68) : Solo pid1 s := by
  have live : ¬ NoPrepFrames h := fun nf => nf f (List.mem_of_head? head) (cont ▸ (by decide))
  have same {ret} (fr : HasPrepFrame h ret) : ret = 0x402c68 := by
    obtain ⟨g, _, stack, ip, _⟩ := fr
    rw [stack, List.head?_cons, Option.some.injEq] at head
    exact ip.symm.trans (head ▸ cont)
  cases prep with
  | withChild _ _ nf _ | outside _ nf _ | inRbxPre _ _ nf _ | inRbxBody nf _ | atClockEntry _ nf _ _ =>
    exact (live nf).elim
  | inPrep stage =>
    cases stage with
    | pipes p =>
      cases p with
      | prePipe1 _ nf _ _ _ _ _ _ _ _ | postPipe _ _ nf _ _ _ _ => exact (live nf).elim
      | inMemset1 _ fr _ _ _ _ _ _ => have eq := same fr; contradiction
      | inMemset2 solo _ _ _ _ _ _ _ => exact solo
      | inPipe2Pre w _ fr _ _ _ | inPipe2Ret w _ fr _ _ _ _ _ _ | inPipe2Pending w fr _ _ =>
        have eq := same fr; cases w <;> contradiction
    | format st => cases st with | f1 st | f2 st => exact (live st.nf).elim
    | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact (live st.nf).elim
    | inWritePre _ fr _ | inWritePending fr _ | inWriteRet _ _ fr _ _ _ _ _ _ _ =>
      have eq := same fr; contradiction
    | inClosePre _ fr _ | inClosePending fr _ | inCloseRet _ fr _ _ _ _ => have eq := same fr; contradiction

/-! ## The CALL that pushed a frame -/

theorem call_site_alts {e g} {c : BitVec 64} (pushed : stackChange e = .push g)
    (cont : g.continuation = c) :
    (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧
      ((e.before.RIP.toNat + 5 = c.toNat ∧ gateCallLength e.before.RIP.toNat = some 5) ∨
       (e.before.RIP.toNat + 6 = c.toNat ∧ gateCallLength e.before.RIP.toNat = some 6) ∨
       (e.before.RIP.toNat + 3 = c.toNat ∧ gateCallLength e.before.RIP.toNat = some 3)) := by
  obtain ⟨edge, i, run, sel, _, len⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.CallSetup.CallStack ProvableZdr.Gate.Proof.CallSetup.pushed_edge) pushed
  have len' : gateCallLength g.edge.before.RIP.toNat = some g.length := by rw [edge]; exact len
  have sum := MTruncate.cont_toNat len'
  rw [edge, cont] at sum
  obtain ⟨row, _, _, l⟩ := gateCallSite_of_length len
  have opts : g.length = 5 ∨ g.length = 6 ∨ g.length = 3 := by
    rw [← l]; cases row.form <;> simp [CallForm.length]
  refine ⟨⟨i, run⟩, sel, ?_⟩
  rcases opts with o | o | o <;> rw [o] at sum len
  · exact .inl ⟨sum.symm, len⟩
  · exact .inr (.inl ⟨sum.symm, len⟩)
  · exact .inr (.inr ⟨sum.symm, len⟩)

theorem site_of_alts {q : Nat} {c : BitVec 64} {p : Nat}
    (alts : (q + 5 = c.toNat ∧ gateCallLength q = some 5) ∨ (q + 6 = c.toNat ∧ gateCallLength q = some 6) ∨
      (q + 3 = c.toNat ∧ gateCallLength q = some 3))
    (check : ∀ n ∈ [5, 6, 3], n ≤ c.toNat → gateCallLength (c.toNat - n) = some n → c.toNat - n = p) :
    q = p := by
  rcases alts with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have := check 5 (by simp) (by omega) (by rw [show c.toNat - 5 = q by omega]; exact b); omega
  · have := check 6 (by simp) (by omega) (by rw [show c.toNat - 6 = q by omega]; exact b); omega
  · have := check 3 (by simp) (by omega) (by rw [show c.toNat - 3 = q by omega]; exact b); omega

/-! ## The RET into `0x402c68` (the `memset` #2 CALL goes through the GOT) -/

theorem memset_high {dst count} {s : KernelState} (m : MemsetStage dst count s) : 0x4066d0 ≤ s.RIP.toNat := by
  cases m <;> first | (rename_i ip; rw [ip]; decide) | (first | assumption | simp_all)

theorem off_pcs {s : KernelState} {p : BitVec 64} {pcs : List (BitVec 64)} (ip : s.RIP = p)
    (mem : s.RIP ∈ pcs) (out : p ∉ pcs) : False := out (ip ▸ mem)

set_option maxRecDepth 8192 in
/-- At the `memset` #2 CALL the stack pointer is the preparation frame's. -/
theorem rsp_at_memsetCall {h s} (prep : PrepInv h s) (on : Control.selected s) (ip : s.RIP = 0x402c62) :
    s.regValue .rsp = 0x4479d0 := by
  have ctx := Control.activeContext on.1 on.2
  cases prep with
  | withChild _ _ _ none =>
    exact (none _ ctx (by change s.RIP.toNat ∈ bodyTrackedPCs; rw [ip]; decide +kernel)).elim
  | outside _ _ none =>
    exact (none _ ctx (by change s.RIP.toNat ∈ allTrackedPCs; rw [ip]; decide +kernel)).elim
  | inRbxPre _ _ _ st =>
    have m : s.RIP.toNat ∈ rbxPrePCs := st.1
    rw [ip] at m; exact absurd m (by decide +kernel)
  | inRbxBody _ st =>
    have m := st.inPCs
    rw [ip] at m; exact absurd m (by decide +kernel)
  | atClockEntry _ _ rip _ => rw [ip] at rip; exact absurd rip (by decide)
  | inPrep st =>
    cases st with
    | pipes p =>
      cases p with
      | prePipe1 _ _ pcs _ _ _ _ _ _ _ => exact (off_pcs ip pcs (by decide)).elim
      | inMemset1 _ _ ms _ _ _ _ _ | inMemset2 _ _ ms _ _ _ _ _ =>
        have high := memset_high ms
        rw [ip] at high; exact absurd high (by decide)
      | inPipe2Pre _ _ _ st _ _ => exact (off_pcs ip st.pc (by decide)).elim
      | inPipe2Pending _ _ pend _ => obtain ⟨c, _⟩ := pend.call; exact (pending_not_selected c on).elim
      | inPipe2Ret _ _ _ rip _ _ _ _ _ => rw [ip] at rip; exact absurd rip (by decide)
      | postPipe _ _ _ _ rsp _ _ => exact rsp
    | format f =>
      cases f with
      | f1 st => exact (off_pcs ip st.inPCs (by decide)).elim
      | f2 st => exact (off_pcs ip st.inPCs (by decide)).elim
    | writeSetup st => exact (off_pcs ip st.inPCs (by decide)).elim
    | postWrite _ st => exact (off_pcs ip st.inPCs (by decide)).elim
    | wipeClose _ st => exact (off_pcs ip st.inPCs (by decide)).elim
    | toClock st => exact (off_pcs ip st.inPCs (by decide)).elim
    | inWritePre _ _ ex =>
      obtain ⟨_, _, _, _, _, _, _, wp, _⟩ := ex
      exact (off_pcs ip wp.pc (by decide)).elim
    | inWritePending _ ex =>
      obtain ⟨_, _, _, _, pend⟩ := ex
      obtain ⟨c, _⟩ := pend.call; exact (pending_not_selected c on).elim
    | inWriteRet _ _ _ rip _ _ _ _ _ _ => rw [ip] at rip; exact absurd rip (by decide)
    | inClosePre _ _ ex =>
      obtain ⟨_, _, _, _, _, cp, _⟩ := ex
      exact (off_pcs ip cp.pc (by decide)).elim
    | inClosePending _ ex =>
      obtain ⟨_, _, _, pend⟩ := ex
      obtain ⟨c, _⟩ := pend.call; exact (pending_not_selected c on).elim
    | inCloseRet _ _ rip _ _ _ => rw [ip] at rip; exact absurd rip (by decide)

/-- The `memset` #2 CALL enters `memset`; it does not arrive at its own continuation. -/
theorem memset2_call_away {pre t v i u es} (inv : Invariant installed pre t v) (src : SourceFacts pre t)
    (on : Control.selected t) (prev : previousStart (0x402c68 : BitVec 64).toNat = some t.RIP.toNat)
    (ran : Engine.step P t (.run i) = .next u es) (arrived : parentAt u 0x402c68) : False := by
  have known : previousStart (0x402c68 : BitVec 64).toNat = some 0x402c62 := by decide +kernel
  rw [known] at prev
  have ip : t.RIP = 0x402c62 := BitVec.eq_of_toNat_eq (by rw [← Option.some.inj prev]; rfl)
  have solo : Solo pid1 t := dispatcher_solo inv.endpoint on (by rw [ip]; decide +kernel)
  have rsp := rsp_at_memsetCall (Pid1Prov.prepInv_of_source inv src) on ip
  obtain ⟨su, urip, _⟩ := prep_memset2_call inv.endpoint.refined.machine solo ip rsp ran
  have eq := parentAt_selected_eq (selected_of_solo_prep su) arrived
  rw [urip] at eq
  exact absurd eq (by decide)

section
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs LinuxUserProofs.Bridge

/-- Copy of `NoChild.lastWrapperReturn` (`NoChild/PathB.lean`) with its adjacency check (a direct
5-byte CALL before the continuation) replaced by the hypothesis `adjacent`. -/
theorem lastCallReturn {target : BitVec 64} {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s)
    (rows : 0x400000 < target.toNat ∧ target.toNat < 0x407000 ∧ gateDirectSources target.toNat = [] ∧
      target.toNat ∉ ReleasePC.repeatString ∧ target.toNat ∉ indirectTargets ∧
      (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ target.toNat) ∧
      (∀ p ∈ syscallPCs.map BitVec.toNat, p+2 ≠ target.toNat))
    (adjacent : ∀ {pre t v i u es}, Invariant installed pre t v → SourceFacts pre t → Control.selected t →
      previousStart target.toNat = some t.RIP.toNat → Engine.step P t (.run i) = .next u es →
      parentAt u target → False)
    (here : parentAt s target) :
    ∃ pre r idle v i f older, h = pre ++ r :: idle ∧ Invariant installed pre r.before v ∧
      r.decision = .run i ∧ Control.selected r.before ∧
      Engine.step P r.before (.run i) = .next r.after r.events ∧ parentAt r.after target ∧
      Pid1Phase.RetSuccessor r.before ∧ callStack pre = f :: older ∧ stackPtr r.before = f.slot ∧
      f.continuation = target ∧ ∀ x ∈ idle, idleAt x target := by
  obtain ⟨lo,hi,direct,rep,ind,crypto,noSys⟩ := rows
  obtain ⟨front,r,idle,v,cut,before,step,arrived,changed,quiet,_⟩ := last_arrival inv
    (fun eq => by rw [eq] at lo; exact (Nat.lt_irrefl _ lo)) here
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past cut
  obtain ⟨i,decision,on⟩ : ∃ i, r.decision = .run i ∧ Control.selected r.before := by
    cases seen : parentInstruction r with
    | none => exact (changed ⟨seen,passiveArrival noSys before mi step seen arrived⟩).elim
    | some pc =>
      obtain ⟨i,decision,on,_⟩ := parentInstruction_source seen
      exact ⟨i,decision,on⟩
  have ran := decision ▸ step
  change Engine.step P r.before (.run i) = .next r.after r.events at ran
  have op : Pid1Phase.RetSuccessor r.before := by
    cases strict_run_census_at before on ran (extra.stack.toSS.switch.bound on) with
    | syscall t entry found phase _ =>
      obtain ⟨ctx,vis,_⟩ := arrived
      simp [Control.scrubContext,found,phase,bind,Option.bind] at vis
    | ordinary row cases_ =>
      have sel : Control.selected r.after := ⟨row.current.trans on.1,row.task ▸ on.2⟩
      have dst := (parentAt_selected_eq sel arrived).symm
      rcases cases_ with live | static | ret
      · rcases live_gate_arrival live ran arrived (Nat.le_of_lt lo) hi with silent | ⟨_,_,_,_,_,call⟩
        · have impossible := silent.1; simp [parentInstruction,on.1,on.2] at impossible
        · exact (crypto _ call.call rfl).elim
      · have noBranch {z : KernelState} (low : 0x400000 ≤ z.RIP.toNat) (high : z.RIP.toNat < 0x407000)
            (actual : relativeBranchAt z.RIP.toNat = some target) : False := by
          have origin := relative_source_listed low high (Nat.le_of_lt lo) hi actual
          rw [direct] at origin; cases origin
        rcases static with adj | ⟨low,high,br⟩ | repeated | indirect
        · have prev : previousStart target.toNat = some r.before.RIP.toNat := dst ▸ adj
          exact (adjacent before (NoChild.beforeSource src cut) on prev ran arrived).elim
        · exact (noBranch low high (dst ▸ br)).elim
        · exact (rep (dst ▸ repeated)).elim
        · exact (ind (dst ▸ indirect)).elim
      · exact ret
  obtain ⟨f,older,stack,top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
    ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) extra.stack.toSS before on op.1 op.2.1 op.2.2
  obtain ⟨rip,_,tables⟩ := gate_ret_step before.endpoint.refined.machine on op.1 op.2.1 op.2.2 ran
  have sel : Control.selected r.after := by simpa only [Control.selected,tables] using on
  have eq := (extra.liveFrames f (stack ▸ List.mem_cons_self)).stackTop_eq on top
  exact ⟨front,r,idle,v,i,f,older,cut,before,decision,on,ran,arrived,op,stack,top,
    eq.symm.trans (rip.symm.trans (parentAt_selected_eq sel arrived).symm),quiet⟩

end

/-! ## The five kinds of state -/

/-- The top frame's continuation is `c`. -/
def TopAt (h : List Edge) (c : BitVec 64) : Prop :=
  ∃ f, (callStack h).head? = some f ∧ f.continuation = c

/-- The states from the third `pipe2` reply to the pending input close. -/
inductive WinState (h : List Edge) (s : KernelState) : Prop where
  | body (sel : Control.selected s) (mem : s.RIP.toNat ∈ closeRegionPCs)
  | pipeRet (top : TopAt h 0x402c44) (sel : Control.selected s) (ret : s.RIP = 0x400117)
  | memset (top : TopAt h 0x402c68)
  | write (top : TopAt h 0x40337e)
  | close (top : TopAt h 0x40340e) (open_ : Solo pid1 s → s.RIP ≠ 0x400234)

/-- `Fresh` at every window state of a shorter history. -/
def WinBelow (n : Nat) : Prop :=
  ∀ {h s w}, h.length < n → Invariant installed h s w → WinState h s → Fresh h s

theorem kind_close {h s w} (facts : NoChild.Facts) (ih : WinBelow h.length) (inv : Invariant installed h s w)
    (top : TopAt h 0x40340e) (notRet : Solo pid1 s → s.RIP ≠ 0x400234) : Fresh h s := by
  obtain ⟨f, head, cont⟩ := top
  have src := facts inv
  have reach := inv.reached
  cases reach with
  | boot _ _ => simp [callStack] at head
  | @snoc h0 t d _ es _ step =>
    obtain ⟨v, archive⟩ := inv.prefix h0.length (Edge.mk t d s es) (by simp)
    have prior : Invariant installed h0 t v := by simpa using archive
    have psrc : SourceFacts h0 t := NoChild.beforeSource src (tail := []) rfl
    have short : h0.length < (h0 ++ [Edge.mk t d s es]).length := by simp
    have prep0 := Pid1Prov.prepInv_of_source prior psrc
    rw [callStack_snoc] at head
    cases sc : stackChange ⟨t, d, s, es⟩ with
    | push g =>
      rw [sc] at head
      obtain rfl : g = f := by simpa [adjustStack] using head
      obtain ⟨_, sel, alts⟩ := call_site_alts sc cont
      have ip := site_of_alts (p := 0x403409) alts (by decide +kernel)
      have old := ih short prior (.body sel (by rw [ip]; decide +kernel))
      have solo : Solo pid1 t := dispatcher_solo prior.endpoint sel (by rw [ip]; decide +kernel)
      exact Fresh.step1 inv src (solo_edge_quiet psrc.machine solo step) old
    | pop =>
      rw [sc] at head
      exact (popped_into_prep prep0 head (by rw [cont]; decide)).elim
    | retire => rw [sc] at head; simp [adjustStack] at head
    | keep =>
      rw [sc] at head
      change (callStack h0).head? = some f at head
      cases Pid1Prov.closeFrameStage_of_table prep0 head cont with
      | before fd solo st =>
        have open0 : Solo pid1 t → t.RIP ≠ 0x400234 := fun _ eq => by
          have mem := List.mem_map_of_mem (f := BitVec.toNat) st.pc
          rw [eq] at mem
          exact absurd mem (by decide)
        exact Fresh.step1 inv src (solo_edge_quiet psrc.machine solo step)
          (ih short prior (.close ⟨f, head, cont⟩ open0))
      | returned solo ret sp slot =>
        by_cases run : ∃ i, d = .run i
        · obtain ⟨i, rfl⟩ := run
          obtain ⟨_, _, _, _, _, pop, _⟩ := wrapper_ret_step prior solo (Or.inr (Or.inr rfl)) ret sp slot step
          rw [sc] at pop; cases pop
        · obtain ⟨qv, _, _⟩ := nonrun_solo_silent_prep psrc.machine solo (fun i eq => run ⟨i, eq⟩) step
          exact (notRet (qv.view.solo solo) ((view_rip qv.view).trans ret)).elim
      | pending input fd pipes pend =>
        obtain ⟨call, _⟩ := pend.call
        obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
        by_cases reply : ∃ a, d = .reply a
        · obtain ⟨a, rfl⟩ := reply
          obtain ⟨keys, i, q, ph, atQ, _, _, full⟩ := pipes
          obtain ⟨_, first⟩ := full rfl
          obtain ⟨su, rip, _⟩ := pipe_close_reply_step prior psrc.machine inv ph atQ first pend step
          exact (notRet su rip).elim
        · obtain ⟨qv, nc, _⟩ := pending_nonreply_silent_prep psrc.machine call.selected found phase
            pend.zombies (fun a eq => reply ⟨a, eq⟩) step
          exact Fresh.step1 inv src ⟨nc, qv.nsm⟩
            (ih short prior (.close ⟨f, head, cont⟩ (fun solo => (pending_not_solo call solo).elim)))

theorem kind_write {h s w} (facts : NoChild.Facts) (ih : WinBelow h.length) (inv : Invariant installed h s w)
    (top : TopAt h 0x40337e) : Fresh h s := by
  obtain ⟨f, head, cont⟩ := top
  have src := facts inv
  have reach := inv.reached
  cases reach with
  | boot _ _ => simp [callStack] at head
  | @snoc h0 t d _ es _ step =>
    obtain ⟨v, archive⟩ := inv.prefix h0.length (Edge.mk t d s es) (by simp)
    have prior : Invariant installed h0 t v := by simpa using archive
    have psrc : SourceFacts h0 t := NoChild.beforeSource src (tail := []) rfl
    have short : h0.length < (h0 ++ [Edge.mk t d s es]).length := by simp
    have prep0 := Pid1Prov.prepInv_of_source prior psrc
    rw [callStack_snoc] at head
    cases sc : stackChange ⟨t, d, s, es⟩ with
    | push g =>
      rw [sc] at head
      obtain rfl : g = f := by simpa [adjustStack] using head
      obtain ⟨_, sel, alts⟩ := call_site_alts sc cont
      have ip := site_of_alts (p := 0x403379) alts (by decide +kernel)
      have old := ih short prior (.body sel (by rw [ip]; decide +kernel))
      have solo : Solo pid1 t := dispatcher_solo prior.endpoint sel (by rw [ip]; decide +kernel)
      exact Fresh.step1 inv src (solo_edge_quiet psrc.machine solo step) old
    | pop =>
      rw [sc] at head
      exact (popped_into_prep prep0 head (by rw [cont]; decide)).elim
    | retire => rw [sc] at head; simp [adjustStack] at head
    | keep =>
      rw [sc] at head
      change (callStack h0).head? = some f at head
      have old := ih short prior (.write ⟨f, head, cont⟩)
      cases NoChild.writeFrameStage_of_table prep0 head cont with
      | before solo _ => exact Fresh.step1 inv src (solo_edge_quiet psrc.machine solo step) old
      | returned solo _ _ _ => exact Fresh.step1 inv src (solo_edge_quiet psrc.machine solo step) old
      | pending id0 fd0 count pipes pend =>
        obtain ⟨call, _⟩ := pend.call
        obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
        by_cases reply : ∃ a, d = .reply a
        · obtain ⟨a, rfl⟩ := reply
          exact Fresh.write_reply prior psrc.machine inv pipes pend step old
        · obtain ⟨qv, nc, _⟩ := pending_nonreply_silent_prep psrc.machine call.selected found phase
            pend.zombies (fun a eq => reply ⟨a, eq⟩) step
          exact Fresh.step1 inv src ⟨nc, qv.nsm⟩ old

theorem kind_memset {h s w} (facts : NoChild.Facts) (ih : WinBelow h.length) (inv : Invariant installed h s w)
    (top : TopAt h 0x402c68) : Fresh h s := by
  obtain ⟨f, head, cont⟩ := top
  have src := facts inv
  have reach := inv.reached
  cases reach with
  | boot _ _ => simp [callStack] at head
  | @snoc h0 t d _ es _ step =>
    obtain ⟨v, archive⟩ := inv.prefix h0.length (Edge.mk t d s es) (by simp)
    have prior : Invariant installed h0 t v := by simpa using archive
    have psrc : SourceFacts h0 t := NoChild.beforeSource src (tail := []) rfl
    have short : h0.length < (h0 ++ [Edge.mk t d s es]).length := by simp
    have prep0 := Pid1Prov.prepInv_of_source prior psrc
    rw [callStack_snoc] at head
    cases sc : stackChange ⟨t, d, s, es⟩ with
    | push g =>
      rw [sc] at head
      obtain rfl : g = f := by simpa [adjustStack] using head
      obtain ⟨_, sel, alts⟩ := call_site_alts sc cont
      have ip := site_of_alts (p := 0x402c62) alts (by decide +kernel)
      have old := ih short prior (.body sel (by rw [ip]; decide +kernel))
      have solo : Solo pid1 t := dispatcher_solo prior.endpoint sel (by rw [ip]; decide +kernel)
      exact Fresh.step1 inv src (solo_edge_quiet psrc.machine solo step) old
    | pop =>
      rw [sc] at head
      exact (popped_into_prep prep0 head (by rw [cont]; decide)).elim
    | retire => rw [sc] at head; simp [adjustStack] at head
    | keep =>
      rw [sc] at head
      change (callStack h0).head? = some f at head
      exact Fresh.step1 inv src (solo_edge_quiet psrc.machine (memset2Solo_of_table prep0 head cont) step)
        (ih short prior (.memset ⟨f, head, cont⟩))

theorem kind_pipeRet {h s w} (facts : NoChild.Facts) (ih : WinBelow h.length)
    (inv : Invariant installed h s w) (top : TopAt h 0x402c44) (on : Control.selected s)
    (atRet : s.RIP = 0x400117) : Fresh h s := by
  obtain ⟨f, head, cont⟩ := top
  have src := facts inv
  have reach := inv.reached
  cases reach with
  | boot _ _ => simp [callStack] at head
  | @snoc h0 t d _ es _ step =>
    obtain ⟨v, archive⟩ := inv.prefix h0.length (Edge.mk t d s es) (by simp)
    have prior : Invariant installed h0 t v := by simpa using archive
    have psrc : SourceFacts h0 t := NoChild.beforeSource src (tail := []) rfl
    have short : h0.length < (h0 ++ [Edge.mk t d s es]).length := by simp
    have idle : parentInstruction (Edge.mk t d s es) = none := by
      cases record : parentInstruction (Edge.mk t d s es) with
      | none => rfl
      | some pc =>
        obtain ⟨i, decision, selected, _⟩ := parentInstruction_source record
        change d = .run i at decision
        exact ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet ProvableZdr.Gate.Proof.Pid1Prov.noRun_to_wrapperRet)
          prior psrc.extra selected (decision ▸ step) on (by rw [atRet]; decide)).elim
    have head0 : (callStack h0).head? = some f := by
      rwa [callStack_snoc, Coverage.stackChange_of_peer idle] at head
    cases pipe3Stage_of_table (Pid1Prov.prepInv_of_source prior psrc) head0 cont with
    | before solo st =>
      obtain ⟨qv, _, _⟩ := nonrun_solo_silent_prep psrc.machine solo (no_run_of_idle idle solo) step
      have tr : t.RIP = 0x400117 := (view_rip qv.view).symm.trans atRet
      have mem := List.mem_map_of_mem (f := BitVec.toNat) st.pc
      rw [tr] at mem
      exact absurd mem (by decide)
    | returned solo ret _ _ =>
      obtain ⟨qv, nc, _⟩ := nonrun_solo_silent_prep psrc.machine solo (no_run_of_idle idle solo) step
      exact Fresh.step1 inv src ⟨nc, qv.nsm⟩
        (ih short prior (.pipeRet ⟨f, head0, cont⟩ (selected_of_solo_prep solo) ret))
    | pending pend prior2 =>
      obtain ⟨call, _⟩ := pend.call
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      by_cases reply : ∃ a, d = .reply a
      · obtain ⟨a, rfl⟩ := reply
        exact Fresh.pipe2_third prior psrc.machine inv src.machine pend prior2 step
      · obtain ⟨qv, _, _⟩ := pending_nonreply_silent_prep psrc.machine call.selected found phase
          pend.zombies (fun a eq => reply ⟨a, eq⟩) step
        have user := on.2
        have found' : s.external.task? pid1 = some call.task := by
          simpa only [KernelData.task?, qv.view.tasks] using found
        simp [found', phase, Task.Phase.isUser] at user

theorem kind_body {h s w} (facts : NoChild.Facts) (ih : WinBelow h.length) (inv : Invariant installed h s w)
    (sel : Control.selected s) (mem : s.RIP.toNat ∈ closeRegionPCs) : Fresh h s := by
  have src := facts inv
  have here : parentAt s s.RIP := ⟨_, Control.activeContext sel.1 sel.2, rfl⟩
  have tracked : s.RIP.toNat ∈ prepPCs := region_tracked _ mem
  by_cases c44 : s.RIP = 0x402c44
  · rw [c44] at here
    obtain ⟨pre, r, idle, v, i, f, older, split, before, run, on, ran, _, op, stack, _, cont, quiet⟩ :=
      NoChild.lastWrapperReturn inv src (by decide +kernel) here
    have psrc := NoChild.beforeSource src split
    have head : (callStack pre).head? = some f := by rw [stack]; rfl
    have short : pre.length < h.length := by rw [split, List.length_append, List.length_cons]; omega
    cases pipe3Stage_of_table (Pid1Prov.prepInv_of_source before psrc) head cont with
    | before _ st => exact (not_ret_of_mem op st.pc (by decide +kernel)).elim
    | pending pend _ => obtain ⟨c, _⟩ := pend.call; exact (pending_not_selected c on).elim
    | returned solo ret sp slot =>
      have old := ih short before (.pipeRet ⟨f, head, cont⟩ on ret)
      obtain ⟨su, _⟩ := wrapper_ret_step before solo (Or.inl rfl) ret sp slot ran
      exact Fresh.after_jump inv src split run (Receive.pid1_run_silent psrc.machine on.1 ran).2 su
        (fun x m => (quiet x m).1) old
  by_cases c7e : s.RIP = 0x40337e
  · rw [c7e] at here
    obtain ⟨pre, r, idle, v, i, f, older, split, before, run, on, ran, _, op, stack, _, cont, quiet⟩ :=
      NoChild.lastWrapperReturn inv src (by decide +kernel) here
    have psrc := NoChild.beforeSource src split
    have head : (callStack pre).head? = some f := by rw [stack]; rfl
    have short : pre.length < h.length := by rw [split, List.length_append, List.length_cons]; omega
    cases NoChild.writeFrameStage_of_table (Pid1Prov.prepInv_of_source before psrc) head cont with
    | before _ pc => exact (not_ret_of_mem op pc (by decide +kernel)).elim
    | pending _ _ _ _ pend => obtain ⟨c, _⟩ := pend.call; exact (pending_not_selected c on).elim
    | returned solo ret sp slot =>
      have old := ih short before (.write ⟨f, head, cont⟩)
      obtain ⟨su, _⟩ := wrapper_ret_step before solo (Or.inr (Or.inl rfl)) ret sp slot ran
      exact Fresh.after_jump inv src split run (Receive.pid1_run_silent psrc.machine on.1 ran).2 su
        (fun x m => (quiet x m).1) old
  by_cases c68 : s.RIP = 0x402c68
  · rw [c68] at here
    obtain ⟨pre, r, idle, v, i, f, older, split, before, run, on, ran, arrived, _, stack, _, cont, quiet⟩ :=
      lastCallReturn inv src (by decide +kernel) memset2_call_away here
    have psrc := NoChild.beforeSource src split
    have head : (callStack pre).head? = some f := by rw [stack]; rfl
    have short : pre.length < h.length := by rw [split, List.length_append, List.length_cons]; omega
    have old := ih short before (.memset ⟨f, head, cont⟩)
    have su := solo_of_prepInv (prep_at_after inv src split) arrived (by decide +kernel)
    exact Fresh.after_jump inv src split run (Receive.pid1_run_silent psrc.machine on.1 ran).2 su
      (fun x m => (quiet x m).1) old
  have notCont : s.RIP.toNat ∉ closeRegionConts := by
    intro m
    simp only [closeRegionConts, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m
    · exact c44 (BitVec.eq_of_toNat_eq (by rw [m]; rfl))
    · exact c68 (BitVec.eq_of_toNat_eq (by rw [m]; rfl))
    · exact c7e (BitVec.eq_of_toNat_eq (by rw [m]; rfl))
  obtain ⟨lo, hi, saved, single, table, crypto, inside⟩ := plain_ok _ mem notCont
  obtain ⟨pre, e, idle, v, i, split, before, run, on, ran, arrived, quiet, origin⟩ :=
    lastBranch inv src.extra.transfers src.prefixMachine lo hi saved single table crypto here
  have psrc := NoChild.beforeSource src split
  have short : pre.length < h.length := by rw [split, List.length_append, List.length_cons]; omega
  have su := solo_of_prepInv (prep_at_after inv src split) arrived tracked
  have viaPreds : e.before.RIP.toNat ∈ (previousStart s.RIP.toNat).toList ++ gateDirectSources s.RIP.toNat := by
    rcases origin with adj | listed
    · simp [adj]
    · simp [listed]
  have predIn : e.before.RIP.toNat ∈ closeRegionPCs := by
    rcases inside _ viaPreds with m | m
    · exact m
    · have urip := jmp_4032c2 before on m ran
      have eq := parentAt_selected_eq (selected_of_solo_prep su) arrived
      rw [urip] at eq
      rw [eq] at mem
      exact absurd mem (by decide +kernel)
  have old := ih short before (.body on predIn)
  exact Fresh.after_jump inv src split run (Receive.pid1_run_silent psrc.machine on.1 ran).2 su
    (fun x m => (quiet x m).1) old

theorem fresh_of_win (facts : NoChild.Facts) : ∀ n, WinBelow n := by
  intro n
  induction n with
  | zero => intro h s w lt; exact absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    intro h s w lt inv win
    have ih' : WinBelow h.length := fun lt' => ih (by omega)
    cases win with
    | body sel mem => exact kind_body facts ih' inv sel mem
    | pipeRet top sel ret => exact kind_pipeRet facts ih' inv top sel ret
    | memset top => exact kind_memset facts ih' inv top
    | write top => exact kind_write facts ih' inv top
    | close top nr => exact kind_close facts ih' inv top nr

/-! ## The deliverable -/

/-- At the pending input close the status pipe is empty. -/
theorem statusEmptyAtClose_of (facts : NoChild.Facts) : StatusEmptyAtClose := by
  intro h s w f id0 fd0 inv head cont pend
  obtain ⟨c, _⟩ := pend.call
  exact (fresh_of_win facts (h.length + 1) (Nat.lt_succ_self _) inv
    (.close ⟨f, head, cont⟩ (fun solo => (pending_not_solo c solo).elim))).statusEmpty

/-- `StatusEmptyAtClose` from the main proof's source facts. -/
theorem statusEmptyAtClose : StatusEmptyAtClose := statusEmptyAtClose_of (fun inv => inv.sourceFacts)

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker

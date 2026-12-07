import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSavedParts

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov Sub.Kept
open KfSigkill.SessionRbxParts (ctxOf here_of pc_of_at anchor_step rsp_in saved_row noCrypto crypto_off)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

private def cleanupSpans (caller lo hi : Nat) : List Span :=
  [⟨lo, hi, [caller]⟩, ⟨0x400280, 0x400297, [0x40041a, caller]⟩,
   ⟨0x400260, 0x400272, [0x400446, caller]⟩, ⟨0x400220, 0x400234, [0x4004c7, caller]⟩]

private def cleanupBeforePush (caller : Nat) : Row where
  anchors := [Span.at caller]
  live := [⟨0x400400, 0x400409, [caller]⟩]
  regs := [.rbx]

private def cleanupSavedRbx (caller : Nat) : Row where
  anchors := [Span.at 0x400409 [caller]]
  live := cleanupSpans caller 0x40040a 0x4004ff
  bytes := [(0x447998, 0x4479a0)]

private def cleanupRestoredRbx (caller : Nat) : Row where
  anchors := [Span.at 0x4004ff [caller]]
  live := [⟨0x400500, 0x400509, [caller]⟩]
  regs := [.rbx]

private def cleanupSeal : Row where
  anchors := [Span.at 0x405d69]
  live := cleanupSpans 0x405d69 0x400400 0x400509
  bytes := [(0x447b98, 0x447ba0)]

private theorem closedCleanupBeforePush : ∀ c ∈ cleanupReturnCallers, (cleanupBeforePush c).closed = true := by
  decide +kernel
private theorem closedCleanupSavedRbx : ∀ c ∈ cleanupReturnCallers, (cleanupSavedRbx c).closed = true := by
  decide +kernel
private theorem closedCleanupRestoredRbx : ∀ c ∈ cleanupReturnCallers, (cleanupRestoredRbx c).closed = true := by
  decide +kernel
private theorem closedCleanupSeal : cleanupSeal.closed = true := by decide +kernel

private def cleanupSyscalls (p : Span) : Prop :=
  ∀ row ∈ Coverage.syscallRows, p.lo ≤ row.1 → row.1 ≤ p.hi →
    row.2 = 3 ∨ row.2 = 62 ∨ (row.2 = 61 ∧ row.1 = 0x400270 ∧ [0x400446] <+: p.chain)

private instance (p : Span) : Decidable (cleanupSyscalls p) := by
  unfold cleanupSyscalls
  infer_instance

private theorem cleanupCallMisses {r : Row} {p : Span} (syscalls : cleanupSyscalls p)
    (noCrypto : noCrypto p = true) (statusApart : ∀ j < 4, ¬ r.Q (0x447994 + j)) : CallMissesP r p := by
  have disjoint {h s w} {task entry} (inv : Invariant installed h s w) (parts : Parts h s)
      (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
      (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
      (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
      AvoidRel.SyscallWriteDisjoint r.Q s.external (Engine.syscallNumber entry.context)
        (Engine.syscallArguments entry.context) := by
    rcases syscalls _ (saved_row parts.machine found carries) on.1 on.2.1 with close | kill | wait
    · change (Engine.syscallNumber entry.context).toNat = 3 at close
      simp [AvoidRel.SyscallWriteDisjoint, close]
    · change (Engine.syscallNumber entry.context).toNat = 62 at kill
      simp [AvoidRel.SyscallWriteDisjoint, kill]
    · obtain ⟨nr, pc, chain⟩ := wait
      change (Engine.syscallNumber entry.context).toNat = 61 at nr
      obtain ⟨_, _, regs, _⟩ := Sub.Pid1Stack.measured_of_carries parts.machine found carries
      have status := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSavedParts
        ProvableZdr.Gate.Proof.KfSigkill.SealRestore.statusAddress) inv parts past
        (.inr ⟨task, entry, found, carries, rfl⟩) pc (chain.trans on.2.2)
      change (Engine.syscallArguments entry.context).arg2 = 0x447994 at status
      simp only [AvoidRel.SyscallWriteDisjoint, nr]
      exact ⟨.inr (fun j small => by rw [status]; exact statusApart j small), .inl (regs.wait nr).2⟩
  exact {
    pending := fun inv parts past call on => by
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      exact disjoint inv parts past found (.inl phase) on
    blocked := fun inv parts past task entry wait found phase on =>
      (parts.stop.pid1WaitArgs found phase).writeDisjoint
        (disjoint inv parts past found (.inr (.inl ⟨wait, phase⟩)) on)
    crypto := fun _ _ _ call on => (crypto_off noCrypto call on).elim }

private theorem cleanupSavedRbxCalls {caller : Nat} (site : caller ∈ cleanupReturnCallers)
    (p : Span) (member : p ∈ (cleanupSavedRbx caller).live) : CallMissesP (cleanupSavedRbx caller) p := by
  have checked : ∀ c ∈ cleanupReturnCallers, ∀ q ∈ (cleanupSavedRbx c).live,
      cleanupSyscalls q ∧ noCrypto q = true := by decide +kernel
  obtain ⟨syscalls, crypto⟩ := checked caller site p member
  apply cleanupCallMisses syscalls crypto
  intro j small watched
  obtain ⟨interval, hit, lo, _⟩ := watched
  obtain rfl : interval = (0x447998, 0x4479a0) := List.mem_singleton.mp hit
  dsimp only at lo
  omega

private theorem cleanupSealCalls (p : Span) (member : p ∈ cleanupSeal.live) : CallMissesP cleanupSeal p := by
  have checked : ∀ q ∈ cleanupSeal.live, cleanupSyscalls q ∧ noCrypto q = true := by decide +kernel
  obtain ⟨syscalls, crypto⟩ := checked p member
  apply cleanupCallMisses syscalls crypto
  intro j small watched
  obtain ⟨interval, hit, lo, _⟩ := watched
  obtain rfl : interval = (0x447b98, 0x447ba0) := List.mem_singleton.mp hit
  dsimp only at lo
  omega

private theorem cleanupRsp {h s pc value} (src : SourceFacts h s) (on : Control.selected s)
    (atPC : s.RIP = BitVec.ofNat 64 pc) (point : Sub.Pid1Stack.rspIn (BitVec.ofNat 64 pc).toNat = (value, value)) :
    s.regValue .rsp = BitVec.ofNat 64 value := by
  have bound := rsp_in src.extra.pid1Frames.2.1 on
  rw [atPC, point] at bound
  change value ≤ (s.regValue .rsp).toNat ∧ (s.regValue .rsp).toNat ≤ value at bound
  have eq := Nat.le_antisymm bound.2 bound.1
  have small : value < 2^64 := eq ▸ (s.regValue .rsp).isLt
  apply BitVec.eq_of_toNat_eq
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using eq

private theorem cleanupRbxBeforePush {h s w caller} (site : caller ∈ cleanupReturnCallers)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (position : onSpan h (ThreadContext.capture s) (Span.at 0x400409 [caller])) :
    s.regValue .rbx = 0x44e040 := by
  have holds := Row.holds_regs_src (cleanupBeforePush caller) (closedCleanupBeforePush _ site)
    (by simp [cleanupBeforePush]) rfl (by simp [cleanupBeforePush]) inv src
  have onRow : onSpan h (ThreadContext.capture s) ⟨0x400400, 0x400409, [caller]⟩ :=
    ⟨Nat.le_trans (by decide : 0x400400 ≤ 0x400409) position.1, position.2⟩
  obtain ⟨pre, e, v, tail, i, cut, old, choice, selected, anchor, regs, _⟩ :=
    holds _ (here_of on) ⟨_, List.mem_cons_self, onRow⟩
  rw [show s.regValue .rbx = (ThreadContext.capture s).get .rbx from rfl, regs .rbx (by simp [cleanupBeforePush])]
  rcases anchor with ⟨_, p, mem, low, high, _⟩ | ⟨_, mem, _⟩
  · obtain rfl := List.mem_singleton.mp mem
    have pc : e.before.RIP.toNat = caller := by
      change caller ≤ e.before.RIP.toNat at low
      change e.before.RIP.toNat ≤ caller at high
      omega
    have checked : ∀ c ∈ cleanupReturnCallers, regsOK (cleanupBeforePush c) c = true ∧
        c ∈ sessionIngress ∧ ReleasePC.reached c = true := by decide +kernel
    obtain ⟨kept, ingress, reached⟩ := checked _ site
    rw [own_regs (r := cleanupBeforePush caller) kept old selected pc (anchor_step inv cut choice)
      .rbx (by simp [cleanupBeforePush])]
    exact sessionIngressBase_of_table (ctx := ThreadContext.capture e.before) (pc ▸ ingress)
      ((Sub.Kept.src_prefix src cut).extra.pid1Frames.2.2.2.2.1 selected
        (by simp [gateTable, show (ThreadContext.capture e.before).RIP.toNat = caller from pc, reached]))
  · simp [cleanupBeforePush] at mem

private theorem cleanupRbxPop {h s w i u es caller} (site : caller ∈ cleanupReturnCallers)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (position : onSpan h (ThreadContext.capture s) (Span.at 0x4004ff [caller]))
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .rbx = 0x44e040 := by
  have holds := Row.holds_srcP (cleanupSavedRbx caller) (closedCleanupSavedRbx _ site)
    (by simp [cleanupSavedRbx]) (cleanupSavedRbxCalls site) (by simp [cleanupSavedRbx]) inv src
  have onRow : onSpan h (ThreadContext.capture s) ⟨0x40040a, 0x4004ff, [caller]⟩ :=
    ⟨Nat.le_trans (by decide : 0x40040a ≤ 0x4004ff) position.1, position.2⟩
  obtain ⟨pre, e, v, tail, j, cut, old, choice, selected, anchor, _, bytes, _⟩ :=
    holds _ (here_of on) ⟨_, List.mem_cons_self, onRow⟩
  rcases anchor with ⟨_, p, mem, atPush⟩ | ⟨_, mem, _⟩
  · have exactly : p = Span.at 0x400409 [caller] := List.mem_singleton.mp mem
    subst p
    have source := Sub.Kept.src_prefix src cut
    have entered := cleanupRbxBeforePush site old source selected atPush
    have pc := pc_of_at (a := 0x400409) rfl rfl atPush.1 atPush.2.1
    have sp := cleanupRsp source selected pc (value := 0x4479a0) (by decide +kernel)
    have eff := WriteCensus.gateStepExactBacking F400400.row400409 old.endpoint.refined.machine selected pc
      (anchor_step inv cut choice)
    have stored : memLoad e.after.external (e.before.regValue .rsp - 8) 64 =
        e.before.regValue .rbx := eff.1.writes.2
    rw [sp, entered] at stored
    have initial := WordAt.of_bss_load (addr := 0x447998) (val := 0x44e040)
      old.endpoint.refined.machine selected (by rw [eff.2]) (by decide) (by decide) stored
    have word : WordAt s 0x447998 0x44e040 := by
      refine ⟨initial.1, initial.2.1, fun k small => ?_⟩
      exact (bytes _ ⟨(0x447998, 0x4479a0), List.mem_cons_self, by dsimp; omega⟩).trans (initial.2.2 k small)
    have popPC := pc_of_at (a := 0x4004ff) rfl rfl position.1 position.2.1
    have popSP := cleanupRsp src on popPC (value := 0x447998) (by decide +kernel)
    have load := (F400400.row4004ff.step inv.endpoint.refined.machine on popPC step).1.writes.1
    change u.regValue .rbx = memLoad s.external (s.regValue .rsp) 64 at load
    rw [load, popSP]
    exact WordAt.memLoad_eq on word
  · simp [cleanupSavedRbx] at mem

private theorem cleanupRbxAtRet {h s w caller} (site : caller ∈ cleanupReturnCallers)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (position : onSpan h (ThreadContext.capture s) (Span.at 0x400509 [caller])) :
    s.regValue .rbx = 0x44e040 := by
  have holds := Row.holds_regs_src (cleanupRestoredRbx caller) (closedCleanupRestoredRbx _ site)
    (by simp [cleanupRestoredRbx]) rfl (by simp [cleanupRestoredRbx]) inv src
  have onRow : onSpan h (ThreadContext.capture s) ⟨0x400500, 0x400509, [caller]⟩ :=
    ⟨Nat.le_trans (by decide : 0x400500 ≤ 0x400509) position.1, position.2⟩
  obtain ⟨pre, e, v, tail, i, cut, old, choice, selected, anchor, regs, _⟩ :=
    holds _ (here_of on) ⟨_, List.mem_cons_self, onRow⟩
  rw [show s.regValue .rbx = (ThreadContext.capture s).get .rbx from rfl, regs .rbx (by simp [cleanupRestoredRbx])]
  rcases anchor with ⟨_, p, mem, atPop⟩ | ⟨_, mem, _⟩
  · have exactly : p = Span.at 0x4004ff [caller] := List.mem_singleton.mp mem
    subst p
    exact cleanupRbxPop site old (Sub.Kept.src_prefix src cut) selected atPop (anchor_step inv cut choice)
  · simp [cleanupRestoredRbx] at mem

private theorem cleanupSealAtRet {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s)
    (position : onSpan h (ThreadContext.capture s) (Span.at 0x400509 [0x405d69])) :
    WordAt s (Control.phaseSP + 0x1c8) 0x5510f1 := by
  have holds := Row.holds_srcP cleanupSeal closedCleanupSeal (by simp [cleanupSeal])
    cleanupSealCalls (by simp [cleanupSeal]) inv src
  have onRow : onSpan h (ThreadContext.capture s) ⟨0x400400, 0x400509, [0x405d69]⟩ :=
    ⟨Nat.le_trans (by decide : 0x400400 ≤ 0x400509) position.1, position.2⟩
  obtain ⟨pre, e, v, tail, i, cut, old, choice, selected, anchor, _, bytes, _⟩ :=
    holds _ (here_of on) ⟨_, List.mem_cons_self, onRow⟩
  rcases anchor with ⟨_, p, mem, atCall⟩ | ⟨_, mem, _⟩
  · have exactly : p = Span.at 0x405d69 := List.mem_singleton.mp mem
    subst p
    have ip := pc_of_at rfl rfl atCall.1 atCall.2.1
    have atSource := (Sub.Kept.src_prefix src cut).extra.pid1Frames.2.2.2.2.1 selected
      (by change (gateTable e.before.RIP.toNat).isSome; rw [ip]; decide +kernel)
    have sealSlot := sealWord_of_table (ctx := ThreadContext.capture e.before)
      (by change e.before.RIP.toNat ∈ sealSpillSites; rw [ip]; decide +kernel) atSource
    have after := IssueSpill.output_kept_seal old selected
      (sessionIngressBase_of_table (ctx := ThreadContext.capture e.before)
        (by change e.before.RIP.toNat ∈ sessionIngress; rw [ip]; decide +kernel) atSource)
      (by rw [ip]; decide +kernel) (by rw [ip]; decide) (by rw [ip]; decide)
      sealSlot (anchor_step inv cut choice)
    refine ⟨after.1, after.2.1, fun k small => ?_⟩
    exact (bytes _ ⟨(0x447b98, 0x447ba0), List.mem_cons_self, by
      change 0x447b98 ≤ 0x447b98+k ∧ 0x447b98+k < 0x447ba0
      omega⟩).trans (after.2.2 k small)
  · simp [cleanupSeal] at mem

theorem cleanupReturnFrame_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : CleanupReturnFrame h s := by
  intro on ip f head caller
  obtain ⟨older, stack⟩ := List.head?_eq_some_iff.mp head
  have pos : onSpan h (ThreadContext.capture s) (Span.at 0x400509 [f.edge.before.RIP.toNat]) := by
    refine ⟨?_, ?_, ?_⟩
    · change 0x400509 ≤ s.RIP.toNat; rw [ip]; decide
    · change s.RIP.toNat ≤ 0x400509; rw [ip]; decide
    · rw [callSites, stack, List.map_cons]
      exact ⟨_, rfl⟩
  exact ⟨cleanupRbxAtRet caller inv src on pos, fun long => cleanupSealAtRet inv src on (long ▸ pos)⟩

end ProvableZdr.Gate.Proof.Pid1Prov

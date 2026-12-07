import ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillReturn
import ProvableZdr.Gate.Census.LiveCryptoDF
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Sub.Kept
open CallSetup Census CryptoBridge Pid1OpenSites.Launch

/-- A live crypto invocation cannot enter a gate span which excludes all crypto continuations. -/
theorem own_gate_before {l : List Span}
    (check : l.all (fun p => decide (0x400000 ≤ p.lo ∧ p.hi < 0x407000) &&
      ReleasePC.cryptoCalls.all (fun row => decide (row.2.2 < p.lo ∨ p.hi < row.2.2))) = true)
    {h s w i u es v} (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (here : Here u v)
    (onRow : ∃ p ∈ l, onSpan (h ++ [⟨s, .run i, u, es⟩]) v p) : ReleasePC.reached s.RIP.toNat = true := by
  rcases inv.endpoint.refined.machine.control sel with gate | live
  · exact gate_reached_of_gateInstruction gate
  · have selU := (LiveCryptoDF.liveCrypto_step_stack inv live sel step).2.2.1
    cases here_selected selU here
    obtain ⟨p, listed, lo, hi, _⟩ := onRow
    change p.lo ≤ u.RIP.toNat at lo
    change u.RIP.toNat ≤ p.hi at hi
    obtain ⟨bounds, nocrypto⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check p listed)
    obtain ⟨low, high⟩ := of_decide_eq_true bounds
    rcases live_gate_arrival live step ⟨_, Control.activeContext selU.1 selU.2, rfl⟩
      (Nat.le_trans low lo) (Nat.lt_of_le_of_lt hi high) with ⟨none, _⟩ | ⟨_, _, _, _, _, call⟩
    · simp [parentInstruction, sel.1, sel.2] at none
    · rcases of_decide_eq_true (List.all_eq_true.mp nocrypto _ call.call) with below | above
      · exact (Nat.not_lt_of_ge lo (show u.RIP.toNat < p.lo from below)).elim
      · exact (Nat.not_lt_of_ge hi (show p.hi < u.RIP.toNat from above)).elim

private theorem carried_reached (source : ReachedSource) {h s w task entry}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) : ReleasePC.reached (Pid1Prov.savedIssueContext entry).RIP.toNat = true := by
  obtain ⟨pc, ret, regs, _⟩ := Sub.Pid1Stack.measured_of_carries (source inv).machine found carries
  have ip : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - 2 = pc; rw [ret]; exact BitVec.add_sub_cancel _ _
  rw [ip]; exact row_reached regs.row

/-- The measured kill, wait and marker stages at any live context, including a saved syscall. -/
theorem killW_state_of_readPipe (source : ReachedSource) (returns : CallReturns) (phase : KillPhase) (post : PostForkSilent)
    (waitSite : WaitSite) (markerPipe : ReadPipeAt false)
    (bx : RowHolds Bx) (r15 : RowHolds R15)
    {h s w ctx} (inv : Invariant installed h s w) (here : Here s ctx)
    (on : ∃ p ∈ KillW.live, onSpan h ctx p) (reach : ReleasePC.reached ctx.RIP.toNat = true) :
    KState h s ctx := by
  have hold : RowHolds KillW := fun inv => Row.holds_regs_src KillW KillW_closed (by simp [KillW])
    rfl (by simp [KillW]) inv (source inv)
  have forkOn : RowHolds ForkOn := fun inv => Row.holds_regs_src ForkOn ForkOn_closed (by simp [ForkOn])
    rfl (by simp [ForkOn]) inv (source inv)
  have since := hold inv ctx here on
  let J (hh : List Edge) (b : KernelState) (v : ThreadContext) :=
    (∃ p ∈ KillW.live ++ KillW.anchors, onSpan hh v p) → ReleasePC.reached v.RIP.toNat = true → KState hh b v
  have walk : ∀ v, Here s v → J h s v := by
    refine since_hist (r := KillW) rfl (J := fun hh b => ∀ v, Here b v → J hh b v) inv since ?_ ?_
    · rintro h0 s0 u0 i es w0 w1 ia selected ⟨p, mem, lo, hi, _⟩ run ib v hv _ _
      cases (List.mem_singleton.mp mem : p = Span.at 0x40385d)
      obtain ⟨stage, mon⟩ := killW_start phase ia selected (BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)) run ib v hv
      exact ⟨0, .empty, .k0, stage, trivial, mon⟩
    · rintro h1 ⟨b, d, u, ev⟩ wa wb ia ib stay prev
      have run := reached_edge ib.reached (⟨b, d, u, ev⟩ : Edge) (by simp)
      apply walk_edge (Φ := J) source ia ib _ _ _ prev
      · rintro i rfl selected old v hv onU _
        have reach := own_gate_before (by decide +kernel) ia selected run hv onU
        have onS := stay _ (here_capture selected) reach
        obtain ⟨st, mb, lev, stage, mem, mon⟩ := old onS reach
        obtain ⟨st', mb', lev', stage', mem', move⟩ :=
          killW_own source bx r15 ia selected run ib onS stage mem v hv onU
        exact ⟨st', mb', lev', stage', mem', move _ (mon.peer (by simp [Edge.call]))⟩
      · intro v shown _ bytes quiet old _ reach
        obtain ⟨st, mb, lev, stage, mem, mon⟩ := old (stay v (.inl shown) reach) reach
        exact ⟨st, mb, lev, stage, mem.of_same bytes, mon.peer quiet⟩
      · intro task entry found carries old v hv _ _
        have reach := carried_reached source ia found carries
        have onS := stay _ (.inr ⟨task, entry, found, carries, rfl⟩) reach
        obtain ⟨st, mb, lev, stage, mem, mon⟩ := old onS reach
        have kind := killW_call source ia found carries onS stage
        have site := site_carried forkOn (by decide +kernel) ia stay found carries reach
        rcases carried_edge returns source ia run found carries v hv with ⟨rfl, pending⟩ |
          ⟨val, c, rfl, call, pid, result⟩
        · exact killW_pending_of_silence source post ia run found carries site kind stage mem mon pending
        · exact killW_return_of_readPipe source post waitSite markerPipe ia ib run found carries site
            kind mem mon call pid result
  obtain ⟨p, hp, pon⟩ := on
  exact walk ctx here ⟨p, List.mem_append_left _ hp, pon⟩ reach

/-- Recover the wait status, stack spill, marker bytes, and collecting attempt at the marker-count store. -/
theorem killW_at_of_readPipe (source : ReachedSource) (returns : CallReturns) (phase : KillPhase) (post : PostForkSilent)
    (waitSite : WaitSite) (markerPipe : ReadPipeAt false)
    (bx : RowHolds Bx) (r15 : RowHolds R15)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = 0x403902) :
    ∃ st mb, KMon st mb h .m5 ∧ KMem st s .m5 ∧ (s.regValue .rax).toNat = mb.size ∧ mb.size ≤ 1 := by
  have on : ∃ p ∈ KillW.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x403860, 0x40390a, []⟩, by simp [KillW], by change 0x403860 ≤ s.RIP.toNat; rw [ip]; decide,
      by change s.RIP.toNat ≤ 0x40390a; rw [ip]; decide, List.nil_prefix⟩
  obtain ⟨st, mb, lev, stage, mem, mon⟩ := killW_state_of_readPipe source returns phase post waitSite
    markerPipe bx r15 inv (here_capture sel) on (by change ReleasePC.reached s.RIP.toNat = true; rw [ip]; decide +kernel)
  obtain ⟨rfl, count, bound⟩ := stage.at_count ip
  exact ⟨st, mb, mon, mem, count, bound⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain

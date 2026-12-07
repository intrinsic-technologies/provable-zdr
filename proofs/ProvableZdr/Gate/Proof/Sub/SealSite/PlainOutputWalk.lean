import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputExit

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census Sub.Kept CryptoBridge Pid1OpenSites.Launch

def MarkedCollection (pred : ByteArray → Prop) (h : List Edge) : Prop :=
  ∃ keys j r t q marker, Coll h keys j r t q ∧ q.marker = some marker ∧ pred marker

private theorem outputWalk_entry {h s w task entry} (source : ReachedSource) (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (stay : ∀ v, Here s v → ReleasePC.reached v.RIP.toNat = true →
      ∃ p ∈ OutputWalk.live ++ OutputWalk.anchors, onSpan h v p) :
    (Pid1Prov.savedIssueContext entry).RIP = 0x4000ce ∧ entry.returnPoint.rip = 0x4000d0 ∧
      (Engine.syscallNumber entry.context).toNat = 0 := by
  obtain ⟨pc, ret, regs, _⟩ := Sub.Pid1Stack.measured_of_carries (source inv).machine found carries
  have ip : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - 2 = pc; rw [ret]; exact BitVec.add_sub_cancel _ _
  obtain ⟨p, mem, lo, hi, _⟩ := stay _ (.inr ⟨task, entry, found, carries, rfl⟩)
    (by rw [ip]; exact row_reached regs.row)
  rw [ip] at lo hi
  have table : (OutputWalk.live ++ OutputWalk.anchors).all (fun span => Coverage.syscallRows.all (fun pair =>
    !(decide (span.lo ≤ pair.1) && decide (pair.1 ≤ span.hi)) || decide (pair = (0x4000ce, 0)))) = true := by
    decide +kernel
  have ok := List.all_eq_true.mp (List.all_eq_true.mp table p mem) _ regs.row
  simp only [lo, hi, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq, Prod.mk.injEq] at ok
  have pc' := ip_of ok.1
  exact ⟨ip.trans pc', by rw [ret, pc']; decide, ok.2⟩

/-- An output-read completion either keeps collection live or enters the caller's exit tests. -/
private theorem outputWalk_return_of_readPipe {pred : ByteArray → Prop} (post : PostForkSilent)
    (outputPipe : ReadPipeAt true) {h s w d u es w' task entry val c}
    (inv : Invariant installed h s w) (next : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (step : Engine.step P s d = .next u es) (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) (site : siteAt h s = .launch ∧ ¬ Prepare h s)
    (ret : entry.returnPoint.rip = 0x4000d0) (num : (Engine.syscallNumber entry.context).toNat = 0)
    (collected : MarkedCollection pred h) (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (result : c.result = some val.toInt) : MarkedCollection pred (h ++ [⟨s, d, u, es⟩]) ∨
      OutputExit (entry.complete val).RIP ((entry.complete val).get .rax) (fl (entry.complete val)) := by
  by_cases last : LastRead val
  · exact .inr (.ret ret (by rw [complete_rax]; exact last))
  obtain ⟨keys, j, r, t, q, marker, coll, marked, yes⟩ := collected
  have si := post inv site step call pid coll.active
  have nr := (call_entry call pid found carries).1.trans num
  obtain ⟨_,_,file,pipe⟩ := outputPipe.file inv site.1 si.step nr (by simp [marked])
  left
  by_cases intr : val = eintr
  · have keep := coll.kept (read_interrupted_outcome si nr result file pipe (by rw [intr]; decide))
    exact ⟨keys, j, r, t, q, marker, keep, marked, yes⟩
  have sign : val.msb = false := Bool.eq_false_iff.mpr (fun neg => last (Or.inr ⟨neg, intr⟩))
  have nz : val ≠ 0 := fun z => last (Or.inl z)
  have pos : 0 < val.toInt := by
    have nonzero : val.toNat ≠ 0 := fun z => nz (BitVec.toNat_inj.mp z)
    rw [BitVec.toInt_eq_toNat_of_msb sign]; omega
  obtain ⟨_,row⟩ := readRow_of_valid next.endpoint.monitor si nr result (by omega) file pipe
  cases row with
  | marker _ _ noMark _ => simp [marked] at noMark
  | eof _ _ _ _ zero _ _ => omega
  | output read out drained _ _ =>
    exact ⟨keys, j, r, t, _, marker, coll.kept (output_read_outcome si nr result read out drained marked pos), marked, yes⟩

/-- A property of the recorded marker persists until the final output read of a drain. -/
theorem markedCollection_at_pipeRead {row : Row} {pred : ByteArray → Prop}
    (source : ReachedSource) (returns : CallReturns) (post : PostForkSilent)
    (outputPipe : ReadPipeAt true) (holds : RowHolds row)
    (plain : row.returns = []) (inside : covers (OutputWalk.live ++ OutputWalk.anchors) (row.live ++ row.anchors) = true)
    (forkInside : covers ForkOn.live (row.live ++ row.anchors) = true)
    (anchor : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
      (∃ p ∈ row.anchors, onSpan h (ThreadContext.capture s) p) → Engine.step P s (.run i) = .next u es →
      MarkedCollection pred (h ++ [⟨s,.run i,u,es⟩]))
    {h s w ctx} (inv : Invariant installed h s w) (here : Here s ctx)
    (on : ∃ p ∈ row.live, onSpan h ctx p) (ip : ctx.RIP = 0x4000ce) : MarkedCollection pred h := by
  have forkOn : RowHolds ForkOn := fun i => Row.holds_regs_src ForkOn ForkOn_closed (by simp [ForkOn]) rfl
    (by simp [ForkOn]) i (source i)
  let J (hh : List Edge) (_ : KernelState) (v : ThreadContext) :=
    (∃ p ∈ row.live ++ row.anchors, onSpan hh v p) → ReleasePC.reached v.RIP.toNat = true →
    MarkedCollection pred hh ∨ OutputExit v.RIP (v.get .rax) (fl v)
  have walk : ∀ v, Here s v → J h s v := by
    refine since_hist (r := row) plain (J := fun hh s => ∀ v, Here s v → J hh s v)
      inv (holds inv _ here on) ?_ ?_
    · rintro h0 s0 u0 i es w0 w1 ia selected anch run ib v hv _ _
      exact .inl (anchor ia selected anch run)
    · rintro pre ⟨s, d, u, es⟩ wa wb ia ib stay prev
      have step := reached_edge ib.reached (⟨s, d, u, es⟩ : Edge) (by simp)
      apply walk_edge (Φ := J) source ia ib _ _ _ prev
      · rintro i rfl sel old v hv onU _
        have reach := own_gate_before (by decide +kernel) ia sel step hv (on_covered inside onU)
        have onS := stay _ (here_capture sel) reach
        rcases old onS reach with ⟨keys, j, r, t, q, m, coll, marked, yes⟩ | bad
        · exact .inl ⟨keys, j, r, t, q, m, coll.peer (by simp [Edge.call]), marked, yes⟩
        · obtain ⟨su, next⟩ := outputExit_own source ia sel step (on_covered inside onS) bad
          cases here_selected su hv
          exact .inr (next (on_covered inside onU))
      · intro v shown _ _ quiet old _ reach
        rcases old (stay _ (.inl shown) reach) reach with ⟨keys, j, r, t, q, m, coll, marked, yes⟩ | bad
        · exact .inl ⟨keys, j, r, t, q, m, coll.peer quiet, marked, yes⟩
        · exact .inr bad
      · intro task entry found carries old v hv _ _
        obtain ⟨iss, ret, num⟩ := outputWalk_entry source ia found carries (fun v hv hr => on_covered inside (stay v hv hr))
        have reach : ReleasePC.reached (Pid1Prov.savedIssueContext entry).RIP.toNat = true := by rw [iss]; decide +kernel
        have onS := stay _ (.inr ⟨task, entry, found, carries, rfl⟩) reach
        have site := site_carried forkOn forkInside ia stay found carries reach
        obtain collected | bad := old onS reach
        · rcases carried_edge returns source ia step found carries v hv with ⟨rfl, pending⟩ |
            ⟨value, record, rfl, reported, parent, result⟩
          · obtain ⟨keys, j, r, t, q, m, coll, marked, yes⟩ := collected
            refine .inl ⟨keys, j, r, t, q, m, coll.pending ?_, marked, yes⟩
            intro c call pid
            exact ⟨post ia site step call pid coll.active, pending c call pid,
              Or.inl (by simp [(call_entry call pid found carries).1.trans num])⟩
          · exact outputWalk_return_of_readPipe post outputPipe ia ib step found carries site ret num
              collected reported parent result
        · exact (bad.not_issue iss).elim
  obtain ⟨p, listed, pos⟩ := on
  exact (walk ctx here ⟨p, List.mem_append_left _ listed, pos⟩ (by rw [ip]; decide +kernel)).resolve_right
    fun bad => bad.not_issue ip

/-- At every reported output EOF the session still collects for the marked active attempt.
A preceding EOF or fatal read would have left this collection without another read. -/
theorem collectingAtOutputEof_of_pipes (source : ReachedSource) (returns : CallReturns) (phase : KillPhase)
    (post : PostForkSilent) (waitSite : WaitSite) (markerPipe : ReadPipeAt false) (outputPipe : ReadPipeAt true) :
    CollectingAtOutputEof := by
  intro h w e c inv caller call pid nr _
  have machine : Receive.ReachedMachineInv := fun i => (source i).machine
  obtain ⟨ctx, here, row⟩ := call_site machine inv call pid
  have readPC : ∀ x ∈ Coverage.syscallRows, x.2 = 0 → x.1 = 0x4000ce := by decide +kernel
  have ip : ctx.RIP.toNat = 0x4000ce := readPC _ row nr
  have on : ∃ p ∈ OutputWalk.live, onSpan h ctx p := by
    rcases caller with a | b
    · exact ⟨sys0 0x403954, by simp [OutputWalk], by change 0x4000c0 ≤ ctx.RIP.toNat; rw [ip]; decide,
        by change ctx.RIP.toNat ≤ 0x4000d0; rw [ip]; decide, a⟩
    · exact ⟨sys0 0x405781, by simp [OutputWalk], by change 0x4000c0 ≤ ctx.RIP.toNat; rw [ip]; decide,
        by change ctx.RIP.toNat ≤ 0x4000d0; rw [ip]; decide, b⟩
  have holds : RowHolds OutputWalk := fun i => Row.holds_regs_src OutputWalk outputWalk_closed (by simp [OutputWalk])
    rfl (by simp [OutputWalk]) i (source i)
  have bx : RowHolds Bx := fun i => Row.holds_regs_src Bx Bx_closed (by simp [Bx]) rfl (by simp [Bx]) i (source i)
  have r15 : RowHolds R15 := fun i => Row.holds_regs_src R15 R15_closed (by simp [R15]) rfl (by simp [R15]) i (source i)
  obtain ⟨keys,j,r,t,q,mb,coll,marked,_⟩ := markedCollection_at_pipeRead (pred := fun _ => True)
    source returns post outputPipe holds rfl (by decide +kernel) (by decide +kernel) (by
      rintro h0 s0 w0 i u0 es ia selected ⟨p, mem, lo, hi, _⟩ run
      cases (List.mem_singleton.mp mem : p = Span.at 0x403902)
      obtain ⟨st, mb, mon, _⟩ := killW_at_of_readPipe source returns phase post waitSite markerPipe
        bx r15 ia selected (BitVec.toNat_inj.mp (Nat.le_antisymm hi lo))
      obtain ⟨keys, j, r, t, q, coll, _, marked, _⟩ := mon
      exact ⟨keys,j,r,t,q,mb,coll.peer (by simp [Edge.call]),marked,trivial⟩) inv here on (ip_of ip)
  exact ⟨keys,j,r,t,q,mb,coll,marked⟩

/-- The full collecting-child path reaches the join after an accepted output EOF. -/
theorem waitingAtChildJoin_of_pipes (source : ReachedSource) (returns : CallReturns) (phase : KillPhase)
    (post : PostForkSilent) (waitSite : WaitSite) (markerPipe : ReadPipeAt false) (outputPipe : ReadPipeAt true)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = 0x405cf0) :
    ∃ keys j r f, W keys j r f (monAt installed h) :=
  waitingAtJoin_of_pipeCollection source returns post outputPipe
    (collectingAtOutputEof_of_pipes source returns phase post waitSite markerPipe outputPipe) inv sel ip

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain

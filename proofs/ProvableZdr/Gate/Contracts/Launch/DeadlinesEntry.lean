import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepBody
import ProvableZdr.Gate.Contracts.Launch.DeadlinesCensusPremise
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.CallSetup.CallRows
import ProvableZdr.Gate.Contracts.CallSetup.DirectCallArrival
import ProvableZdr.Gate.LinuxLemmas.Fvpl
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # End-to-end entry cut and closure of `SiteEmission MachineInv .deadlines`

Proves the forward reachability invariant `PrepInv h s` over all invariant traces `(h, s)`:
every execution entering `ReleasePC.clock = 0x4036db` comes through `rbxEntryPCs` ->
`record_phase` (`0x400014..0x400020`) -> `gate_phase` (`0x4011a0..0x4012b3`) -> `PrepStage`
(`0x402bdf..0x4036d3`), and therefore satisfies `DeadlinesEntryCut h s`.

Composing `deadlines_entry_cut` with `deadlines_arrival_of_entry` (`DeadlinesForward.lean`) and
`deadlines_site_emission` (`DeadlineSiteCase.lean`) closes `SiteEmission MachineInv .deadlines`
relative only to the external PID-1 premises in `DeadlinesCensusPremise.lean`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CryptoBridge CallSetup

/-! ## Tracked PC sets and static release-image tables -/

def bodyTrackedPCs : List Nat :=
  0x4036db :: (prepPCs ++ rbxBodyPCs)

def allTrackedPCs : List Nat :=
  0x4036db :: (prepPCs ++ rbxPrePCs ++ rbxBodyPCs)

private theorem bodyTracked_not_childWindow :
    bodyTrackedPCs.all (fun pc => !decide (ChildWindow pc)) = true := by decide +kernel

private theorem syscallRet_not_tracked :
    CallSetup.syscallPCs.all (fun p => !allTrackedPCs.contains (BitVec.add p 2).toNat) = true := by
  decide

private theorem prepCall_in_bodyTracked :
    prepCallPCs.all (fun pc => bodyTrackedPCs.contains pc) = true := by decide +kernel

private theorem mem_allTracked_of_bodyTracked {pc : Nat} (h : pc ∈ bodyTrackedPCs) :
    pc ∈ allTrackedPCs := by
  simp only [bodyTrackedPCs, allTrackedPCs, List.mem_cons, List.mem_append] at h ⊢
  rcases h with rfl | h1 | h2
  · exact .inl rfl
  · exact .inr (.inl (.inl h1))
  · exact .inr (.inr h2)

private theorem rbxEntry_sub_rbxPre :
    rbxEntryPCs.all (fun pc => rbxPrePCs.contains pc) = true := by decide +kernel

private theorem no_crypto_ret_tracked :
    ReleasePC.cryptoCalls.all (fun r => !allTrackedPCs.contains r.2.2) = true := by decide +kernel

private theorem tracked_savedCont_only_prepCont :
    allTrackedPCs.all (fun pc =>
      !CallSetup.savedContinuation pc || prepContPCs.contains pc) = true := by decide +kernel

private theorem tracked_no_rep :
    allTrackedPCs.all (fun pc => !ReleasePC.repeatString.contains pc) = true := by decide +kernel

private theorem tracked_no_ind :
    allTrackedPCs.all (fun pc => !CallSetup.indirectTargets.contains pc) = true := by decide +kernel

private theorem tracked_no_ext_direct :
    allTrackedPCs.all (fun pc =>
      (CallSetup.gateDirectSources pc).all (fun src => allTrackedPCs.contains src)) = true := by
  decide +kernel

private theorem tracked_ext_prev_cases :
    allTrackedPCs.all (fun pc =>
      rbxEntryPCs.contains pc ||
      match CallSetup.previousStart pc with
      | none => true
      | some p =>
          allTrackedPCs.contains p ||
          ([0x40000f, 0x4012a8, 0x402bda, 0x4032c2, 0x4036a3] : List Nat).contains p) = true := by
  decide +kernel

private theorem tracked_lo : allTrackedPCs.all (fun pc => decide (0x400000 ≤ pc)) = true := by decide +kernel
private theorem tracked_hi : allTrackedPCs.all (fun pc => decide (pc < 0x407000)) = true := by decide +kernel

private theorem prepCont_call_source :
    prepContPCs.all (fun c =>
      ([3, 5, 6] : List Nat).all (fun n =>
        !(gateCallLength (c - n) == some n) || prepCallPCs.contains (c - n))) = true := by
  decide +kernel

private theorem gateCallLength_mem {pc n : Nat} (h : gateCallLength pc = some n) :
    n ∈ ([3, 5, 6] : List Nat) := by
  unfold gateCallLength at h
  cases hreach : ReleasePC.reached pc with
  | false => simp [hreach, guard, bind, Option.bind] at h
  | true =>
    simp only [hreach, guard, bind, Option.bind, pure, ite_true] at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h

private theorem not_mem_of_contains_false {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} {x : α} (h : l.contains x = false) : x ∉ l :=
  fun hin => Bool.false_ne_true (h.symm.trans (List.elem_iff.mpr hin))

private theorem contains_false_of_not_mem {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} {x : α} (h : x ∉ l) : l.contains x = false := by
  cases hc : l.contains x with
  | false => rfl
  | true => exact (h (List.elem_iff.mp hc)).elim

private theorem not_tracked_nat {x : BitVec 64} (n : Nat) (hx : x.toNat = n)
    (hn : allTrackedPCs.contains n = false) : x.toNat ∉ allTrackedPCs := by
  rw [hx]; exact not_mem_of_contains_false hn

/-! ## General helpers -/

private theorem noPrepFrames_of_not_prepCall {h : List Edge} {e : Edge}
    (nf : NoPrepFrames h) (notCall : Control.selected e.before → e.before.RIP.toNat ∉ prepCallPCs) :
    NoPrepFrames (h ++ [e]) := by
  classical
  intro f hf
  rw [callStack_snoc] at hf
  cases hsc : stackChange e with
  | keep => rw [hsc] at hf; exact nf f hf
  | retire => rw [hsc] at hf; cases hf
  | pop =>
    rw [hsc] at hf
    cases hcs : callStack h with
    | nil => rw [hcs] at hf; cases hf
    | cons top tail =>
      rw [hcs] at hf
      exact nf f (hcs ▸ List.mem_cons_of_mem top hf)
  | push pushed =>
    rw [hsc] at hf
    rcases List.mem_cons.mp hf with rfl | htail
    · cases hdec : e.decision <;> simp only [stackChange, hdec] at hsc
      all_goals try contradiction
      split at hsc <;> try contradiction
      rename_i hcond
      split at hsc <;> try contradiction
      split at hsc
      · rename_i n hlen
        cases hsc
        intro hc
        obtain ⟨row, _, atRow, _⟩ := gateCallSite_of_length hlen
        have hlt : e.before.RIP.toNat < 0x407000 := atRow ▸ row.control.2.1
        have hn : n ∈ ([3, 5, 6] : List Nat) := gateCallLength_mem hlen
        have hadd : (CallFrame.mk e n).continuation.toNat = e.before.RIP.toNat + n := by
          have hn6 : n ≤ 6 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
            omega
          let rip : BitVec 64 := e.before.RIP
          have hlt' : rip.toNat < 0x407000 := hlt
          change (rip + BitVec.ofNat 64 n).toNat = rip.toNat + n
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have hmod1 : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
          rw [hmod1]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hadd] at hc
        have hchk := List.all_eq_true.mp (List.all_eq_true.mp prepCont_call_source _ hc) n hn
        have hsub : e.before.RIP.toNat + n - n = e.before.RIP.toNat := Nat.add_sub_cancel _ _
        rw [hsub, hlen] at hchk
        simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at hchk
        exact notCall hcond.1 (List.elem_iff.mp hchk)
      · split at hsc <;> contradiction
    · exact nf f htail

private theorem noPrepFrames_of_push_check {h : List Edge} {e : Edge}
    (nf : NoPrepFrames h)
    (hpush : ∀ f, stackChange e = .push f → f.continuation.toNat ∉ prepContPCs) :
    NoPrepFrames (h ++ [e]) := by
  intro f hf
  rw [callStack_snoc] at hf
  cases hsc : stackChange e with
  | keep => rw [hsc] at hf; exact nf f hf
  | retire => rw [hsc] at hf; cases hf
  | pop =>
    rw [hsc] at hf
    cases hcs : callStack h with
    | nil => rw [hcs] at hf; cases hf
    | cons top tail => rw [hcs] at hf; exact nf f (hcs ▸ List.mem_cons_of_mem top hf)
  | push pushed =>
    rw [hsc] at hf
    rcases List.mem_cons.mp hf with rfl | htail
    · exact hpush f hsc
    · exact nf f htail

private theorem solo_of_selected_noChild {h s w} (inv : Invariant installed h s w)
    (hch : outstandingChild h = none) (sel : Control.selected s) : Solo pid1 s := by
  have dom : ProcessDomain s.external none := hch ▸ inv.endpoint.refined.lifetime.domain
  obtain ⟨t, ht, huser⟩ : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user := by
    cases hlook : s.external.task? pid1 with
    | none => have h2 := sel.2; rw [hlook] at h2; cases h2
    | some t =>
      have h2 := sel.2; rw [hlook] at h2
      cases hp : t.phase <;> simp [hp, Task.Phase.isUser] at h2
      exact ⟨t, rfl, hp⟩
  exact ⟨sel.1, ⟨t, ht, huser⟩, dom.onlyTask, dom.noExternalZombie inv.endpoint.pid1Process⟩

private theorem scrubContext_cases_prep {s : KernelState} {ctx : Machine.ThreadContext}
    (found : Control.scrubContext s = some ctx) :
    (Control.selected s ∧ ctx = Machine.ThreadContext.capture s) ∨
      ∃ task, s.external.task? pid1 = some task ∧ task.phase = .parked ctx := by
  cases lookup : s.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at found
  | some task =>
    cases phase : task.phase with
    | user =>
      by_cases current : s.external.current = some pid1
      · left
        have live := Control.activeContext (s := s) current (by simp [lookup, phase, Task.Phase.isUser])
        exact ⟨⟨current, by simp [lookup, phase, Task.Phase.isUser]⟩,
          (Option.some.inj (live.symm.trans found)).symm⟩
      · simp [Control.scrubContext, lookup, phase, current, guard, bind, Option.bind] at found
    | parked saved =>
      right
      have eq : saved = ctx := by
        simpa [Control.scrubContext, lookup, phase, bind, Option.bind, pure] using found
      exact ⟨task, rfl, eq ▸ phase⟩
    | _ => simp [Control.scrubContext, lookup, phase, bind, Option.bind] at found

private theorem scrubContext_of_parked {s : KernelState} {task : Task} {ctx : Machine.ThreadContext}
    (found : s.external.task? pid1 = some task) (ph : task.phase = .parked ctx) :
    Control.scrubContext s = some ctx := by
  simp [Control.scrubContext, found, ph, bind, Option.bind, pure]

private theorem scrubContext_eq_of_selected {s : KernelState} {ctx : Machine.ThreadContext}
    (sel : Control.selected s) (found : Control.scrubContext s = some ctx) :
    ctx = Machine.ThreadContext.capture s :=
  (Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans found)).symm

private theorem measured_entry_ret_not_tracked {entry : SyscallEntry}
    (m : Coverage.MeasuredEntry entry) :
    entry.returnPoint.rip.toNat ∉ allTrackedPCs := by
  obtain ⟨pc, hret, hregs, _, _⟩ := m
  rw [hret]
  have h := List.all_eq_true.mp syscallRet_not_tracked pc hregs.site
  rw [Bool.not_eq_true'] at h
  exact not_mem_of_contains_false h

private theorem ctxFrame_not_tracked {s u : KernelState} (mi : MachineInv s)
    (frame : Coverage.CtxFrame s u)
    (hprior : ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∉ allTrackedPCs) :
    ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP.toNat ∉ allTrackedPCs := by
  intro ctx hctx
  rcases scrubContext_cases_prep hctx with ⟨selU, rfl⟩ | ⟨newT, newFound, newPh⟩
  · obtain ⟨srcCtx, hsrc, hrip, _⟩ := frame.live selU
    change u.RIP.toNat ∉ allTrackedPCs
    rw [hrip]
    rcases hsrc with ⟨selS, rfl⟩ | ⟨oldT, oldFound, oldPh⟩ | ⟨oldT, entry, v, oldFound, carries, rfl⟩
    · exact hprior _ (Control.activeContext selS.1 selS.2)
    · exact hprior _ (scrubContext_of_parked oldFound oldPh)
    · exact measured_entry_ret_not_tracked (Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 oldT oldFound) carries)
  · obtain ⟨oldT, oldFound, kept | ⟨selS, hpark⟩⟩ := frame.task newT newFound
    · rw [newPh] at kept
      rcases kept with oldPh | ⟨entry, v, carries, rfl⟩
      · exact hprior _ (scrubContext_of_parked oldFound oldPh)
      · exact measured_entry_ret_not_tracked (Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 oldT oldFound) carries)
    · rw [newPh] at hpark
      cases hpark
      exact hprior _ (Control.activeContext selS.1 selS.2)

private theorem ctxFrame_not_bodyTracked {s u : KernelState} (mi : MachineInv s)
    (frame : Coverage.CtxFrame s u)
    (hprior : ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∉ bodyTrackedPCs) :
    ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP.toNat ∉ bodyTrackedPCs := by
  intro ctx hctx
  rcases scrubContext_cases_prep hctx with ⟨selU, rfl⟩ | ⟨newT, newFound, newPh⟩
  · obtain ⟨srcCtx, hsrc, hrip, _⟩ := frame.live selU
    change u.RIP.toNat ∉ bodyTrackedPCs
    rw [hrip]
    rcases hsrc with ⟨selS, rfl⟩ | ⟨oldT, oldFound, oldPh⟩ | ⟨oldT, entry, v, oldFound, carries, rfl⟩
    · exact hprior _ (Control.activeContext selS.1 selS.2)
    · exact hprior _ (scrubContext_of_parked oldFound oldPh)
    · exact fun hin => measured_entry_ret_not_tracked
        (Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 oldT oldFound) carries)
        (mem_allTracked_of_bodyTracked hin)
  · obtain ⟨oldT, oldFound, kept | ⟨selS, hpark⟩⟩ := frame.task newT newFound
    · rw [newPh] at kept
      rcases kept with oldPh | ⟨entry, v, carries, rfl⟩
      · exact hprior _ (scrubContext_of_parked oldFound oldPh)
      · exact fun hin => measured_entry_ret_not_tracked
          (Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 oldT oldFound) carries)
          (mem_allTracked_of_bodyTracked hin)
    · rw [newPh] at hpark
      cases hpark
      exact hprior _ (Control.activeContext selS.1 selS.2)

private theorem ctxFrame_of_network {s u : KernelState} {id event es}
    (step : Engine.step P s (.network id event) = .next u es) : Coverage.CtxFrame s u := by
  obtain ⟨sock, hsock, henab⟩ := EngineProjection.network_enabled_of_step step
  obtain ⟨rfl, _⟩ := EngineProjection.network_step hsock henab step
  have hnet : (EngineProjection.networkResult s.external id event).tasks = s.external.tasks ∧
      (EngineProjection.networkResult s.external id event).current = s.external.current := by
    apply LinuxLemmas.Fvpl.networkResult_preserves
      (P := fun k => k.tasks = s.external.tasks ∧ k.current = s.external.current) _ _ _ ⟨rfl, rfl⟩
    intro k sid next prior
    rw [LinuxLemmas.Fvpl.network_frame]
    exact prior
  exact Coverage.CtxFrame.of_same (by simp [KernelData.task?, hnet.1]) hnet.2 rfl

private theorem ext_jmp_not_tracked {h s i u es} (m : Control.MachineControl h s)
    (sel : Control.selected s)
    (hsrc : s.RIP.toNat ∈ ([0x40000f, 0x4012a8, 0x402bda, 0x4032c2, 0x4036a3] : List Nat))
    (step : Engine.step P s (.run i) = .next u es) :
    u.RIP.toNat ∉ allTrackedPCs := by
  have toBv (n : Nat) (hn : s.RIP.toNat = n) : s.RIP = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by
      have hlt : n < 2^64 := hn ▸ s.RIP.isLt
      rw [hn]; exact (Nat.mod_eq_of_lt hlt).symm)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsrc
  rcases hsrc with h0 | h0 | h0 | h0 | h0
  · obtain ⟨_, _, _, _, _, dest⟩ :=
      jmp32_exact_step 0x6f m sel (toBv _ h0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have urip : u.RIP = 0x400083 := dest.trans (by decide)
    exact not_tracked_nat 0x400083 (by rw [urip]; decide) (by decide +kernel)
  · obtain ⟨_, _, _, _, _, dest⟩ :=
      jmp32_exact_step 0x4530 m sel (toBv _ h0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have urip : u.RIP = 0x4057dd := dest.trans (by decide)
    exact not_tracked_nat 0x4057dd (by rw [urip]; decide) (by decide +kernel)
  · obtain ⟨_, _, _, _, _, dest⟩ :=
      jmp32_exact_step 0x2c05 m sel (toBv _ h0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have urip : u.RIP = 0x4057e4 := dest.trans (by decide)
    exact not_tracked_nat 0x4057e4 (by rw [urip]; decide) (by decide +kernel)
  · obtain ⟨_, _, _, _, _, dest⟩ :=
      jmp32_exact_step 0xfffff911 m sel (toBv _ h0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have urip : u.RIP = 0x402bd8 := dest.trans (by decide)
    exact not_tracked_nat 0x402bd8 (by rw [urip]; decide) (by decide +kernel)
  · obtain ⟨_, _, _, _, _, dest⟩ :=
      jmp32_exact_step 0x558 m sel (toBv _ h0) (by decide) (by decide) (by decide +kernel) (by decide +kernel) step
    have urip : u.RIP = 0x403c00 := dest.trans (by decide)
    exact not_tracked_nat 0x403c00 (by rw [urip]; decide) (by decide +kernel)

private theorem child_reap_ctx_not_tracked {h s d u es tid}
    (mi : MachineInv s) (frame : Coverage.CtxFrame s u)
    (hch : outstandingChild h = some tid)
    (hch' : outstandingChild (h ++ [⟨s, d, u, es⟩]) = none) :
    ∀ ctx, Control.scrubContext u = some ctx → ctx.RIP.toNat ∉ allTrackedPCs := by
  have hcall : ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1 := by
    rw [outstandingChild_snoc, hch] at hch'
    unfold childAfter at hch'
    cases hc : (Edge.mk s d u es).call with
    | none => rw [hc] at hch'; cases hch'
    | some c =>
      rw [hc] at hch'
      by_cases htid : c.tid = pid1
      · exact ⟨c, rfl, htid⟩
      · simp [htid] at hch'
  obtain ⟨c, hcallEq, htid⟩ := hcall
  have hnotScrub : Control.scrubContext s = none := by
    unfold Edge.call at hcallEq
    cases d with
    | reply answers =>
      simp only at hcallEq
      cases hcur : s.external.current with
      | none => simp [hcur] at hcallEq
      | some curTid =>
        simp only [hcur] at hcallEq
        cases hpend : s.external.pendingSyscall? curTid with
        | none => simp [hpend] at hcallEq
        | some ps =>
          simp only [hpend, bind, Option.bind, pure] at hcallEq
          have hcurPid : curTid = pid1 := by
            have := Option.some.inj hcallEq
            rw [← this] at htid; exact htid
          subst hcurPid
          have ht : s.external.task? pid1 = some ps.task := Option.get_mem ps.present
          have hph := Cleanup.phase_of_pending ps
          simp [Control.scrubContext, ht, hph, bind, Option.bind]
    | resume rtid answers =>
      simp only at hcallEq
      cases ht : s.external.task? rtid with
      | none => simp [ht] at hcallEq
      | some task =>
        cases hp : task.phase with
        | blocked entry wait =>
          simp only [ht, hp, bind, Option.bind, pure] at hcallEq
          have hrtid : rtid = pid1 := by
            have := Option.some.inj hcallEq
            rw [← this] at htid; exact htid
          subst hrtid
          simp [Control.scrubContext, ht, hp, bind, Option.bind]
        | _ => simp [ht, hp] at hcallEq
    | _ => simp at hcallEq
  exact ctxFrame_not_tracked mi frame (fun ctx h => by rw [hnotScrub] at h; cases h)

/-! ## Forward reachability invariant `PrepInv` -/

/-- Six-region forward invariant covering every reachable `(h, s)` up to `ReleasePC.clock = 0x4036db`. -/
inductive PrepInv (h : List Edge) (s : KernelState) : Prop where
  | withChild (tid : Tid) (hch : outstandingChild h = some tid) (nf : NoPrepFrames h)
      (noBody : ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∉ bodyTrackedPCs)
  | outside (hch : outstandingChild h = none) (nf : NoPrepFrames h)
      (out : ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∉ allTrackedPCs)
  | inRbxPre (hch : outstandingChild h = none) (solo : Solo pid1 s) (nf : NoPrepFrames h)
      (pre : RbxPreCond (Machine.ThreadContext.capture s))
  | inRbxBody (nf : NoPrepFrames h) (body : RbxBodyCond s)
  | inPrep (st : PrepStage h s)
  | atClockEntry (solo : Solo pid1 s) (nf : NoPrepFrames h)
      (rip : s.RIP = 0x4036db) (cut : DeadlinesEntryCut h s)

private theorem prepInv_boot {s w} (inv : Invariant installed [] s w) : PrepInv [] s := by
  have hreach := inv.reached
  generalize heq : ([] : List Edge) = h0 at hreach
  cases hreach with
  | boot ok loaded =>
    refine .outside rfl (fun f hf => by cases hf) ?_
    intro ctx hctx
    have hrip : ctx.RIP = 0x400000 :=
      Control.bootContext (GateContract.bootEntry ok loaded).1 (boot_pid1_process loaded).2 ctx hctx
    exact not_tracked_nat 0x400000 (by rw [hrip]; decide) (by decide +kernel)
  | snoc _ _ => simp at heq

private theorem prepInv_step
    (liveFramesOwn : Pid1LiveFramesOwn) (retAlignedOwn : Pid1RetAlignedOwn)
    (runCensus : Pid1RunCensus) (noNonRetToPrepCont : Pid1NoNonRetToPrepCont)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    {h s w d u w' es}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w') (mi' : MachineInv u)
    (step : Engine.step P s d = .next u es) (prior : PrepInv h s) :
    PrepInv (h ++ [⟨s, d, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have hFrameNonRun : ∀ (hnotSelRun : ∀ i, d = .run i → ¬ Control.selected s),
      Coverage.CtxFrame s u := by
    intro hnotSelRun
    cases d with
    | run i => exact Pid1Phase.run_other inv mi (hnotSelRun i rfl) step
    | schedule tid => exact Pid1Phase.schedule inv mi step
    | reply answers => exact replyFrame inv mi step
    | resume tid answers => exact resumeFrame inv mi step
    | network id event => exact ctxFrame_of_network step
    | externalPipeEnd _ => external_pipe_end
    | reapExternal pid => exact (Pid1Phase.reapExternal inv mi step).elim
    | trigger file answers => exact (Pid1Phase.trigger inv mi step).elim
  cases prior with
  | withChild tid hch nf noBody =>
    have nf' : NoPrepFrames (h ++ [⟨s, d, u, es⟩]) :=
      noPrepFrames_of_not_prepCall nf (fun sel hcall =>
        noBody _ (Control.activeContext sel.1 sel.2)
          (List.elem_iff.mp (List.all_eq_true.mp prepCall_in_bodyTracked _ hcall)))
    cases hch' : outstandingChild (h ++ [⟨s, d, u, es⟩]) with
    | some tid' =>
      refine .withChild tid' hch' nf' ?_
      intro ctx hctx
      rcases scrubContext_cases_prep hctx with ⟨selU, rfl⟩ | ⟨newT, newFound, newPh⟩
      · intro hin
        have hwin := inv'.endpoint.refined.lifetime.parent tid' hch' selU.1 selU.2
        have hnot := List.all_eq_true.mp bodyTracked_not_childWindow u.RIP.toNat hin
        simp [hwin] at hnot
      · by_cases hselRun : ∃ i, d = .run i ∧ Control.selected s
        · obtain ⟨i, rfl, selS⟩ := hselRun
          cases runCensus inv mi selS step with
          | ordinary row _ =>
            have htask : s.external.task? pid1 = some newT := row.task.symm.trans newFound
            have hsel := selS.2
            rw [htask] at hsel
            simp [newPh, Task.Phase.isUser] at hsel
          | syscall task entry found phase _ =>
            rw [found] at newFound; cases newFound; rw [phase] at newPh; cases newPh
        · have frame := hFrameNonRun (fun i heq hsel => hselRun ⟨i, heq, hsel⟩)
          exact ctxFrame_not_bodyTracked mi frame noBody ctx hctx
    | none =>
      have hnotSelRun : ∀ i, d = .run i → ¬ Control.selected s := by
        intro i rfl _
        rw [outstandingChild_snoc, hch] at hch'
        simp [childAfter, Edge.call] at hch'
      exact .outside hch' nf' (child_reap_ctx_not_tracked mi (hFrameNonRun hnotSelRun) hch hch')
  | outside hch nf out =>
    have nf' : NoPrepFrames (h ++ [⟨s, d, u, es⟩]) :=
      noPrepFrames_of_not_prepCall nf (fun sel hcall =>
        out _ (Control.activeContext sel.1 sel.2)
          (mem_allTracked_of_bodyTracked
            (List.elem_iff.mp (List.all_eq_true.mp prepCall_in_bodyTracked _ hcall))))
    by_cases hselRun : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, selS⟩ := hselRun
      have hch' : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none := by
        rw [outstandingChild_snoc, hch]; rfl
      cases runCensus inv mi selS step with
      | syscall task entry found phase _ =>
        refine .outside hch' nf' ?_
        intro ctx hctx
        simp [Control.scrubContext, found, phase, bind, Option.bind] at hctx
      | ordinary row next =>
        have selU : Control.selected u := ⟨row.current.trans selS.1, by rw [row.task]; exact selS.2⟩
        by_cases hin : u.RIP.toNat ∈ allTrackedPCs
        · by_cases hEnt : u.RIP.toNat ∈ rbxEntryPCs
          · exact .inRbxPre hch' (solo_of_selected_noChild inv' hch' selU) nf'
              ⟨List.elem_iff.mp (List.all_eq_true.mp rbxEntry_sub_rbxPre _ hEnt),
               fun hnot => (hnot hEnt).elim,
               fun h20 => by
                 have h20' : u.RIP.toNat = 0x400020 := congrArg BitVec.toNat h20
                 rw [h20'] at hEnt; exact ((by decide : ¬ 0x400020 ∈ rbxEntryPCs) hEnt).elim⟩
          · exfalso
            have hlo : 0x400000 ≤ u.RIP.toNat := of_decide_eq_true (List.all_eq_true.mp tracked_lo _ hin)
            have hhi : u.RIP.toNat < 0x407000 := of_decide_eq_true (List.all_eq_true.mp tracked_hi _ hin)
            have hsNot : s.RIP.toNat ∉ allTrackedPCs := out _ (Control.activeContext selS.1 selS.2)
            rcases next with hcry | hstat | hret
            · rcases live_gate_arrival hcry step ⟨_, Control.activeContext selU.1 selU.2, rfl⟩ hlo hhi with
                ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
              · simp [parentInstruction, selS.1, selS.2] at quiet
              · have hnc := List.all_eq_true.mp no_crypto_ret_tracked _ call.call
                rw [Bool.not_eq_true'] at hnc
                exact not_mem_of_contains_false hnc hin
            · by_cases hcry : Control.LiveCrypto h s
              · rcases live_gate_arrival hcry step ⟨_, Control.activeContext selU.1 selU.2, rfl⟩ hlo hhi with
                  ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
                · simp [parentInstruction, selS.1, selS.2] at quiet
                · have hnc := List.all_eq_true.mp no_crypto_ret_tracked _ call.call
                  rw [Bool.not_eq_true'] at hnc
                  exact not_mem_of_contains_false hnc hin
              · by_cases hret : RetSuccessor s
                · obtain ⟨f, tail, hcs, hsp⟩ := retAlignedOwn inv selS hret.1 hret.2.1 hret.2.2
                  have hmem : f ∈ callStack h := hcs ▸ List.mem_cons_self
                  have hsaved : SlotSaved s f := liveFramesOwn inv f hmem
                  have hrip := (gate_ret_step m selS hret.1 hret.2.1 hret.2.2 step).1.trans
                    (hsaved.stackTop_eq selS hsp)
                  have hsc := live_frame_continuation hmem
                  rw [← hrip] at hsc
                  have hcont := List.all_eq_true.mp tracked_savedCont_only_prepCont _ hin
                  rw [hsc] at hcont; simp at hcont
                  exact nf f hmem (hrip ▸ hcont)
                · rcases hstat with hadj | ⟨slo, shi, hrel⟩ | hrep | hind | hsav
                  · have hchk := List.all_eq_true.mp tracked_ext_prev_cases _ hin
                    have hEntF : rbxEntryPCs.contains u.RIP.toNat = false := contains_false_of_not_mem hEnt
                    rw [hEntF, Bool.false_or, hadj] at hchk
                    rcases Bool.or_eq_true _ _ |>.mp hchk with hsIn | hsJmp
                    · exact hsNot (List.elem_iff.mp hsIn)
                    · exact ext_jmp_not_tracked m selS (List.elem_iff.mp hsJmp) step hin
                  · have hdir := relative_source_listed slo shi hlo hhi hrel
                    have hall := List.all_eq_true.mp tracked_no_ext_direct _ hin
                    exact hsNot (List.elem_iff.mp (List.all_eq_true.mp hall _ hdir))
                  · have hnr := List.all_eq_true.mp tracked_no_rep _ hin
                    rw [Bool.not_eq_true'] at hnr
                    exact not_mem_of_contains_false hnr hrep
                  · have hni := List.all_eq_true.mp tracked_no_ind _ hin
                    rw [Bool.not_eq_true'] at hni
                    exact not_mem_of_contains_false hni hind
                  · have hcont := List.all_eq_true.mp tracked_savedCont_only_prepCont _ hin
                    rw [hsav] at hcont; simp at hcont
                    have hnotCall : s.RIP.toNat ∉ prepCallPCs := fun hc =>
                      hsNot (mem_allTracked_of_bodyTracked
                        (List.elem_iff.mp (List.all_eq_true.mp prepCall_in_bodyTracked _ hc)))
                    exact noNonRetToPrepCont inv mi selS step hnotCall hret hcry selU hcont
            · obtain ⟨f, tail, hcs, hsp⟩ := retAlignedOwn inv selS hret.1 hret.2.1 hret.2.2
              have hmem : f ∈ callStack h := hcs ▸ List.mem_cons_self
              have hsaved : SlotSaved s f := liveFramesOwn inv f hmem
              have hrip := (gate_ret_step m selS hret.1 hret.2.1 hret.2.2 step).1.trans
                (hsaved.stackTop_eq selS hsp)
              have hsc := live_frame_continuation hmem
              rw [← hrip] at hsc
              have hcont := List.all_eq_true.mp tracked_savedCont_only_prepCont _ hin
              rw [hsc] at hcont; simp at hcont
              exact nf f hmem (hrip ▸ hcont)
        · refine .outside hch' nf' ?_
          intro ctx hctx
          rw [scrubContext_eq_of_selected selU hctx]
          exact hin
    · have frame := hFrameNonRun (fun i heq hsel => hselRun ⟨i, heq, hsel⟩)
      have out' := ctxFrame_not_tracked mi frame out
      cases hch' : outstandingChild (h ++ [⟨s, d, u, es⟩]) with
      | none => exact .outside hch' nf' out'
      | some tid' =>
        exact .withChild tid' hch' nf' (fun ctx hctx hin =>
          out' ctx hctx (mem_allTracked_of_bodyTracked hin))
  | inRbxPre hch solo nf pre =>
    by_cases hrun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := hrun
      obtain ⟨selU, rfl, hpush, hnext⟩ := rbxPre_run_step inv inv' (selected_of_solo_prep solo) pre step
      have nf' : NoPrepFrames (h ++ [⟨s, .run i, u, []⟩]) := noPrepFrames_of_push_check nf hpush
      have hch' : outstandingChild (h ++ [⟨s, .run i, u, []⟩]) = none := by
        rw [outstandingChild_snoc, hch]; rfl
      rcases hnext with pre' | body'
      · exact .inRbxPre hch' (solo_of_selected_noChild inv' hch' selU) nf' pre'
      · exact .inRbxBody nf' body'
    · obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (fun i heq => hrun ⟨i, heq⟩) step
      have hch' : outstandingChild (h ++ [⟨s, d, u, es⟩]) = none := by
        rw [outstandingChild_snoc, hch]; simp [childAfter, nc]
      exact .inRbxPre hch' (solo_of_quietView qv solo) (nf.of_keep sc) (qv.view.cpu ▸ pre)
  | inRbxBody nf body =>
    cases d with
    | run i =>
      obtain ⟨su, sc, rfl, hnext⟩ := rbxBody_run_step inv body step
      have nf' := nf.of_keep sc
      rcases hnext with body' | ⟨urip, urbx, ursp⟩ | h11c0 | h12b9
      · exact .inRbxBody nf' body'
      · exact .inPrep (PrepStage.of_entry su nf' urip urbx ursp)
      · have hch' : outstandingChild (h ++ [⟨s, .run i, u, []⟩]) = none := by
          cases hch0 : outstandingChild h with
          | none => rw [outstandingChild_snoc, hch0]; rfl
          | some tid =>
            have hsel := selected_of_solo_prep body.solo
            have hwin := inv.endpoint.refined.lifetime.parent tid hch0 hsel.1 hsel.2
            have hin : s.RIP.toNat ∈ bodyTrackedPCs := by
              simp only [bodyTrackedPCs, List.mem_cons, List.mem_append]
              exact .inr (.inr body.inPCs)
            have hnot := List.all_eq_true.mp bodyTracked_not_childWindow _ hin
            simp [hwin] at hnot
        refine .outside hch' nf' ?_
        intro ctx hctx
        rw [scrubContext_eq_of_selected (selected_of_solo_prep su) hctx]
        change u.RIP.toNat ∉ allTrackedPCs
        exact not_tracked_nat 0x4011c0 (by rw [h11c0]; decide) (by decide +kernel)
      · have hch' : outstandingChild (h ++ [⟨s, .run i, u, []⟩]) = none := by
          cases hch0 : outstandingChild h with
          | none => rw [outstandingChild_snoc, hch0]; rfl
          | some tid =>
            have hsel := selected_of_solo_prep body.solo
            have hwin := inv.endpoint.refined.lifetime.parent tid hch0 hsel.1 hsel.2
            have hin : s.RIP.toNat ∈ bodyTrackedPCs := by
              simp only [bodyTrackedPCs, List.mem_cons, List.mem_append]
              exact .inr (.inr body.inPCs)
            have hnot := List.all_eq_true.mp bodyTracked_not_childWindow _ hin
            simp [hwin] at hnot
        refine .outside hch' nf' ?_
        intro ctx hctx
        rw [scrubContext_eq_of_selected (selected_of_solo_prep su) hctx]
        change u.RIP.toNat ∉ allTrackedPCs
        exact not_tracked_nat 0x4012b9 (by rw [h12b9]; decide) (by decide +kernel)
    | _ =>
      obtain ⟨qv, _, sc⟩ := nonrun_solo_silent_prep mi body.solo (by intro _ h; cases h) step
      exact .inRbxBody (nf.of_keep sc) (body.of_quietView qv)
  | inPrep st =>
    rcases prepStage_step inv mi inv' mi' st step with st' | ⟨nf', selU, hErr⟩ | ⟨su, nf', rip, cut⟩
    · exact .inPrep st'
    · have hnotTr : u.RIP.toNat ∉ allTrackedPCs := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hErr
        rcases hErr with h | h
        · exact not_tracked_nat 0x405df7 (by rw [h]; decide) (by decide +kernel)
        · exact not_tracked_nat 0x405e01 (by rw [h]; decide) (by decide +kernel)
      cases hch' : outstandingChild (h ++ [⟨s, d, u, es⟩]) with
      | none =>
        refine .outside hch' nf' ?_
        intro ctx hctx
        rw [scrubContext_eq_of_selected selU hctx]
        exact hnotTr
      | some tid' =>
        refine .withChild tid' hch' nf' ?_
        intro ctx hctx hin
        rw [scrubContext_eq_of_selected selU hctx] at hin
        exact hnotTr (mem_allTracked_of_bodyTracked hin)
    · exact .atClockEntry su nf' rip cut
  | atClockEntry solo nf rip cut =>
    by_cases hrun : ∃ i, d = .run i
    · obtain ⟨i, rfl⟩ := hrun
      have active := selected_of_solo_prep solo
      have direct : gateCallLength s.RIP.toNat = some 5 := by rw [rip]; decide +kernel
      obtain ⟨row, _, atPC, hlen⟩ := gateCallSite_of_length direct
      obtain ⟨_, _, _, tables, _⟩ := row.enter m active atPC step
      have su : Solo pid1 u := solo.of_tables tables
      have selU := selected_of_solo_prep su
      have targetEq : u.RIP = 0x400310 := by
        have got := (direct_call_target m active direct step
          (target := u.RIP) ⟨_, Control.activeContext selU.1 selU.2, rfl⟩).2.2
        rw [rip] at got
        have enc : relativeBranchAt (0x4036db : BitVec 64).toNat = some 0x400310 := by decide +kernel
        exact Option.some.inj (got.symm.trans enc)
      have nf' : NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) :=
        noPrepFrames_of_not_prepCall nf (fun _ hc => by rw [rip] at hc; exact (by decide : ¬ (0x4036db : BitVec 64).toNat ∈ prepCallPCs) hc)
      have hnotTr : u.RIP.toNat ∉ allTrackedPCs := not_tracked_nat 0x400310 (by rw [targetEq]; decide) (by decide +kernel)
      cases hch' : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) with
      | none =>
        refine .outside hch' nf' ?_
        intro ctx hctx
        rw [scrubContext_eq_of_selected selU hctx]
        exact hnotTr
      | some tid' =>
        refine .withChild tid' hch' nf' ?_
        intro ctx hctx hin
        rw [scrubContext_eq_of_selected selU hctx] at hin
        exact hnotTr (mem_allTracked_of_bodyTracked hin)
    · obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi solo (fun i heq => hrun ⟨i, heq⟩) step
      have hrip : u.RIP = 0x4036db := (congrArg (·.RIP) qv.view.cpu).trans rip
      have hrdi : u.regValue .rdi = 0x447bb0 := (congrArg (fun x => x.regValue .rdi) qv.view.cpu).trans cut.rdi
      have hstart : StartingPost (h ++ [⟨s, d, u, es⟩]) :=
        StartingPost.of_silent inv' nc qv.nsm cut.starting
      exact .atClockEntry (solo_of_quietView qv solo) (nf.of_keep sc) hrip
        ⟨hrdi, fun _ ht => noNotify_of_machineInv mi' ht, hstart⟩

/-- `PrepInv` holds on every invariant history `(h, s)`. -/
theorem prepInv_all
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (liveFramesOwn : Pid1LiveFramesOwn) (retAlignedOwn : Pid1RetAlignedOwn)
    (runCensus : Pid1RunCensus) (noNonRetToPrepCont : Pid1NoNonRetToPrepCont)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    {h s w} (inv : Invariant installed h s w) : PrepInv h s := by
  have hreach := inv.reached
  induction hreach generalizing w with
  | boot _ _ => exact prepInv_boot inv
  | @snoc pre s0 d u0 es _ step ih =>
    obtain ⟨w0, inv0⟩ := inv.prefix pre.length ⟨s0, d, u0, es⟩ (by simp)
    have inv0' : Invariant installed pre s0 w0 := by simpa using inv0
    exact prepInv_step liveFramesOwn retAlignedOwn runCensus noNonRetToPrepCont
      replyFrame resumeFrame inv0' (machine inv0') inv (machine inv) step (ih inv0')

/-- Every selected arrival at `ReleasePC.clock = 0x4036db` carries `DeadlinesEntryCut`. -/
theorem deadlines_entry_cut
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (liveFramesOwn : Pid1LiveFramesOwn) (retAlignedOwn : Pid1RetAlignedOwn)
    (runCensus : Pid1RunCensus) (noNonRetToPrepCont : Pid1NoNonRetToPrepCont)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame) :
    ∀ pre s v, Invariant installed pre s v → Control.selected s →
      s.RIP = 0x4036db → DeadlinesEntryCut pre s := by
  intro pre s v inv sel rip
  cases prepInv_all machine liveFramesOwn retAlignedOwn runCensus noNonRetToPrepCont
      replyFrame resumeFrame inv with
  | withChild _ _ _ noBody =>
    exact (noBody _ (Control.activeContext sel.1 sel.2)
      (by change s.RIP.toNat ∈ bodyTrackedPCs; rw [rip]; exact List.mem_cons_self)).elim
  | outside _ _ out =>
    exact (out _ (Control.activeContext sel.1 sel.2)
      (by change s.RIP.toNat ∈ allTrackedPCs; rw [rip]; exact List.mem_cons_self)).elim
  | inRbxPre _ _ _ preCond =>
    have h : s.RIP.toNat ∈ rbxPrePCs := preCond.1
    rw [rip] at h
    exact (not_mem_of_contains_false (by decide +kernel : rbxPrePCs.contains 0x4036db = false)
      (by simpa [show (0x4036db : BitVec 64).toNat = 0x4036db by decide] using h)).elim
  | inRbxBody _ body =>
    have h := body.inPCs; rw [rip] at h
    exact (not_mem_of_contains_false (by decide +kernel : rbxBodyPCs.contains 0x4036db = false)
      (by simpa [show (0x4036db : BitVec 64).toNat = 0x4036db by decide] using h)).elim
  | inPrep st =>
    exact (st.ne_clock sel rip).elim
  | atClockEntry _ _ _ cut => exact cut

end ProvableZdr.Gate.Proof.Launch

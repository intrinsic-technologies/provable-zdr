import ProvableZdr.Gate.Proof.Sub.PostForkRows.SampledSites
import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupCarry
import ProvableZdr.Gate.Proof.Sub.PostForkRows.ReadSites
import ProvableZdr.Gate.Proof.Pid1Prov.PrepCloseChannels
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSavedIssue

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open Contracts.Wire Kept CallSetup Census Census.Prov Pid1Prov Pid1OpenSites.Launch

abbrev AtPC (pc : Nat) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = pc → ActiveSetupPassed h

def Away (r : Row) : Prop :=
  ∀ z ∈ Coverage.syscallRows, z.2 ∈ [293,1,3] → (r.live ++ r.anchors).all (fun sp => !sp.has z.1) = true

instance (r : Row) : Decidable (Away r) := by unfold Away; infer_instance

/-- Retain the selected anchor, its measured step, and the values of the registers kept by the row. -/
theorem rowFromValues {r : Row} {h s w} {ctx : ThreadContext} (inv : Invariant installed h s w)
    (held : r.Holds h s) (seen : Here s ctx) (hit : ∃ p ∈ r.live, onSpan h ctx p)
    (away : Away r) (old : ∀ {pre e v i}, Invariant installed pre e.before v → Control.selected e.before →
      r.Anchored pre e → Engine.step P e.before (.run i) = .next e.after e.events →
      (∀ reg ∈ r.regs, ctx.get reg = e.after.regValue reg) → ActiveSetupPassed pre) : ActiveSetupPassed h := by
  obtain ⟨pre,e,v,tail,i,cut,prior,decision,sel,anchor,regs,_,stay,_⟩ := held ctx seen hit
  have step := Pid1FdSources.step_at inv cut
  rw [decision] at step
  rw [cut]
  apply carry (e :: tail) (old prior sel anchor step regs)
  intro y mem
  apply safe_of_other
  intro c call pid number
  exact row_no_number
    (r := r) (n := c.nr) inv cut ⟨i,decision⟩ stay (fun z m eq => away z m (eq ▸ number)) y mem c call pid rfl

/-- A row without setup syscalls carries the active flag from the selected anchor. -/
theorem rowFrom {r : Row} {h s w} {ctx : ThreadContext} (inv : Invariant installed h s w)
    (held : r.Holds h s) (seen : Here s ctx) (hit : ∃ p ∈ r.live, onSpan h ctx p)
    (away : Away r) (old : ∀ {pre e v}, Invariant installed pre e.before v → Control.selected e.before →
      r.Anchored pre e → ActiveSetupPassed pre) : ActiveSetupPassed h :=
  rowFromValues inv held seen hit away (fun prior on anchor _ _ => old prior on anchor)

theorem anchorPC {r : Row} {h e} {pc : Nat} (anc : r.anchors = [Span.at pc])
    (ret : r.returns = []) (a : r.Anchored h e) : e.before.RIP.toNat = pc := by
  rcases a with ⟨_,p,m,lo,hi,_⟩ | ⟨p,m,_⟩
  · rw [anc,List.mem_singleton] at m
    subst p
    exact Nat.le_antisymm hi lo
  · rw [ret] at m
    cases m

private def preReq : Row where
  anchors := [⟨0x400b5d, 0x400b5d, []⟩]
  live := [
    ⟨0x400b66, 0x400be6, []⟩, ⟨0x400bf1, 0x400c10, []⟩, ⟨0x400c1b, 0x400c23, []⟩,
    ⟨0x400c2e, 0x400c36, []⟩, ⟨0x400c41, 0x400c65, []⟩, ⟨0x400c6c, 0x400c74, []⟩,
    ⟨0x400c7b, 0x400c83, []⟩, ⟨0x400c8a, 0x400c92, []⟩, ⟨0x400c99, 0x400c9e, []⟩,
    ⟨0x400ca5, 0x400d21, []⟩, ⟨0x400e7a, 0x400e89, []⟩, ⟨0x4000c0, 0x4000d0, [0x400b79]⟩,
    ⟨0x4000c0, 0x4000d0, [0x400ceb]⟩]
private def toFirstPipe : Row where
  anchors := [⟨0x400eb5, 0x400eb5, []⟩]
  live := [
    ⟨0x400ebc, 0x400eca, []⟩, ⟨0x4011a0, 0x4011ba, [0x400020, 0x400eca]⟩, ⟨0x4012ad, 0x4012b3, [0x400020, 0x400eca]⟩,
    ⟨0x402bdf, 0x402c16, [0x400020, 0x400eca]⟩, ⟨0x400014, 0x400020, [0x400eca]⟩, ⟨0x4066d0, 0x406714, [0x402bfc, 0x400020, 0x400eca]⟩]

set_option maxRecDepth 100000 in
private theorem preReqClosed : preReq.closed = true := by kept_closed preReq
set_option maxRecDepth 100000 in
private theorem toFirstPipeClosed : toFirstPipe.closed = true := by kept_closed toFirstPipe

/-- At the record loop the receiving session has no active attempt. -/
theorem atRecord : AtPC 0x400b5d := by
  intro h s w inv on pc
  have stored := inv.endpoint.memory.record ⟨on.1,on.2,BitVec.eq_of_toNat_eq pc⟩
  have reading : Receiving (monAt installed h).session.phase := by
    generalize (monAt installed h).session.phase = ph at stored ⊢
    cases ph <;> first | constructor | exact False.elim stored
  intro i q act _
  rw [ReadParts.active_none_of_receiving reading] at act
  cases act

/-- The read loop can allocate the active record, but cannot mark its preparation as failed. -/
theorem atRequest : AtPC 0x400e89 := by
  intro h s w inv on pc
  apply rowFrom (r := preReq) inv (Row.holds_regs_src preReq preReqClosed (by simp [preReq]) rfl
    (by simp [preReq]) inv inv.sourceFacts) (.inl (Control.activeContext on.1 on.2))
    ⟨⟨0x400e7a,0x400e89,[]⟩,by decide,by change 0x400e7a ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400e89; rw [pc]; decide,List.nil_prefix⟩ (by decide +kernel)
  exact fun prior sel hit => atRecord prior sel (anchorPC (r := preReq) rfl rfl hit)

/-- A launch reached by accepting a request inherits that request's preparation status. -/
theorem atLaunch : AtPC 0x400eb5 := by
  intro h s w inv on pc
  have p := Pid1Entries.mainStackPremises
  obtain ⟨hK,_,_,_,_,_,_,_,_,_,mon,good⟩ :=
    Start.start_core_from ActiveSetupPassed (fun ia sel ip => atRequest ia sel (by rw [ip]; rfl))
      (requestWindowSite_of p.coverage (fun i => parts_of_inv i)) MTruncate.ReqEntry.launchReqEntryArrival
      (fun i => parts_of_inv i) p.coverage p.onlyStart p.replyFrame p.resumeFrame p.liveFrames p.retAligned
      p.visibleKept p.machine Crypto.aesGcmCertificate Crypto.LateCalls.gcmOpen inv on (BitVec.eq_of_toNat_eq pc)
  intro i q act record
  apply good i q
  · exact (congrArg Monitor.active mon).symm.trans act
  · exact (congrArg (fun m : Monitor => m.attempts[i]?) mon).symm.trans record

def callerCheck (ret pc : Nat) : Bool :=
  successors.all fun z => match z.2 with
    | .call _ cont => cont != ret || z.1 == pc
    | _ => true

theorem caller_of_ret {h s w f ret pc} (inv : Invariant installed h s w) (mem : f ∈ callStack h)
    (cont : f.continuation.toNat = ret) (chk : callerCheck ret pc = true) : f.edge.before.RIP.toNat = pc := by
  obtain ⟨_,_,flow⟩ := frame_flow inv mem
  obtain ⟨_,_,_,same⟩ := frame_fn inv mem
  have ck := List.all_eq_true.mp chk _ flow
  change (Sub.Pid1Stack.callPC f + f.length != ret || Sub.Pid1Stack.callPC f == pc) = true at ck
  simpa only [←same,cont,bne_self_eq_false,Bool.false_or,beq_iff_eq] using ck

/-- The first allocation belongs to the launch invocation of gate_phase. -/
theorem atFirstPipe : AtPC 0x402c16 := by
  intro h s w inv on pc
  have frames := ChildAssembly.PostFork.launch_frames (p := 0x402c16) inv
    ⟨_,Control.activeContext on.1 on.2,BitVec.eq_of_toNat_eq pc⟩ (by decide +kernel)
  have chain : [0x400020,0x400eca] <+: callSites h := by
    cases st : callStack h with
    | nil => simp [st] at frames
    | cons f rest =>
      cases rest with
      | nil => simp [st] at frames
      | cons g tail =>
        simp only [st,List.map_cons,List.cons_prefix_cons] at frames
        have t := caller_of_ret inv (f := f) (st ▸ List.mem_cons_self) frames.1.symm (pc := 0x400020) (by decide +kernel)
        have u := caller_of_ret inv (f := g) (st ▸ List.mem_cons_of_mem _ List.mem_cons_self) frames.2.1.symm
          (pc := 0x400eca) (by decide +kernel)
        simp [callSites,st,t,u]
  apply rowFrom (r := toFirstPipe) inv (Row.holds_regs_src toFirstPipe toFirstPipeClosed (by simp [toFirstPipe])
    rfl (by simp [toFirstPipe]) inv inv.sourceFacts) (.inl (Control.activeContext on.1 on.2))
    ⟨⟨0x402bdf,0x402c16,[0x400020,0x400eca]⟩,by decide,by change 0x402bdf ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x402c16; rw [pc]; decide,chain⟩ (by decide +kernel)
  exact fun prior sel hit => atLaunch prior sel (anchorPC (r := toFirstPipe) rfl rfl hit)

/-- When the error byte is clear, the source flag is the one belonging to the pending input close. -/
theorem clear_of_pending_close
    (pending : ∀ {h s w f input fd}, Invariant installed h s w → (callStack h).head? = some f →
      f.continuation = 0x40340e → Launch.PendingPipeClose input fd s → ActiveSetupPassed h) : ClearSetupAtRead := by
  intro h s w inv on pc _ clear
  obtain ⟨f,cont,pre,e,tail,ans,keys,i,q,q',input,fd,cut,top,_,_,pend,phase,atQ,_,_,now,atQ',_,flag,_,_⟩ :=
    closedInput_at_config_of_table inv inv.sourceFacts (preparationHistory_of_source inv inv.sourceFacts)
      ⟨_,Control.activeContext on.1 on.2,pc⟩ clear
  obtain ⟨_,before⟩ := Pid1FdSources.inv_at inv cut
  obtain ⟨_,active,_⟩ := Launch.monAt_starting_invariants before.endpoint.monitor phase
  obtain ⟨_,last,_⟩ := Launch.monAt_starting_invariants inv.endpoint.monitor now
  intro j x act row
  cases Option.some.inj (act.symm.trans last)
  cases Option.some.inj (row.symm.trans atQ')
  exact flag.trans (pending before top cont pend i q active atQ)

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup

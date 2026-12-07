import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelSlotHistory
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateHistoryPhase
import ProvableZdr.Gate.Contracts.Cleanup.OpenNsm
import ProvableZdr.Gate.Contracts.Reply.OpenEvents

/-! # Slot 2 before the LOAD open

The creating wrapper establishes the monitor phase at its entry. An earlier
successful create would have advanced it to WEIGHTS, and a truncating open
would have advanced it to cleanup. Neither belongs to this history.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.Kept Sub.Pid1OpenSites Census CallSetup

private def body : Row where
  anchors := [Span.at 0x4003b0]
  live := [⟨0x4003b7,0x4003c6,[]⟩]

private theorem closed : body.closed = true := by kept_closed body

private theorem create_start {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x4003c6) :
    ∃ pre e tail v, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧ SourceFacts pre e.before ∧
      Control.selected e.before ∧ e.before.RIP = 0x4003b0 ∧ pid1FdLedger h = pid1FdLedger pre := by
  have live : ∃ p ∈ body.live, onSpan h ctx p :=
    ⟨⟨0x4003b7,0x4003c6,[]⟩,by decide,by change 0x4003b7 ≤ ctx.RIP.toNat; omega,
      Nat.le_of_eq pc,List.nil_prefix⟩
  obtain ⟨pre,e,tail,v,_,cut,prior,old,on,_,⟨p,mem,lo,hi,_⟩,_,same,_⟩ :=
    ledgerRow_anchor closed (by decide +kernel) ⟨rfl,rfl,rfl,rfl⟩ inv src here live
  obtain rfl : p = Span.at 0x4003b0 := List.mem_singleton.mp mem
  exact ⟨pre,e,tail,v,cut,prior,old,on,BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo),same⟩

private theorem create_pc {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (ref : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber ref.entry.context = 2)
    (flags : (Engine.syscallArguments ref.entry.context).arg2 = 0x800c1) :
    (Pid1Prov.savedIssueContext ref.entry).RIP.toNat = 0x4003c6 := by
  have found := Option.get_mem ref.present
  have phase := Cleanup.phase_of_pending ref
  have mem := (complete_row src.machine found (.inl phase) 0).1
  rw [number] at mem
  have pcs := open_pcs mem
  have facts := Pid1Prov.savedTable_of_parent inv src.extra.transfers src.prefixMachine
    ⟨ref.task,found,.inl phase⟩ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at pcs
      rcases pcs with ip | ip | ip | ip <;> rw [ip] <;> decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pcs
  rcases pcs with ip | ip | ip | ip
  · have bad := (openArgs_at (p := 0x4070f2) (f := 0x80000) facts ip (by decide +kernel)).2
    rw [flags] at bad; contradiction
  · have bad := (openArgs_at (p := 0x4070fc) (f := 0x80002) facts ip (by decide +kernel)).2
    rw [flags] at bad; contradiction
  · exact ip
  · have bad := (openArgs_at (p := 0x4070ef) (f := 0x80201) facts ip (by decide +kernel)).2
    rw [flags] at bad; contradiction

/-- An exclusive creating open returning success leaves the LOAD family on its reply.
At a LOAD-family source there can be no such earlier edge. -/
theorem no_create_in_load {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (fam : Receive.Fam (monAt installed h).session.phase) {e} (mem : e ∈ h) {c n}
    (seen : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (flags : c.args.arg2 = 0x800c1) (result : c.result = some n) (ok : 0 ≤ n) : False := by
  obtain ⟨pre,tail,cut⟩ := List.append_of_mem mem
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  have step := step_at inv cut
  obtain ⟨t,d,u,es⟩ := e
  rcases Contracts.Attempt.call_cases seen with ⟨ans,decision,_⟩ | ⟨ans,decision⟩
  · change d = .reply ans at decision
    subst d
    have pending := Contracts.Attempt.call_reply rfl seen
    rw [pid] at pending
    obtain ⟨ref,_,number,args,_⟩ := pending
    have issue := create_pc prior old ref (BitVec.eq_of_toNat_eq (number.symm.trans nr))
      (args ▸ flags)
    obtain ⟨g,x,post,_,sp,before,_,sel,pc,_⟩ := create_start prior old (here_pending ref) issue
    obtain ⟨kw,keys,start⟩ := before.endpoint.memory.createOpen sel pc
    have family := (creating_prefix pre (_ :: tail) (cut ▸ fam)).1
    have ph := (creating_prefix g (x :: post) (sp ▸ family)).2 kw keys start
    rw [← sp] at ph
    obtain ⟨r,ran,done_⟩ := Files.pid1_dispatch prior.endpoint.pid1Process step seen pid
    rw [nr] at ran
    have empty : es = [] := Contracts.Reply.open_reply_events prior ran done_
    have silent := Cleanup.OpenLog.open_reply_nsm prior step seen pid nr
    let edge : Edge := ⟨t,.reply ans,u,es⟩
    have idle : (monAt installed pre).active = none := by
      cases active : (monAt installed pre).active with
      | none => rfl
      | some j =>
        obtain ⟨q,_,okPhase⟩ := (Contracts.Attempt.monitor_inv installed (history pre)).active j active
        change Contracts.Attempt.PhaseOk (monAt installed pre).session.phase q at okPhase
        rw [ph] at okPhase
        exact okPhase.elim
    have fields := Receive.create_reply_fields (m := installed) (h := pre) (e := edge)
      ph idle (prior.endpoint.memory.sendPending.creating ph)
      (by change es.filterMap _ = []; rw [empty]; rfl) (nsm_silent silent) seen pid nr flags result
    have after : Receive.Fam (monAt installed (pre ++ [edge])).session.phase :=
      (creating_prefix (pre ++ [edge]) tail (by simpa [edge,cut] using fam)).1
    have sess := fields.1
    change (monAt installed (pre ++ [edge])).session = _ at sess
    rw [sess] at after
    simp [ok,Receive.Fam] at after
  · change d = .resume c.tid ans at decision
    subst d
    obtain ⟨_,task,entry,wait,found,blocked,number,_⟩ := Contracts.Attempt.call_resume rfl seen
    rw [pid] at found
    exact (old.extra.stop.pid1_open_not_blocked found blocked) (number.symm.trans nr)

/-- No earlier open can account for a model-file occupant of descriptor 2. -/
theorem no_model_two_in_load {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (fam : Receive.Fam (monAt installed h).session.phase) {e} (mem : e ∈ h) (opened : ModelOpenTwo e) : False := by
  obtain ⟨c,seen,pid,nr,flags,value⟩ := opened
  simp only [List.mem_cons,List.not_mem_nil,or_false] at flags
  rcases flags with create | truncate
  · exact no_create_in_load inv src fam mem seen pid nr (BitVec.eq_of_toNat_eq create) value (by decide)
  · exact no_truncate_in_load inv.endpoint.monitor fam mem seen pid nr (BitVec.eq_of_toNat_eq truncate) value

/-- Descriptor 2 is free at the creating syscall, including on retries. -/
theorem create_slot_two_free_of_agreement (agree : SourceAgreement) {h s w ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (here : Here s ctx) (pc : ctx.RIP.toNat = 0x4003c6) :
    pid1FdLedger h 2 = none := by
  obtain ⟨g,e,tail,v,cut,prior,old,on,entry,same⟩ := create_start inv src here pc
  rw [same]
  have agrees := agree prior old
  obtain ⟨kw,keys,phase⟩ := prior.endpoint.memory.createOpen on entry
  have fam : Receive.Fam (monAt installed g).session.phase := phase ▸ trivial
  rcases old.machine.fds.1.2.2.1 with free | ⟨f,got,model | ⟨p,pipe⟩⟩
  · exact ledgerNone_of_descriptor agrees (Option.isNone_iff_eq_none.mp free)
  · obtain ⟨x,mem,opening⟩ := modelSlot_origin_of_agreement agree prior old got model
    exact (no_model_two_in_load prior old fam mem opening).elim
  · exact (noPipe_at_create_of_agreement agree prior old on entry 2 f p got pipe).elim

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen

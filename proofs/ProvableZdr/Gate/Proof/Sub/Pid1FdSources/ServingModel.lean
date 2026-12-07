import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadedClose
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseConsumption
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateSlotFree
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateReplyLedger
import ProvableZdr.Gate.Proof.Files.ModelObserve

/-! # Absence of the model writer once the monitor can serve requests -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs Files Census CallSetup Sub.Kept Sub.Pid1OpenSites

private theorem close_since (base tail : List Edge) (ok : (monAt installed (base ++ tail)).valid = true)
    (start : stage (monAt installed base).session ≠ .loaded)
    (last : stage (monAt installed (base ++ tail)).session = .loaded) : ∃ e ∈ tail, ModelClose e := by
  induction tail generalizing base with
  | nil => exact (start (by simpa using last)).elim
  | cons e tail ih =>
    have valid : (monAt installed ((base ++ [e]) ++ tail)).valid = true := by simpa using ok
    by_cases hit : stage (monAt installed (base ++ [e])).session = .loaded
    · exact ⟨e,List.mem_cons_self,(loaded_edge _ e (Launch.monAt_valid_prefix _ _ tail valid) hit).resolve_left start⟩
    · obtain ⟨x,mem,closed⟩ := ih _ valid hit (by simpa using last)
      exact ⟨x,List.mem_cons_of_mem _ mem,closed⟩

private theorem modelClose_reply {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (close : ModelClose ⟨s,d,u,es⟩) :
    ∃ ans call, d = .reply ans ∧ s.external.pendingSyscall? pid1 = some call ∧
      Engine.syscallNumber call.entry.context = 3 ∧
      ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = 2 := by
  obtain ⟨c,f,seen,pid,nr,file,kind,_⟩ := close
  rcases Contracts.Attempt.call_cases seen with ⟨ans,dec,_⟩ | ⟨ans,dec⟩
  · have pending := Contracts.Attempt.call_reply dec seen
    rw [pid] at pending
    obtain ⟨call,pending,number,args,_⟩ := pending
    change d = .reply ans at dec
    subst d
    change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = some f at file
    rw [pid,args] at file
    exact ⟨ans,call,rfl,pending,BitVec.eq_of_toNat_eq (number.symm.trans nr),
      (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateReplyLedger
        ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.model_index) src.machine.fds.1 file kind⟩
  · obtain ⟨_,task,entry,wait,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
    rw [pid] at found
    exact ((fdCallsAt inv src).notBlocked _ _ _ found blocked (by rw [← num,nr]; decide)).elim

private theorem not_loaded_create {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 2)
    (flags : (Engine.syscallArguments call.entry.context).arg2 = 0x800c1) :
    stage (monAt installed h).session ≠ .loaded := by
  let r := privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateSlotFree
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.body
  have ip := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateSlotFree
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.create_pc) inv src call nr flags
  have closed : r.closed = true := privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateSlotFree
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.closed
  have live : ∃ p ∈ r.live, onSpan h (Pid1Prov.savedIssueContext call.entry) p :=
    ⟨⟨0x4003b7,0x4003c6,[]⟩,by decide,by change 0x4003b7 ≤ (Pid1Prov.savedIssueContext call.entry).RIP.toNat; omega,
      by change (Pid1Prov.savedIssueContext call.entry).RIP.toNat ≤ 0x4003c6; omega,List.nil_prefix⟩
  obtain ⟨g,x,v,tail,i,cut,prior,dec,on,anch,_,_,stay,_⟩ :=
    Row.holds_of_regs r closed (by intro pc mem; cases mem) rfl (by intro p mem; cases mem) inv (parts_of_src src)
      (fun sp => parts_of_src (src_at src sp)) _ (here_pending call) live
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,never,_⟩
  · obtain rfl : p = Span.at 0x4003b0 := List.mem_singleton.mp mem
    have pc : x.before.RIP = 0x4003b0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    obtain ⟨_,_,phase⟩ := prior.endpoint.memory.createOpen on pc
    intro loaded
    obtain ⟨e,member,close⟩ := close_since g (x :: tail) (cut ▸ inv.endpoint.monitor)
      (by simp [stage,Contracts.Reply.cls,Stage.of,phase]) (cut ▸ loaded)
    rcases List.mem_cons.mp member with rfl | mem
    · obtain ⟨c,_,seen,_⟩ := close
      simp [Edge.call,dec] at seen
    · obtain ⟨pre,post,sp⟩ := List.append_of_mem mem
      have split : h = (g ++ x :: pre) ++ e :: post := by simp [cut,sp]
      obtain ⟨_,edgeInv⟩ := inv_at inv split
      obtain ⟨_,ref,_,pend,num,_⟩ := modelClose_reply edgeInv (src_at src split) close
      have row := (complete_row (src_at src split).machine (Option.get_mem ref.present)
        (.inl (Cleanup.phase_of_pending ref)) 0).1
      rw [num] at row
      have unique : ∀ y ∈ Coverage.syscallRows, y.2 = 3 → y.1 = 0x400232 := by decide +kernel
      have ip' : (Pid1Prov.savedIssueContext ref.entry).RIP.toNat = 0x400232 := unique _ row rfl
      obtain ⟨p,member,pos⟩ := stay pre e post sp _ (here_pending ref) (by rw [ip']; decide +kernel)
      have outside : (r.live ++ r.anchors).all (fun p => !p.has 0x400232) = true := by decide
      have hit := has_of_on pos
      change p.has (Pid1Prov.savedIssueContext ref.entry).RIP.toNat = true at hit
      rw [ip'] at hit
      have empty := List.all_eq_true.mp outside _ member
      simp [hit] at empty
  · cases never

/-- Once the model is loaded, descriptor 2 cannot still name inode 7. -/
theorem loaded_no_model_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (loaded : stage (monAt installed h).session = .loaded) :
    ¬ SlotModel (pid1FdLedger h) := by
  let X := fun h s => ∀ v, Invariant installed h s v → stage (monAt installed h).session = .loaded →
    ¬ SlotModel (pid1FdLedger h)
  refine SourceFacts.carried (X := X) ?_ ?_ inv src w inv loaded
  · intro _ _ _ _ _ _ never
    cases never
  · intro hist t v d u es prior old ih step v' after last held
    let e : Edge := ⟨t,d,u,es⟩
    rcases loaded_edge hist e after.endpoint.monitor last with first | close
    · rcases slotModel_step_of_agreement agree prior old step held with was | ⟨c,seen,pid,nr,flags,result⟩
      · exact ih v prior first was
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at flags
        rcases flags with create | truncate
        · rcases Contracts.Attempt.call_cases seen with ⟨_,dec,_⟩ | ⟨_,dec⟩
          · have pend := Contracts.Attempt.call_reply dec seen
            rw [pid] at pend
            obtain ⟨ref,pending,num,args,_⟩ := pend
            exact not_loaded_create prior old ref (BitVec.eq_of_toNat_eq (num.symm.trans nr))
              (args ▸ BitVec.eq_of_toNat_eq create) first
          · obtain ⟨_,_,_,_,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
            rw [pid] at found
            exact (fdCallsAt prior old).notBlocked _ _ _ found blocked (by rw [← num,nr]; decide)
        · rcases observe_truncate installed (monAt installed hist) e seen pid nr
              (BitVec.eq_of_toNat_eq truncate) result with bad | done
          · have ok : (observe installed (monAt installed hist) e).valid = true := by
              simpa [e,monAt,monitor,List.foldl_append] using after.endpoint.monitor
            rw [ok] at bad
            contradiction
          · have eq : (monAt installed (hist ++ [e])).session =
                (observe installed (monAt installed hist) e).session := by simp [monAt,monitor,List.foldl_append]
            rw [← eq,last] at done
            contradiction
    · obtain ⟨ans,call,rfl,pending,num,two⟩ := modelClose_reply prior old close
      obtain ⟨f,slot,_⟩ := held
      have free := close_consumed_of_agreement agree prior old step pending num
      rw [two,slot] at free
      contradiction

theorem loaded_no_model (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (loaded : stage (monAt installed h).session = .loaded) :
    ¬ SlotModel (pid1FdLedger h) :=
  loaded_no_model_of_agreement (agreesAt frame) inv src loaded

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen

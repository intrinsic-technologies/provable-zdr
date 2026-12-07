import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootCarried
import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootCloseStorage
import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootConnectStorage
import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReadStorage
import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootWriteStorage

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Boot

private theorem creations_pos {h e c} (action : Boot.SocketAction h e c) (transfer : c.nr ≠ 41) :
    0 < (socketHistory installed (history h)).creations := by
  cases action with
  | send _ _ _ _ _ _ _ _ _ first _ _ _ => rw [first]; decide
  | receive _ _ _ _ _ _ _ _ _ first _ _ _ _ => rw [first]; decide
  | close _ _ _ _ first _ _ _ => rw [first]; decide
  | acquire _ _ sock _ _ _ _ _ _ _ _ _ => exact (transfer sock).elim
  | connect second _ _ _ _ _ _ created _ _ => rw [created]; cases second <;> decide

/-- Socket storage after each boot call, using the source ledger row to choose
the transfer wrapper and the accepted decision to choose its kernel handler. -/
theorem socketStorage_of_parts {h s w d u es c} (inv : Invariant installed h s w)
    (parts : Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Kept.Parts pre x.before)
    (transfers : PriorTransfers h) (machines : ∀ x ∈ h, MachineInv x.before)
    (target : MachineInv u) (st : BootState h s) (site : siteAt h s = .boot)
    (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (action : Boot.SocketAction h ⟨s,d,u,es⟩ c) : SocketStorage h ⟨s,d,u,es⟩ := by
  by_cases acquire : c.nr = 41
  · exact acquireStorage inv parts.machine parts.stop site transfers machines step seen who acquire
  by_cases close : c.nr = 3
  · exact closeStorage inv parts.machine parts.stop site transfers machines step seen who close
  have nums := SocketAction.number action
  have remaining : c.nr = 0 ∨ c.nr = 1 ∨ c.nr = 42 := by
    simp only [socketNumbers,List.mem_cons,List.not_mem_nil,or_false] at nums
    omega
  have started := creations_pos action acquire
  obtain ⟨tasks,groups⟩ := socketDomains inv parts.machine site transfers machines step seen who nums
  suffices fields : TransferFields h ⟨s,d,u,es⟩ from
    ⟨fields.1,tasks,groups,fields.2.1,fields.2.2.1,fields.2.2.2⟩
  have carried {t entry} (notRun : ∀ i, d ≠ .run i) (found : s.external.task? pid1 = some t)
      (held : Coverage.Carries t.phase entry) (n : c.nr = (Engine.syscallNumber entry.context).toNat) :=
    socketCarried inv parts past transfers target st site step notRun found held (n ▸ nums)
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    have obs := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl seen
    rw [who] at obs
    obtain ⟨ref,pend,n,_,_⟩ := obs
    obtain ⟨_,found,ph⟩ := pendingSyscall_lookup ref
    have k := carried (fun _ eq => by cases eq) found (.inl ph) n
    have chains := transferChain k ((st.rows.2 ref.task found).2.1 ref.entry ph) started
    rcases remaining with rd | wr | con
    · exact readReplyFields ref k (chains.2.2 (n.symm.trans rd)) pend
    · exact writeReplyFields ref k (chains.2.1 (n.symm.trans wr)) pend
    · exact connectReplyFields ref k (chains.1 (n.symm.trans con)) (BitVec.eq_of_toNat_eq (n.symm.trans con)) pend
  · change d = .resume c.tid a at dec
    rw [who] at dec
    subst d
    obtain ⟨_,t,entry,wait,found,ph,n,_,_⟩ := Contracts.Attempt.call_resume (e := ⟨s,.resume pid1 a,u,es⟩) rfl seen
    have k := carried (fun _ eq => by cases eq) found (.inr (.inl ⟨wait,ph⟩)) n
    have chains := transferChain k ((st.rows.2 t found).2.2.1 entry wait ph) started
    rcases remaining with rd | wr | con
    · exact readResumeFields k (chains.2.2 (n.symm.trans rd)) ph
    · exact writeResumeFields k (chains.2.1 (n.symm.trans wr)) ph
    · exact connectResumeFields k (chains.1 (n.symm.trans con)) ph

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn

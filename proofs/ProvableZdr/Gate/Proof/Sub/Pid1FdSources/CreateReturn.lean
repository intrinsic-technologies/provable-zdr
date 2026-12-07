import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateReplyLedger
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotInv

/-! # PID 1's successful model-open return -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- At the creating wrapper's RET, a nonnegative RAX is descriptor 2.
The historical reply and the ledger still identify the installed file. -/
theorem create_return_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4003c8)
    (ok : 0 ≤ (s.regValue .rax).toInt) :
    s.regValue .rax = 2 ∧ (∃ f, pid1FdLedger h 2 = some f ∧ f.target = .file 7) ∧
      ∃ e ∈ h, ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧
        c.args.arg2 = 0x800c1 ∧ c.result = some 2 := by
  obtain ⟨g,e,tail,t,entry,v,cut,_,was,carries,cap,set,idle⟩ :=
    setter_return inv src on (by rw [pc]; decide +kernel)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  obtain ⟨_,_,afterSrc⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  obtain ⟨row,back⟩ := complete_row old.machine was carries v
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003c6 := by
    have add : (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat := by rw [← back, ← cap]; rfl
    rw [pc] at add
    change _ + 2 = 0x4003c8 at add
    omega
  rw [ip] at row
  have num := row_number row (m := 2) (by decide +kernel)
  have member : (Engine.syscallNumber entry.context).toNat ∈ [2,3,41,293] := by rw [num]; decide
  have step := step_at inv cut
  obtain ⟨tag,reply⟩ := fdReply_of_complete old.machine (fdCallsAt prior old) step was carries member set
  obtain ⟨a,dec,ref,pend⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.reply_at) reply
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup ref
  cases Option.some.inj (found.symm.trans was)
  have same : ref.entry = entry := by
    rcases carries with ph | ⟨wait,ph⟩ | ⟨code,ph⟩ <;> rw [phase] at ph
    · exact Task.Phase.syscall.inj ph
    · cases ph
    · cases ph
  subst entry
  have facts := Pid1Prov.savedTable_of_parent prior old.extra.transfers old.prefixMachine
    ⟨ref.task,found,.inl phase⟩ (by rw [ip]; decide +kernel)
  obtain ⟨_,fl⟩ := openArgs_at (p := 0x4070ef) (f := 0x800c1) facts ip (by decide +kernel)
  obtain ⟨k,hit,vals,_⟩ := cases_of_table facts
  rw [ip] at hit
  have registers : ∀ k ∈ casesAt 0x4003c6, exactValue .rdi 0x4070ef ∈ k.values ∧
      exactValue .rdx 0o444 ∈ k.values := by decide +kernel
  obtain ⟨path,mode⟩ := registers _ hit
  have ptr := exactValue_iff.mp (vals _ path)
  have md := exactValue_iff.mp (vals _ mode)
  have present : e ∈ h := cut ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨b,d,u,events⟩ := e
  dsimp only at dec
  subst d
  have cur : b.external.current = some pid1 := ref.selected
  change b.external.pendingSyscall? pid1 = some ref at pend
  obtain ⟨c,seen,pid,nr,args⟩ : ∃ c, (Edge.mk b (.reply a) u events).call = some c ∧
      c.tid = pid1 ∧ c.nr = 2 ∧ c.args = Engine.syscallArguments ref.entry.context := by
    simp [Edge.call,cur,pend,num]
  have res := Contracts.Attempt.call_reply rfl seen
  obtain ⟨_,_,_,_,value⟩ := res
  rw [pid,Sub.MTruncate.scrub_callValue set] at value
  have flags : c.args.arg2 = 0x800c1 := args ▸ BitVec.eq_of_toNat_eq fl
  obtain ⟨two,_,_,f,held,model⟩ := successful_create_slots_of_agreement agree prior old afterSrc.machine.fds.1
    (inv.edges _ present).files step seen pid nr (args ▸ BitVec.eq_of_toNat_eq ptr) flags
    (args ▸ BitVec.eq_of_toNat_eq md) value ok
  have eq := idle_ledger inv src cut idle (Control.activeContext on.1 on.2)
  rw [pid1FdLedger_snoc_call reply] at eq
  exact ⟨BitVec.toInt_inj.mp two,⟨f,eq ▸ held,model⟩,_,present,c,seen,pid,nr,flags,two ▸ value⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen

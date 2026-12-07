import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelSlotHistory
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseConsumption
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn

/-! # Model descriptor 2 in transit between a register and its session word -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

inductive TransferPoint where
  | created | interruptedTest | interruptedBranch | rangeTest | rangeBranch | store
  | truncated | firstTest | firstBranch | retryTest | retryBranch | move | truncateClose
  | stopTest | stopBranch | stopClose | weightsTest | weightsBranch | weightsClose
  | closeEntry | clearRdx | clearR10 | clearR8 | clearR9 | setNr | closeSys
  deriving DecidableEq

def TransferPoint.pc : TransferPoint → BitVec 64
  | .created => 0x4003c8 | .interruptedTest => 0x400fe1 | .interruptedBranch => 0x400fe5
  | .rangeTest => 0x400fe7 | .rangeBranch => 0x400fed | .store => 0x400ff3
  | .truncated => 0x4003e8 | .firstTest => 0x4008ce | .firstBranch => 0x4008d1
  | .retryTest => 0x400905 | .retryBranch => 0x400908 | .move => 0x4008d3 | .truncateClose => 0x4008d6
  | .stopTest => 0x4006f2 | .stopBranch => 0x4006f5 | .stopClose => 0x4006f7
  | .weightsTest => 0x4032a8 | .weightsBranch => 0x4032ab | .weightsClose => 0x4032ad
  | .closeEntry => 0x400220 | .clearRdx => 0x400222 | .clearR10 => 0x400224
  | .clearR8 => 0x400227 | .clearR9 => 0x40022a | .setNr => 0x40022d | .closeSys => 0x400232

def TransferPoint.reg : TransferPoint → Syntax.Reg
  | .created | .interruptedTest | .interruptedBranch | .rangeTest | .rangeBranch | .store
  | .truncated | .firstTest | .firstBranch | .retryTest | .retryBranch | .move => .rax
  | _ => .rdi

def TransferPoint.guard (p : TransferPoint) (ctx : ThreadContext) : Prop :=
  match p with
  | .interruptedBranch => (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = false
  | .rangeBranch => (StatusFlags.ofRFLAGS ctx.RFLAGS).CF = true
  | .firstBranch | .retryBranch | .stopBranch | .weightsBranch => (StatusFlags.ofRFLAGS ctx.RFLAGS).SF = false
  | _ => True

def InTransfer (ctx : ThreadContext) : Prop :=
  ∃ p : TransferPoint, ctx.RIP = p.pc ∧ ctx.get p.reg = 2 ∧ p.guard ctx

def ModelTransfer (s : KernelState) : Prop := ∀ ctx, Here s ctx → InTransfer ctx

private theorem callValue_shown {u : KernelState} {ctx} (showing : Control.scrubContext u = some ctx) :
    Contracts.Attempt.callValue u pid1 = some (ctx.get .rax) := by
  cases found : u.external.task? pid1 with
  | none => simp [Control.scrubContext,found,bind,Option.bind] at showing
  | some t =>
    cases ph : t.phase <;> simp [Control.scrubContext,found,ph,bind,Option.bind] at showing
    case user =>
      split at showing <;> simp_all [Contracts.Attempt.callValue,bind,Option.bind]
    case parked saved => simp_all [Contracts.Attempt.callValue,bind,Option.bind]

/-- A successful model open returning 2 starts at the measured RET with 2 in RAX. -/
theorem transfer_of_open_of_agreement (agree : SourceAgreement) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (new_ : ModelOpenTwo ⟨s,d,u,es⟩)
    {pair} (fd : fdReply ⟨s,d,u,es⟩ = some pair) : ModelTransfer u := by
  obtain ⟨⟨ans,rfl⟩,_,_,_,_,_,_,noCarry⟩ := fdReply_facts inv src.machine step fd
  obtain ⟨c,hit,pid,nr,model,result⟩ := new_
  have pending := Contracts.Attempt.call_reply rfl hit
  rw [pid] at pending
  obtain ⟨call,_,num,args,value⟩ := pending
  rw [args] at model
  have found := Option.get_mem call.present
  have phase := Cleanup.phase_of_pending call
  obtain ⟨ref,_,_,v,_,_,shown,_,_⟩ := fdReply_effect inv src.machine step fd (agree inv src)
  have eq := Task.Phase.syscall.inj ((Cleanup.phase_of_pending ref).symm.trans phase)
  obtain ⟨row,back⟩ := complete_row src.machine found (.inl phase) v
  rw [← num,nr] at row
  have ips := open_pcs row
  have cases_ := Pid1Prov.savedTable_of_parent inv src.extra.transfers src.prefixMachine
    ⟨call.task,found,.inl phase⟩ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at ips
                                     rcases ips with ip | ip | ip | ip <;> rw [ip] <;> decide +kernel)
  rintro ctx (visible | ⟨t,e,got,carries,_⟩)
  · have loc := shown ctx visible
    rw [eq] at loc
    have ip : ctx.RIP.toNat = (Pid1Prov.savedIssueContext call.entry).RIP.toNat + 2 := loc ▸ back
    rw [result,callValue_shown visible] at value
    have reg : ctx.get .rax = 2 := BitVec.eq_of_toInt_eq (Option.some.inj value).symm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ips
    rcases ips with a | a | a | a
    · rw [(openArgs_at (p := 0x4070f2) (f := 0x80000) cases_ a (by decide +kernel)).2] at model
      exact absurd model (by decide)
    · rw [(openArgs_at (p := 0x4070fc) (f := 0x80002) cases_ a (by decide +kernel)).2] at model
      exact absurd model (by decide)
    · exact ⟨.created,BitVec.eq_of_toNat_eq (by rw [ip,a]; decide),reg,trivial⟩
    · exact ⟨.truncated,BitVec.eq_of_toNat_eq (by rw [ip,a]; decide),reg,trivial⟩
  · exact (noCarry t e got carries).elim

/-- The only carried syscall in these short paths is the close of descriptor 2. -/
theorem transfer_carries {s : KernelState} (mi : MachineInv s) (old : ModelTransfer s)
    {t e} (found : s.external.task? pid1 = some t) (carries : Coverage.Carries t.phase e) :
    Engine.syscallNumber e.context = 3 ∧ ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = 2 := by
  obtain ⟨p,pc,reg,_⟩ := old _ (.inr ⟨t,e,found,carries,rfl⟩)
  have row := (complete_row mi found carries 0).1
  rw [pc] at row
  have only : p = .closeSys := by
    have onlyPc : p.pc.toNat ∈ Coverage.syscallRows.map Prod.fst → p = .closeSys := by
      cases p <;> decide +kernel
    exact onlyPc (List.mem_map.mpr ⟨_,row,rfl⟩)
  subst p
  change (Pid1Prov.savedIssueContext e).get .rdi = 2 at reg
  exact ⟨BitVec.eq_of_toNat_eq (row_number row (by decide +kernel)),
    by change (((Pid1Prov.savedIssueContext e).get .rdi).setWidth 32).toNat = 2; rw [reg]; rfl⟩

/-- A non-running step can leave the window only by completing the close,
in which case slot 2 is free. -/
theorem transfer_idle_of_agreement (agree : SourceAgreement) {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (old : ModelTransfer s) (step : Engine.step P s d = .next u es)
    (idle : ∀ i, d = .run i → ¬ Control.selected s) (held : SlotModel (pid1FdLedger (h ++ [⟨s,d,u,es⟩]))) :
    ModelTransfer u := by
  obtain ⟨transport,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step idle
  rintro ctx (showing | ⟨t,e,got,carry,rfl⟩)
  · rcases transport.visible ctx showing with same | ⟨t,e,v,found,carries,eq⟩
    · exact old _ (.inl same)
    · obtain ⟨nr,_⟩ := transfer_carries src.machine old found carries
      obtain ⟨pair,hit⟩ := fdReply_of_complete src.machine (fdCallsAt inv src) step found carries (by rw [nr]; decide) showing
      obtain ⟨⟨ans,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
      obtain ⟨_,_,call,pending⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
        ProvableZdr.Gate.Proof.Sub.Pid1FdSources.reply_at) hit
      obtain ⟨num,operand⟩ := transfer_carries src.machine old (Option.get_mem call.present) (.inl (Cleanup.phase_of_pending call))
      have free := close_consumed_of_agreement agree inv src step pending num
      obtain ⟨f,slot,_⟩ := held
      rw [operand,slot] at free
      contradiction
  · obtain ⟨t,found,carried⟩ := transport.carries t e got carry
    exact old _ (.inr ⟨t,e,found,carried,rfl⟩)

theorem transfer_idle (frame : Pid1FdsFrame) {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (old : ModelTransfer s) (step : Engine.step P s d = .next u es)
    (idle : ∀ i, d = .run i → ¬ Control.selected s) (held : SlotModel (pid1FdLedger (h ++ [⟨s,d,u,es⟩]))) :
    ModelTransfer u :=
  transfer_idle_of_agreement (agreesAt frame) inv src old step idle held

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen

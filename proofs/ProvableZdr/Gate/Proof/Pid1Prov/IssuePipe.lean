import ProvableZdr.Gate.Proof.Pid1Prov.IssueCases
import ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CryptoBridge CallSetup Census Census.Prov

/-- A live pipe-wrapper frame occurs before issue, while the kernel holds
that invocation, or after its reply at the wrapper RET. -/
inductive PipeFrameStage (h : List Edge) (s : KernelState) (f : CallFrame) : Prop where
  | before (w : Launch.Pipe2Which) (ret : f.continuation = w.retPC) (solo : Solo pid1 s)
      (state : Launch.Pipe2PreState w.fildes s) (slot : Launch.SlotWord s w.retPC) (monitor : w.priorMon h s)
  | pending (w : Launch.Pipe2Which) (ret : f.continuation = w.retPC) (call : Launch.PendingPipe2 w.fildes w.retPC s)
  | returned (solo : Solo pid1 s) (ret : s.RIP = 0x400117) (sp : s.regValue .rsp = 0x4479c8)
      (slot : Launch.SlotWord s f.continuation)

theorem pipeFrameStage_of_table {h s f} (prep : Launch.PrepInv h s)
    (head : (callStack h).head? = some f)
    (cont : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44]) : PipeFrameStage h s f := by
  have live : ¬ Launch.NoPrepFrames h := fun clean =>
    clean f (List.mem_of_head? head) ((by decide : ∀ n ∈ [0x402c1b,0x402c33,0x402c44], n ∈ Launch.prepContPCs) _ cont)
  have same {ret} (fr : Launch.HasPrepFrame h ret) : f.continuation = ret := by
    obtain ⟨g,_,stack,ip,_⟩ := fr
    rw [stack,List.head?_cons,Option.some.injEq] at head
    exact head ▸ ip
  have other {ret} (fr : Launch.HasPrepFrame h ret) (excluded : ret.toNat ∉ [0x402c1b,0x402c33,0x402c44]) : False :=
    excluded (same fr ▸ cont)
  cases prep with
  | withChild _ _ nf _ | outside _ nf _ | inRbxPre _ _ nf _ | inRbxBody nf _ | atClockEntry _ nf _ _ => exact (live nf).elim
  | inPrep stage =>
    cases stage with
    | pipes p =>
      cases p with
      | prePipe1 _ nf _ _ _ _ _ _ _ _ | postPipe _ _ nf _ _ _ _ => exact (live nf).elim
      | inMemset1 _ fr _ _ _ _ _ _ | inMemset2 _ fr _ _ _ _ _ _ => exact (other fr (by decide)).elim
      | inPipe2Pre w solo fr st slot mon => exact .before w (same fr) solo st slot mon
      | inPipe2Ret _ solo fr ret _ _ sp slot _ => exact .returned solo ret sp ((same fr).symm ▸ slot)
      | inPipe2Pending w fr pend _ => exact .pending w (same fr) pend
    | format st => cases st with | f1 st | f2 st => exact (live st.nf).elim
    | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact (live st.nf).elim
    | inWritePre _ fr _ | inWritePending fr _ | inWriteRet _ _ fr _ _ _ _ _ _ _ => exact (other fr (by decide)).elim
    | inClosePre _ fr _ | inClosePending fr _ | inCloseRet _ fr _ _ _ _ => exact (other fr (by decide)).elim

private theorem pipePrelude {h s f} (prep : Launch.PrepInv h s) (on : Control.selected s)
    (pc : s.RIP = 0x400115) (head : (callStack h).head? = some f)
    (cont : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44]) :
    ∃ w : Launch.Pipe2Which, f.continuation = w.retPC ∧ Solo pid1 s ∧ Launch.Pipe2PreState w.fildes s ∧
      Launch.SlotWord s w.retPC ∧ w.priorMon h s := by
  cases pipeFrameStage_of_table prep head cont with
  | before w ret solo st slot mon => exact ⟨w,ret,solo,st,slot,mon⟩
  | returned _ ret _ _ => rw [pc] at ret; contradiction
  | pending _ _ pend =>
    obtain ⟨c,_⟩ := pend.call
    have selected := on.2
    rw [show s.external.task? pid1 = some c.task from Option.get_mem c.present] at selected
    simp [Cleanup.phase_of_pending c,Task.Phase.isUser] at selected

/-- Identify this pipe2 invocation by the actual caller's return address, keeping its
allocation buffer, register state and any previously allocated input pipe together. -/
theorem pipeSetup_at_issue {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (pc : s.RIP = 0x400115)
    (prep : Launch.PrepInv h s) :
    ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat ∈ [0x402c16,0x402c2e,0x402c3f] ∧
      ∃ which : Launch.Pipe2Which, f.continuation = which.retPC ∧ Solo pid1 s ∧
        Launch.Pipe2PreState which.fildes s ∧ Launch.SlotWord s which.retPC ∧ which.priorMon h s := by
  let block := (0x400115,Wrappers.pre400115)
  obtain ⟨_,⟨f,head,len,site,_,_⟩,_⟩ := callerAtIssue (b := block) (by decide +kernel) (by decide)
    inv past machines on (by rw [pc]; rfl)
  have callers : gateDirectSources (wrapperEntryPC block).toNat = [0x402c16,0x402c2e,0x402c3f] := by decide +kernel
  rw [callers] at site
  have cont : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44] := by
    have place {n : Nat} (eq : f.edge.before.RIP.toNat = n) : f.edge.before.RIP = BitVec.ofNat 64 n := by simp [← eq]
    unfold CallFrame.continuation
    rw [len]
    rcases (by simpa using site : f.edge.before.RIP.toNat = 0x402c16 ∨ _ = 0x402c2e ∨ _ = 0x402c3f) with p | p | p <;>
      rw [place p] <;> decide
  exact ⟨f,head,site,pipePrelude prep on pc head cont⟩

/-- At the pipe2 issue, all eight bytes of its caller-selected output buffer are
disjoint from every live return slot and the saved R12 word. -/
theorem issueSourceInputs_pipe2 {h s w Q} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (archive : FrameArchive h)
    (on : Control.selected s) (pc : s.RIP = 0x400115) (prep : Launch.PrepInv h s)
    (cover : ProtectedByStack Q h) (k : KernelData) :
    HoldsAt gateTable h s (ThreadContext.capture s) ∧ CopyBounds Q k
      (Engine.syscallNumber (ThreadContext.capture s)).toNat (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f,head,site,which,_,_,args,_,_⟩ := pipeSetup_at_issue inv past machines on pc prep
  have sys : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x400115 : BitVec 64) ∈ syscallPCs)
  refine ⟨issueTable_of_parent inv past machines on sys (pc ▸ by decide),?_⟩
  have nr : (Engine.syscallNumber (ThreadContext.capture s)).toNat = 293 := by
    change ((s.regValue .rax).setWidth 32).toNat = _
    rw [args.rax pc]; decide
  rw [nr]
  constructor <;> intro tag <;> try contradiction
  intro j small
  obtain ⟨_,_,prior,_,_,sel⟩ := callerArchive inv past machines (List.mem_of_head? head)
  have sites : ∀ n ∈ [0x402c16,0x402c2e,0x402c3f], 0x4011b1 ≤ n ∧ n ≤ 0x4057e4 ∧
      FrameTable.frameOf n = .rel 0xfffffffffffff9d8 .phase := by decide +kernel
  obtain ⟨lo,hi,frame⟩ := sites _ site
  have sp := prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext sel.1 sel.2) (.inl ⟨lo,hi⟩)
  have slot : f.slot = 0x4479c8 := by
    change f.edge.before.regValue .rsp - 8 = _
    rw [show f.edge.before.regValue .rsp = 0x4479d0 from BitVec.toNat_inj.mp sp]; rfl
  obtain ⟨phase,record,boot,stack,ph,main,root⟩ :=
    phaseSlots_of_rows checkedRootRows checkedRootContinuations inv past archive head frame
  change ¬ Q ((s.regValue .rdi).toNat + j)
  rw [args.rdi]
  apply (privconst% ProvableZdr.Gate.Proof.Pid1Prov.IssueCases ProvableZdr.Gate.Proof.Pid1Prov.clearAtSlots)
    (bases := [0x4479c8,0x447ff8,0x44bf98,0x44bff8]) cover _ _ small
  · rw [stack]; simp only [List.map_cons,List.map_nil,slot,ph,main,root]; rfl
  · cases which <;> decide

end ProvableZdr.Gate.Proof.Pid1Prov

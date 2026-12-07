import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPairChoice
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource

/-! # The next descriptor pair at the input and output allocations -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots
open Spec Spec.Gate LinuxUser LinuxUser.Machine
open CryptoBridge CallSetup Census Sub.Kept Sub.Pid1OpenSites

/-- The live pipe frame identifies this pending call and retains the prior input pipe. -/
private theorem pending_preparation {h s f} (prep : Launch.PrepInv h s)
    (call : KernelData.PendingSyscall s.external pid1) (head : (callStack h).head? = some f)
    (cont : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44]) :
    ∃ which : Launch.Pipe2Which, f.continuation = which.retPC ∧
      Launch.PendingPipe2 which.fildes which.retPC s ∧ which.priorMon h s := by
  have live : ¬ Launch.NoPrepFrames h := fun clean =>
    clean f (List.mem_of_head? head)
      ((by decide : ∀ n ∈ [0x402c1b,0x402c33,0x402c44], n ∈ Launch.prepContPCs) _ cont)
  have top {ret} (fr : Launch.HasPrepFrame h ret) : f.continuation = ret := by
    obtain ⟨g,_,stack,ip,_⟩ := fr
    rw [stack,List.head?_cons,Option.some.injEq] at head
    exact head ▸ ip
  have other {ret} (fr : Launch.HasPrepFrame h ret)
      (excluded : ret.toNat ∉ [0x402c1b,0x402c33,0x402c44]) : False := excluded (top fr ▸ cont)
  have stopped : ¬ Solo pid1 s := by
    intro solo
    obtain ⟨t, found, user⟩ := solo.user
    cases Option.some.inj (found.symm.trans (Option.get_mem call.present))
    change call.task.phase = .user at user
    rw [Cleanup.phase_of_pending call] at user
    cases user
  cases prep with
  | withChild _ _ nf _ | outside _ nf _ | inRbxPre _ _ nf _ | inRbxBody nf _ | atClockEntry _ nf _ _ =>
    exact (live nf).elim
  | inPrep stage =>
    cases stage with
    | pipes p =>
      cases p with
      | inPipe2Pending which frame pending prior =>
        exact ⟨which, top frame, pending, prior⟩
      | prePipe1 solo | inMemset1 solo | inMemset2 solo | inPipe2Pre _ solo | inPipe2Ret _ solo
      | postPipe _ solo => exact (stopped solo).elim
    | format st => cases st with | f1 st | f2 st => exact (stopped st.solo).elim
    | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact (stopped st.solo).elim
    | inWritePre solo | inWriteRet _ solo | inClosePre solo | inCloseRet solo => exact (stopped solo).elim
    | inWritePending fr _ | inClosePending fr _ => exact (other fr (by decide)).elim

/-- The CALL instruction that supplies each allocation buffer. -/
def pipeCaller : Launch.Pipe2Which → Nat
  | .first => 0x402c16
  | .second => 0x402c2e
  | .third => 0x402c3f

theorem pending_allocation {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 293) :
    (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x400115 ∧
      ∃ which : Launch.Pipe2Which, [pipeCaller which] <+: callSites h ∧
        Launch.PendingPipe2 which.fildes which.retPC s ∧ which.priorMon h s := by
  obtain ⟨pc, f, head, callers, chain⟩ := pending_caller inv src call nr
  have lengths : ∀ n ∈ [0x402c16,0x402c2e,0x402c3f], gateCallLength n = some 5 := by decide +kernel
  have member := List.mem_of_head? head
  have len := Option.some.inj ((callStack_origin member).2.choose_spec.2.2.2.symm.trans (lengths _ callers))
  obtain ⟨_, _, _, ret⟩ := frame_fn inv member
  change f.continuation.toNat = f.edge.before.RIP.toNat + f.length at ret
  rw [len] at ret
  have candidates : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at callers ⊢
    omega
  obtain ⟨which, cont, pending, prior⟩ := pending_preparation (Pid1Prov.prepInv_of_source inv src) call head candidates
  rw [cont] at ret
  have address : f.edge.before.RIP.toNat = pipeCaller which := by
    cases which with
    | first =>
      change 0x402c1b = _ at ret
      change _ = 0x402c16
      omega
    | second =>
      change 0x402c33 = _ at ret
      change _ = 0x402c2e
      omega
    | third =>
      change 0x402c44 = _ at ret
      change _ = 0x402c3f
      omega
  exact ⟨pc,which,address ▸ chain,pending,prior⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots

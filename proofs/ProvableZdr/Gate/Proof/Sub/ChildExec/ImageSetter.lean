import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageQuiet

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

theorem pending_history {s tid xs} (svc : ChildService) (post : svc.region = .post)
    (call : KernelData.PendingSyscall s.external tid) (ip : call.entry.returnPoint.rip.toNat = svc.wrapper.sys + 2)
    (old : Positions s tid xs) : ∃ k, service k = svc ∧ Word s tid k ∧ Good tid xs k.val := by
  have saved : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have row := old _ saved
  change At s tid xs _ (place call.entry.returnPoint.rip.toNat) at row
  rw [ip,wrapper_ret_place _ post] at row
  obtain ⟨k,svc,word,good⟩ := row
  rw [ite_eq_right (by rintro ⟨_,h⟩; cases h)] at good
  exact ⟨k,svc,word,good⟩

theorem returned_history {s u tid xs r k} (svc : ChildService) (post : svc.region = .post)
    (kind : service k = svc) (word : Word s tid k) (ker : KernelPath s u tid)
    (shown : taskResume? u tid = some r) (pc : r.pc = svc.wrapper.sys + 2) (resumed : r.pending = false)
    (advance : After tid xs k r) : At u tid xs r (place r.pc) := by
  rw [pc,wrapper_ret_place _ post]
  exact ⟨k,kind,LimitWords.bytes_transfer (ker.reads _ shown) word,by rw [ite_eq_left ⟨pc,resumed⟩]; exact advance⟩

private def limitIndex : LimitCall → Index
  | .stack => 2 | .core => 3 | .nofile => 4 | .addressSpace => 5 | .data => 6

private def lowByte (v : Nat) := (leBytes 8 v)[0]'(by simp [leBytes])

/-- Each return continuation has a distinct low byte, so both proofs reading
the child's stack slot select the same prlimit64 call. -/
private theorem limit_index {s tid k} (c : LimitCall) (word : Word s tid k)
    (physical : taskBytes s tid 0x4479c8 (leBytes 8 c.ret)) : k = limitIndex c := by
  have eq : lowByte (callPc k + 5) = lowByte c.ret :=
    Option.some.inj ((word 0 (by simp [leBytes])).symm.trans (physical 0 (by simp [leBytes])))
  have unique (a : LimitCall) : ∀ i : Index, lowByte (callPc i + 5) = lowByte a.ret → i = limitIndex a := by
    cases a <;> decide +kernel
  exact unique c k eq

theorem mark_limit {s u tid p j xs k ans es raw} (frame : SetupFrame s tid p)
    (held : Holds rules tid p (.setup j) s) (rows : LimitWords.Rows s tid) (word : Word s tid k)
    (call : KernelData.PendingSyscall s.external tid) (ip : call.entry.returnPoint.rip.toNat = 0x400138)
    (seen : (Edge.mk s (.reply ans) u es).call = some ⟨tid,302,raw,some 0⟩)
    (old : Good tid xs k.val) : Good tid (xs ++ [⟨s,.reply ans,u,es⟩]) (k.val+1) := by
  have saved : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have inWrap : (entryView call.entry).pc ∈ ChildService.limit.wrapper.pcs := by change call.entry.returnPoint.rip.toNat ∈ _; rw [ip]; decide
  obtain ⟨c,bytes,at_⟩ := (rows _ saved).wrapper inWrap
  have caller := at_.caller saved
  have slot := (caller.arguments call ip).1
  have sp := (frame.path.stack _ saved).1
  change call.entry.context.get .rsp = setupSp call.entry.returnPoint.rip.toNat at sp
  rw [ip] at sp
  change call.entry.context.get .rsp = 0x4479c8 at sp
  rw [sp] at slot
  have eq := limit_index c word slot
  subst k
  have measured : Measured tid ⟨s,.reply ans,u,es⟩ (.limit c) :=
    ⟨⟨raw,seen⟩,LimitWords.site_of_caller c frame held caller bytes rfl seen⟩
  have extend := Seen.mark old measured
  cases c <;> exact extend

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory

import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedReadOutcome
import ProvableZdr.Gate.Proof.Sub.ReadParts.WireReadBytes
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolMonitor
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt
import ProvableZdr.Gate.Contracts.Reply.MonitorWindow

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem interrupted_session {h e c ch} (fd : SessionFd.call ch installed e c)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) (intr : c.result = some (-4))
    (quiet : e.events.filterMap installed.vsock.output = []) :
    (monAt installed (h ++ [e])).session = (monAt installed h).session := by
  obtain ⟨_,_,file,hit,_,peer⟩ := fd
  generalize ns : installed.nsm.observe e = pair
  obtain ⟨requests,responses⟩ := pair
  have none := Contracts.Reply.nsm_quiet call (nr ▸ (by decide : (0 : Nat) ≠ 16))
  rw [ns] at none
  change responses = [] at none
  subst responses
  simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (observe installed (monAt installed h) e).session = (monAt installed h).session
  cases requests <;> simp [observe,call,hit,peer,quiet,ns,pid,nr,intr,Id.run,bind,pure,forIn] <;>
    repeat' first | split | rfl

/-- Build the returned-read witness at the saved RET on the actual edge which finished
the read. The prefix copied before suspension and the new bytes are contiguous in the
post-completion address space. An interrupted read retains its original cursor. -/
theorem parked_returnedRead {h s w d u es task entry value} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (was : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) (measured : Coverage.MeasuredEntry entry)
    (step : Engine.step P s d = .next u es) (parked : ParkedWith u (entry.complete value))
    (site : siteAt h s = .readFrame) (pc : entry.returnPoint.rip.toNat = ReleasePC.readRet) :
    ReturnedRead installed (h ++ [⟨s,d,u,es⟩]) ((entry.complete value).installUser u) := by
  let e : Edge := ⟨s,d,u,es⟩
  let c : Call := ⟨pid1,(Engine.syscallNumber entry.context).toNat,Engine.syscallArguments entry.context,some value.toInt⟩
  have call : e.call = some c := parked_return_call inv src was carries step parked
  have pid : c.tid = pid1 := rfl
  have nr : c.nr = 0 := (wire_number_of_return measured).1 pc
  have result : c.result = some value.toInt := rfl
  have hist := Contracts.Wire.nonempty_at_wire_site inv (by rw [site]; decide)
  obtain ⟨pre,issued,part,base,copied,ch,origin,issuedAt,cur,fd,baseEq,ptr,len⟩ :=
    (inv.endpoint.refined.wire hist).reading d u es c site call pid nr
  have region := ReadParts.read_region baseEq origin issuedAt cur (fun split active addr =>
    Pid1Stack.rsp_at_headerRead (src.past split).1.2.pid1Frames.2.1 active addr)
  have bss := readBss_of_source inv src site step call pid nr
  have room := cur.remaining
  have anchor : ∃ a, (Control.gateByte u a).isSome = true := by
    obtain ⟨t,found⟩ := ReadParts.task_of_bytesAt cur.buffer
    refine ⟨0x408000,?_⟩
    rw [bss _ ⟨by decide,by decide⟩ (.inl (by have := region.low; omega))]
    exact inv.endpoint.refined.machine.images.gateBssReadable found (by decide) (by decide)
  have buffer : bytesAt u base copied := ReadParts.bytesAt_keep cur.buffer anchor
    (fun i hi => bss _ (region.bss i (by omega)) (.inl (by omega)))
  have outcome := readOutcome_of_source inv src site step call pid nr
  have origin' := origin.snoc e (fun _ ⟨i,run⟩ => (ReadParts.call_not_run call i run).elim)
    (fun _ _ => outcome.output) (fun impossible => nomatch impossible)
  refine ⟨⟨h,[],pre,issued,e,c,value.toInt,part,base,copied,ch,rfl,origin',issuedAt,call,pid,nr,result,
    congrArg BitVec.toInt (Contracts.Attempt.complete_rax entry value),fd,cur,ptr,len,?_,?_⟩⟩
  · intro pos
    obtain ⟨bs,copy,size,bound⟩ := (outcome.replyData (ReadParts.monitorReadyIndex inv)).copy _ result pos
    have second : bytesAt u (base + copied.size) bs := by
      unfold bytesAt
      rw [←ptr,size]
      simpa [returnedBytes,result,pid,show 0 ≤ value.toInt by omega,guard,e] using copy
    exact ⟨bs,copy,size,by omega,Receive.bytesAt_append buffer second⟩
  · intro intr
    have same := interrupted_session (h := h) fd call pid nr (intr ▸ result) outcome.output
    exact ⟨same ▸ cur.pending,cur.remaining,buffer,fun t n phase => same ▸ cur.header t n phase⟩

end ProvableZdr.Gate.Proof.Sub.ParkedPid1

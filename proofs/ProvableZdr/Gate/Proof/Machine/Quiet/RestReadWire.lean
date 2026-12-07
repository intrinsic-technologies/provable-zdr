import ProvableZdr.Gate.Proof.Machine.Quiet.RestCallWire
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameAt
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadEntryFacts
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedReadReturn

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.EmitCuts ReadParts

/-- The saved read cursor gives the physical copy range and the archived
read issue fixes the wait descriptor on retries. -/
theorem read_krel {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (site : siteAt h s = .readFrame) (nr : c.nr = 0) :
    KRel c.args.arg2.toNat c.args.arg3.toNat s.external u.external ∧ es = [] ∧
    ∀ (ch : SessionFd) task entry wait, ch.call installed ⟨s,d,u,es⟩ c → u.external.task? pid1 = some task →
      task.phase = .blocked entry wait →
      Engine.syscallArguments entry.context = c.args ∧ wait.references.head? = some ch.ofd := by
  obtain ⟨_,_,_,_,_,_,origin,atPC,cur,_,baseEq,ptr,len⟩ :=
    (inv.endpoint.refined.wire hist).reading d u es c site call pid nr
  have region := read_region baseEq origin atPC cur (fun split on ip =>
    Sub.Pid1Stack.rsp_at_headerRead (src.past split).1.2.pid1Frames.2.1 on ip)
  have room := cur.remaining
  exact readSite_krel_at inv src.machine site step call pid nr (by omega)
    (fun i hi => by rw [ptr,Nat.add_assoc]; exact region.bss _ (by omega))
    (fun found phase num => ((privconst% ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedReadOutcome
      ProvableZdr.Gate.Proof.Sub.ParkedPid1.checked_read_at) inv src site found phase num).scalar)

/-- Preserve the session wire when PID 1 reads at the frame reader. A blocked
read carries the original descriptor into the next resume. A completed read
records the actual bytes and preserves the previously copied prefix. -/
theorem wire_read {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (kpc : CurrentKernelPc s) (hist : h ≠ []) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (site : siteAt h s = .readFrame) (nr : c.nr = 0) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  let e : Edge := ⟨s,d,u,es⟩
  have after := CleanupReturn.callAfter (rets := [ReleasePC.readRet]) (fun {entry} measured num => by
    rw [read_return_pc measured (num.trans nr)]
    decide) kpc inv src.machine step call pid
  have pc (on : gateUser u) : u.RIP.toNat = ReleasePC.readRet := List.mem_singleton.mp (after.live on)
  have none : enterSite u = none := by
    by_cases on : gateUser u
    · apply Pid1Entries.enterSite_none_of_quiet
      rw [pc on]; decide
    · exact BootReturn.enterSite_none (.inl on)
  have owner : siteAt (h ++ [e]) u = .readFrame := by
    simpa [siteAt,List.foldl_append,e,none] using site
  have same : (monAt installed (h ++ [e])).session = (monAt installed h).session := by
    change (monAt installed (h ++ [⟨s,d,u,es⟩])).session = _
    rw [quiet.2.2.2.2]
  have old := inv.endpoint.refined.wire hist
  obtain ⟨pre,issued,p,base,copied,ch,origin,atPC,cur,fd,baseEq,ptr,len⟩ :=
    old.reading d u es c site call pid nr
  have region := read_region baseEq origin atPC cur (fun split on ip =>
    Sub.Pid1Stack.rsp_at_headerRead (src.past split).1.2.pid1Frames.2.1 on ip)
  have room := cur.remaining
  have bss := Sub.ParkedPid1.readBss_of_source inv src site step call pid nr
  have anchor : ∃ a, (Control.gateByte u a).isSome = true := by
    obtain ⟨t,found⟩ := task_of_bytesAt cur.buffer
    refine ⟨0x408000,?_⟩
    rw [bss _ ⟨by decide,by decide⟩ (.inl (by have := region.low; omega))]
    exact inv.endpoint.refined.machine.images.gateBssReadable found (by decide) (by decide)
  have buffer : bytesAt u base copied := bytesAt_keep cur.buffer anchor
    (fun i hi => bss _ (region.bss i (by omega)) (.inl (by omega)))
  have cursor : ReadCursor installed (h ++ [e]) u p base copied :=
    ⟨same ▸ cur.pending,room,buffer,fun t n eq => same ▸ cur.header t n eq⟩
  have extended := origin.snoc e (fun _ ⟨i,run⟩ => (call_not_run call i run).elim)
    (fun _ _ => quiet.1) (fun impossible => nomatch impossible)
  have notWrite : ¬(siteAt (h ++ [e]) u).writes := by rw [owner]; simp [Site.writes]
  constructor
  · intro header on mem
    rw [pc on] at mem
    exact (by cases header <;> decide : ¬ _) mem |>.elim
  · intro next v events z
    dsimp only
    intro _ rec one zero
    cases next with
    | reply a =>
      obtain ⟨_,_,chosen⟩ := Contracts.Attempt.call_cases rec |>.resolve_right (by rintro ⟨_,eq⟩; cases eq)
      exact (Successor.user_no_call (after.current (one ▸ chosen)) rec one).elim
    | resume tid a =>
      obtain ⟨who,t,en,wait,found,blocked,_,args,_⟩ := Contracts.Attempt.call_resume rfl rec
      have who1 : tid = pid1 := who.symm.trans one
      subst who1
      obtain ⟨rel,_,held⟩ := read_krel inv src hist step call pid site nr
      obtain ⟨eq,head,file,opened,sock,peer⟩ := blocked_session_of_krel rel
        (fun wait => held ch t en wait fd found) fd blocked
      refine ⟨pre,issued,p,base,copied,ch,extended,atPC,cursor,⟨?_,?_,file,?_,sock,peer⟩,baseEq,?_,?_⟩
      · rw [args,eq]; exact fd.1
      · simp [callFileId,found,Task.heldWait,blocked,head]
      · simpa [Edge.callFile,found,Task.heldWait,blocked,head] using opened
      · rw [args,eq]; exact ptr
      · rw [args,eq]; exact len
    | _ => cases rec
  · intro on mem; rw [pc on] at mem; exact ((by decide : ReleasePC.readRet ∉ ReleasePC.frameWrites) mem).elim
  · intro _ _ _ _ _ writes; exact (notWrite writes).elim
  · intro on _ mem; rw [pc on] at mem; exact ((by decide : ReleasePC.readRet ∉ ReleasePC.readWrapper) mem).elim
  · intro _ writes; exact (notWrite writes).elim
  · intro on _ _
    have value : c.result = (Contracts.Attempt.callValue u pid1).map BitVec.toInt := by
      rcases Contracts.Attempt.call_cases call with ⟨_,reply,_⟩ | ⟨_,resume⟩
      · obtain ⟨_,_,_,_,v⟩ := Contracts.Attempt.call_reply reply call
        exact pid ▸ v
      · obtain ⟨who,_,_,_,_,_,_,_,v⟩ := Contracts.Attempt.call_resume resume call
        rwa [← who,pid] at v
    obtain ⟨t,found,user⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.KernelPc
      ProvableZdr.Gate.Proof.KernelPc.selected_user) on
    have result : c.result = some (u.regValue .rax).toInt := by
      change c.result = some ((Machine.ThreadContext.capture u).get .rax).toInt
      simpa [Contracts.Attempt.callValue,found,user] using value
    refine ⟨⟨h,[],pre,issued,e,c,_,p,base,copied,ch,rfl,extended,atPC,call,pid,nr,result,rfl,
      fd,cur,ptr,len,?_,fun _ => cursor⟩⟩
    intro pos
    have outcome := Sub.ParkedPid1.readOutcome_of_source inv src site step call pid nr
    obtain ⟨bs,copy,size,bound⟩ := (outcome.replyData (monitorReadyIndex inv)).copy _ result pos
    have second : bytesAt u (base + copied.size) bs := by
      unfold bytesAt
      rw [← ptr,size]
      simpa [returnedBytes,result,pid,show 0 ≤ (u.regValue .rax).toInt by omega,guard,e] using copy
    exact ⟨bs,copy,size,by omega,Receive.bytesAt_append buffer second⟩
  · intro _ writes; exact (notWrite writes).elim
  · intro on lo _; rw [pc on] at lo; exact ((by decide : ¬ReleasePC.recordScrub ≤ ReleasePC.readRet) lo).elim
  · intro key _ loaded
    rw [quiet.2.2.2.2] at loaded
    obtain ⟨⟨pre0,z,post,raw,doc,split,seen,found,secret⟩,derived,size,scalar⟩ :=
      old.attested key (by rw [site]; decide) loaded
    refine ⟨⟨pre0,z,post ++ [e],raw,doc,by simp [split,e],seen,found,secret⟩,
      quiet.2.2.1 ▸ derived,size,?_⟩
    apply bytesAt_keep scalar anchor
    intro i hi
    apply bss _ ⟨by omega,by omega⟩
    rcases region.scalar with lo | hi <;> omega

end ProvableZdr.Gate.Proof.QuietRest

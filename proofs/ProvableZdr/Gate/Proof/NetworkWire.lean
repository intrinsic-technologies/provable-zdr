import ProvableZdr.Gate.Proof.NetworkPeer
import ProvableZdr.Gate.Proof.NetworkControl

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

theorem LastWireCall.network {h pre call s id ev u es api live} (old : LastWireCall h pre call api live) :
    LastWireCall (h ++ [⟨s,.network id ev,u,es⟩]) pre call api live := by
  apply old.snoc
  · rintro _ ⟨_,bad⟩; contradiction
  · intro _ bad; contradiction
  · intro _; rfl

theorem siteAt_network {h : List Edge} {s id ev u es}
    (view : engineSocketView u = engineSocketView s) :
    siteAt (h ++ [⟨s,.network id ev,u,es⟩]) u = siteAt h s := by
  have loc := congrArg enterSite (congrArg EngineSocketView.machine view)
  change enterSite u = enterSite s at loc
  simp only [siteAt,List.foldl_append,List.foldl_cons,List.foldl_nil,loc]
  cases enterSite s <;> rfl

theorem ReadCursor.network {m h s u p base bytes id ev es}
    (old : ReadCursor m h s p base bytes)
    (view : engineSocketView u = engineSocketView s)
    (obs : (monAt m (h ++ [⟨s,.network id ev,u,es⟩])).session = (monAt m h).session) :
    ReadCursor m (h ++ [⟨s,.network id ev,u,es⟩]) u p base bytes := by
  have buf := congrArg (fun k => bytesAt k base bytes) (congrArg EngineSocketView.machine view)
  change bytesAt u base bytes = bytesAt s base bytes at buf
  exact ⟨by rw [obs]; exact old.pending,old.remaining,buf.symm ▸ old.buffer,
    by rw [obs]; exact old.header⟩

theorem RecordMemory.network {s u rx phase ready next}
    (view : engineSocketView u = engineSocketView s) (old : RecordMemory s rx phase ready next) :
    RecordMemory u rx phase ready next := by
  have buf (addr bytes) := congrArg (fun k => bytesAt k addr bytes) (congrArg EngineSocketView.machine view)
  change ∀ addr bytes, bytesAt u addr bytes = bytesAt s addr bytes at buf
  cases phase <;> simpa only [RecordMemory,keysAt,buf] using old

theorem PreparedSend.network {h s u w ch f next b j id ev es}
    (old : PreparedSend installed h s w ch f next b j)
    (step : Engine.step P s (.network id ev) = .next u es)
    (empty : es = []) :
    PreparedSend installed (h ++ [⟨s,.network id ev,u,es⟩]) u w ch f next b j := by
  let e := Edge.mk s (.network id ev) u es
  have view := network_view step
  have same := congrArg EngineSocketView.machine view
  have project {α : Sort _} (g : KernelState → α) :=
    congrArg g same
  obtain ⟨rx,mon⟩ := network_observations (h := h) (network_silent step empty) empty
  have outs : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut,e,empty]
  have pc := project (·.RIP)
  change u.RIP = s.RIP at pc
  have regs (r) := project (fun k => k.regValue r)
  change ∀ r, u.regValue r = s.regValue r at regs
  have record := project (fun k => SendRecord k (rxAt installed h) f next w)
  change SendRecord u _ _ _ _ = SendRecord s _ _ _ _ at record
  refine ⟨by rw [mon]; exact old.phase,by rw [siteAt_network view]; exact old.owner,
    by rw [pc]; exact old.kindAtCall,by rw [mon]; exact old.fresh,old.fits,?_,
    by simp only [regs]; exact old.args,SessionFd.live_network old.fd step,?_,by rw [rx]; exact old.authorized,?_⟩
  · have eq := project (fun k => bytesAt k 0x5510e1 f.encode)
    exact eq.symm ▸ old.source
  · change (channels (vsockOut installed.vsock (history (h ++ [e])))).active.lookup _ = _
    rw [outs]; exact old.channel
  · rw [rx,record]; exact old.record

private theorem callFile_lookup (e : Edge) (c : Call) :
    e.callFile c = (callFileId e c).bind e.before.external.openFiles.openFiles.get? := by
  cases d : e.decision <;> simp [Edge.callFile,callFileId,d,descriptorId,descriptorFile?,Option.bind_assoc] <;> rfl

theorem SessionFd.call_network {s u id ev events d v es c ch}
    (step : Engine.step P s (.network id ev) = .next u events)
    (old : SessionFd.call ch installed ⟨s,d,v,es⟩ c) :
    SessionFd.call ch installed ⟨u,d,v,es⟩ c := by
  obtain ⟨fd,ofd,file,found,sock,peer⟩ := old
  have view := network_view step
  have ident := congrArg (fun k => callFileId ⟨k,d,v,es⟩ c) (congrArg EngineSocketView.machine view)
  change callFileId ⟨u,d,v,es⟩ c = callFileId ⟨s,d,v,es⟩ c at ident
  rw [callFile_lookup,ofd] at found
  have target : file.target = .socket ch.socket := by
    change (match file.target with | .socket i => some i | _ => none) = some ch.socket at sock
    cases t : file.target <;> simp_all
  refine ⟨fd,ident.trans ofd,file,?_,sock,network_peer step target peer⟩
  rw [callFile_lookup,ident,ofd]
  exact network_socket_file view target found

theorem network_call {s u : KernelState} (view : engineSocketView u = engineSocketView s)
    (d : Decision) (v : KernelState) (es : List Event) :
    (Edge.mk u d v es).call = (Edge.mk s d v es).call := by
  have mach := congrArg EngineSocketView.machine view
  have tasks (t) := congrArg (fun k : KernelState => k.external.task? t) mach
  change ∀ t, u.external.task? t = s.external.task? t at tasks
  have current := congrArg (fun k : KernelState => k.external.current) mach
  change u.external.current = s.external.current at current
  cases d <;> first | rfl | simp only [Edge.call,current,tasks]
  cases cur : s.external.current with
  | none => rfl
  | some t =>
    simp only [bind, Option.bind]
    by_cases present : (s.external.task? t).isSome = true
    · have present' := (tasks t).symm ▸ present
      let task := (s.external.task? t).get present
      have saved : (u.external.task? t).get present' = task := by simp [task,tasks]
      by_cases pending : task.phase.syscallEntry?.isSome = true
      all_goals simp [KernelData.pendingSyscall?,KernelData.taskAt?,present,present',current,cur,
        KernelData.TaskAt.task,KernelData.PendingSyscall.entry,KernelData.PendingSyscall.task,
        saved,pending,task,bind,Option.bind] at *
    · have absent : ¬ (u.external.task? t).isSome = true := by rwa [tasks]
      simp [KernelData.pendingSyscall?,KernelData.taskAt?,present,absent,bind,Option.bind]

theorem PendingSend.network {h s u id ev events w d v es c pre issued old ch f next b j}
    (step : Engine.step P s (.network id ev) = .next u events) (empty : events = [])
    (prior : PendingSend installed h ⟨s,d,v,es⟩ c w pre issued old ch f next b j) :
    PendingSend installed (h ++ [⟨s,.network id ev,u,events⟩]) ⟨u,d,v,es⟩ c w pre issued old ch f next b j := by
  let e := Edge.mk s (.network id ev) u events
  have view := network_view step
  have project {α : Sort _} (g : KernelState → α) := congrArg g (congrArg EngineSocketView.machine view)
  obtain ⟨rx,mon⟩ := network_observations (h := h) (network_silent step empty) empty
  have outs : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut,e,empty]
  have frames : framesAt installed (h ++ [e]) = framesAt installed h := by simp only [framesAt,sessionFrames,outs]
  have raw : rawAt installed (h ++ [e]) = rawAt installed h := by simp only [rawAt,outs]
  have tasks (t) := project (fun k => k.external.task? t)
  change ∀ t, u.external.task? t = s.external.task? t at tasks
  have record := project (fun k => SendRecord k (rxAt installed h) f next old)
  change SendRecord u _ _ _ _ = SendRecord s _ _ _ _ at record
  refine ⟨prior.origin.network,prior.pc,?_,prior.prepared,?_,prior.args,
    SessionFd.call_network step prior.fd,?_,?_,frames.trans prior.completeFrames,
    prior.oldBoundary,?_,?_,?_,?_,?_,?_⟩
  · exact (congrArg Site.output (siteAt_network view)).trans prior.owner
  · rw [mon]; exact prior.phase
  · change (channels (vsockOut installed.vsock (history (h ++ [e])))).active.lookup _ = _
    rw [outs]; exact prior.channel
  · have eq := project (fun k => bytesAt k 0x5510e1 f.encode)
    exact eq.symm ▸ prior.source
  · rw [raw,mon]; exact prior.prefixBytes
  · rw [mon]; exact prior.bounds
  · rw [mon]; exact prior.cursor
  · rw [mon]; exact prior.replyAttempt
  · have it := prior.iterator
    rw [mon]
    cases d <;> first | exact it | simpa only [tasks] using it
  · rw [rx,record]; exact prior.record

theorem ReturnedRead.network {h s u id ev es} (old : ReturnedRead installed h s)
    (step : Engine.step P s (.network id ev) = .next u es) (empty : es = []) :
    ReturnedRead installed (h ++ [⟨s,.network id ev,u,es⟩]) u := by
  let e := Edge.mk s (.network id ev) u es
  have view := network_view step
  have project {α : Sort _} (g : KernelState → α) := congrArg g (congrArg EngineSocketView.machine view)
  obtain ⟨_,mon⟩ := network_observations (h := h) (network_silent step empty) empty
  obtain ⟨pre,post,callPre,issued,finish,c,ret,p,base,copied,ch,hist,origin,pc,call,tid,nr,result,
    reg,fd,cur,ptr,len,positive,intr⟩ := old.completed
  refine ⟨pre,post ++ [e],callPre,issued,finish,c,ret,p,base,copied,ch,?_,origin.network,pc,call,
    tid,nr,result,?_,fd,cur,ptr,len,?_,?_⟩
  · simp [e,hist,List.append_assoc]
  · have eq := project (fun k => (k.regValue .rax).toInt)
    exact eq.trans reg
  · intro pos
    obtain ⟨bytes,read,size,fits,memory⟩ := positive pos
    have eq := project (fun k => bytesAt k base (copied ++ bytes))
    exact ⟨bytes,read,size,fits,eq.symm ▸ memory⟩
  · intro neg
    exact (intr neg).network view (by rw [mon])

theorem ReturnedSend.network {h s u id ev es w finish ret f next}
    (old : ReturnedSend installed h s w finish ret f next)
    (step : Engine.step P s (.network id ev) = .next u es) (empty : es = []) :
    ReturnedSend installed (h ++ [⟨s,.network id ev,u,es⟩]) u w finish ret f next := by
  let e := Edge.mk s (.network id ev) u es
  have view := network_view step
  have project {α : Sort _} (g : KernelState → α) := congrArg g (congrArg EngineSocketView.machine view)
  obtain ⟨rx,mon⟩ := network_observations (h := h) (network_silent step empty) empty
  have pc := project (·.RIP)
  change u.RIP = s.RIP at pc
  obtain ⟨pre,callPre,issued,post,oldCursor,atReturn,ch,b,j,c,hist,origin,call,tid,nr,result,pending,done⟩ := old.completed
  constructor
  · refine ⟨pre,callPre,issued,post ++ [e],oldCursor,atReturn,ch,b,j,c,by simp [e,hist,List.append_assoc],
      origin.network,call,tid,nr,result,pending,?_⟩
    intro ok
    obtain ⟨tail,ready,pos,phase,record⟩ := done ok
    refine ⟨tail,ready,pos,by rw [mon]; exact phase,?_⟩
    rw [rx,pc]
    by_cases committed : s.RIP.toNat = ReleasePC.repCommitted
    · simp only [committed,ite_true] at record ⊢
      exact RecordMemory.network view record
    · simp only [committed,ite_false] at record ⊢
      have eq := project (fun k => SendRecord k (rxAt installed h) f next oldCursor)
      exact eq.symm ▸ record
  · rw [pc]
    intro atRet
    exact (project (fun k => (k.regValue .rax).toInt)).trans (old.register atRet)
  · rw [pc]
    intro atCmp
    exact (project (fun k => (k.regValue .r15).toNat)).trans (old.docLength atCmp)
  · rw [pc]
    intro atJump
    exact (project (fun k => k.RFLAGS.getLsbD 6)).trans (old.checked atJump)
  · rw [pc]
    exact old.repPath

theorem WireRefinement.network {h s w u id ev es} (old : WireRefinement installed h s w)
    (step : Engine.step P s (.network id ev) = .next u es) (empty : es = []) :
    WireRefinement installed (h ++ [⟨s,.network id ev,u,es⟩]) u w := by
  let e := Edge.mk s (.network id ev) u es
  have view := network_view step
  have project {α : Sort _} (g : KernelState → α) := congrArg g (congrArg EngineSocketView.machine view)
  obtain ⟨rx,mon⟩ := network_observations (h := h) (network_silent step empty) empty
  have obs := congrArg Monitor.session mon
  have pc := project (·.RIP)
  change u.RIP = s.RIP at pc
  have regs (r) := project (fun k => k.regValue r)
  change ∀ r, u.regValue r = s.regValue r at regs
  have user := project gateUser
  change gateUser u = gateUser s at user
  have site := siteAt_network (h := h) (id := id) (ev := ev) (es := es) view
  constructor
  · intro header active atPC
    rw [pc] at atPC
    obtain ⟨p,base,bytes,ch,addr,cur,live,baseEq,loop,issued⟩ := old.readLoop header (user ▸ active) atPC
    exact ⟨p,base,bytes,ch,addr,cur.network view obs,SessionFd.live_network live step,
      by simpa only [regs] using baseEq,by cases p <;> simpa only [regs] using loop,
      by simpa only [regs,pc] using issued⟩
  · intro d v events c edge owner call tid nr
    obtain ⟨pre,issued,p,base,bytes,ch,origin,pc',cur,fd,baseEq,ptr,len⟩ :=
      old.reading d v events c (site ▸ owner) ((network_call view d v events).symm.trans call) tid nr
    exact ⟨pre,issued,p,base,bytes,ch,origin.network,pc',cur.network view obs,SessionFd.call_network step fd,baseEq,ptr,len⟩
  · intro active atPC
    obtain ⟨ch,f,next,b,j,send⟩ := old.prepared (user ▸ active) (pc ▸ atPC)
    exact ⟨ch,f,next,b,j,send.network step empty⟩
  · intro d v events c edge owner call tid nr
    obtain ⟨pre,issued,oldCursor,ch,f,next,b,j,pending⟩ :=
      old.sending d v events c (site ▸ owner) ((network_call view d v events).symm.trans call) tid nr
    exact ⟨pre,issued,oldCursor,ch,f,next,b,j,pending.network step empty⟩
  · exact (Control.network_wrappers old view (fun _ live => SessionFd.live_network live step) empty rx mon).1
  · exact (Control.network_wrappers old view (fun _ live => SessionFd.live_network live step) empty rx mon).2
  · intro active owner atPC
    exact (old.returnedRead (user ▸ active) (site ▸ owner) (pc ▸ atPC)).network step empty
  · intro active owner atPC
    obtain ⟨finish,ret,f,next,returned⟩ := old.returnedSend (user ▸ active) (site ▸ owner) (pc ▸ atPC)
    exact ⟨finish,ret,f,next,returned.network step empty⟩
  · intro active lo hi
    rw [rx,mon]
    exact RecordMemory.network view (old.record (user ▸ active) (pc ▸ lo) (pc ▸ hi))
  · intro key owner phase
    rw [mon] at phase
    obtain ⟨resp,derived,size,mem⟩ := old.attested key (site ▸ owner) phase
    obtain ⟨pre,edge,post,raw,doc,hist,seen,parsed,scalar⟩ := resp
    refine ⟨⟨pre,edge,post ++ [e],raw,doc,by simp [e,hist,List.append_assoc],seen,parsed,scalar⟩,
      by rw [rx]; exact derived,size,?_⟩
    have eq := project (fun k => bytesAt k 0x451040 key)
    exact eq.symm ▸ mem

end ProvableZdr.Gate.Proof

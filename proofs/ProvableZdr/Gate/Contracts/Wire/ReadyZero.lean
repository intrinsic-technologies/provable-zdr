import ProvableZdr.Gate.Contracts.Wire.NoPacketEffect
import ProvableZdr.Gate.Contracts.Wire.ReadyCreditReply

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

private theorem observe_wait {m : Model} {a : Monitor} {e : Edge} {c file id}
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1) (stalled : c.result = none)
    (fd : e.callFile c = some file) (target : file.target = .socket id)
    (sid : m.vsock.socketId file = some id) (peer : m.vsock.peer e.before file = some (3,5000))
    (empty : e.events = []) (silent : m.nsm.observe e = ([],[])) :
    observe m a e = a := by
  have ops : e.events.filterMap m.vsock.output = [] := by rw [empty]; rfl
  simp [observe,call,pid,write,stalled,fd,target,sid,peer,ops,silent,Id.run,bind,pure,forIn]

set_option maxHeartbeats 500000 in
/-- Waiting without credit preserves the reservation and the exact number of
bytes already accepted, including a wait after a positive prefix. -/
theorem ready_stalled_effect {h e c w pre issued old ch f next b i}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b i)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1)
    (empty : e.events = []) (cut : CreditBlock e.after c ch f (monAt installed h).sentBytes)
    (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (kernel : PacketKernelUpdate e.before e.after) :
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  have oldMachine := credit_block_machine inv kernel cut
  have frame := packet_kernel_facts inv.endpoint kernel
  have silent := nsm_silent (e := e) frame.nsm
  obtain ⟨task,ent,it,found,ph,nr,arguments,held,completed,total,buffers⟩ := cut.held
  obtain ⟨actor,stalled⟩ := blocked_packet_call call pid found ph
  obtain ⟨file,fd,sid,peer⟩ := p.fd.2.2
  have target : file.target = .socket ch.socket := by
    cases ft : file.target <;> simp [installed,vsockAPI,ft] at sid
    rw [sid]
  have mon : monAt installed (h ++ [e]) = {monAt installed h with pos := (monAt installed h).pos+1} := by
    simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change {observe installed (monAt installed h) e with pos := (monAt installed h).pos+1} = _
    rw [observe_wait call pid write stalled fd target sid peer empty silent]; rfl
  have input : rxAt installed (h ++ [e]) = rxAt installed h := by
    simp [rxAt,received,List.filterMap_append,call,write,actor,empty,silent,bind,Option.bind,guard,failure,Alternative.failure]
  have obs : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut,empty]
  have raw : rawAt installed (h ++ [e]) = rawAt installed h := congrArg (fun out => (channels out).session) obs
  have parse : framesAt installed (h ++ [e]) = framesAt installed h := congrArg records raw
  have inactive : ¬gateUser e.after := fun a => cut.away a.1
  have site : siteAt (h ++ [e]) e.after = siteAt h e.before := by simp [siteAt,List.foldl_append,enterSite,cut.away]
  have wire : WireRefinement installed (h ++ [e]) e.after w := by
    constructor
    · exact fun _ a => (inactive a).elim
    · intro d u es other z _ lookup parent read
      have observed := (cut.resume lookup parent).2.2
      omega
    · exact fun a => (inactive a).elim
    · intro d u es other z _ lookup parent _
      obtain ⟨⟨answers,rfl⟩,args,_⟩ := cut.resume lookup parent
      obtain ⟨file,after,sid,remote⟩ := cut.peer
      refine ⟨pre,issued,old,ch,f,next,b,i,send_return_origin p entry,p.pc,site ▸ p.owner,p.prepared,
        ?_,args ▸ p.args,?_,?_,?_,parse.trans p.completeFrames,p.oldBoundary,?_,?_,?_,?_,?_,?_⟩
      · simpa only [mon] using p.phase
      · refine ⟨args ▸ p.fd.1,?_,file,?_,sid,remote⟩
        · simp [z,callFileId,found,Task.heldWait,ph,Wait.references,SocketWait.references,held,bind,Option.bind]
        · simpa [z,Edge.callFile,found,Task.heldWait,ph,Wait.references,SocketWait.references,held,bind,Option.bind] using after
      · simpa only [obs] using p.channel
      · change bytesAt e.after _ _
        simpa only [bytesAt,frame.memory] using p.source
      · rw [raw,mon]; exact p.prefixBytes
      · simpa only [mon] using p.bounds
      · simpa only [mon] using p.cursor
      · simpa only [mon] using p.replyAttempt
      · exact ⟨task,ent,it,found,ph,held,(by simpa only [mon] using completed),total,buffers⟩
      · rw [input]; exact send_record_memory_frame frame.memory p.record
    · exact fun a => (inactive a).elim
    · exact fun a => (inactive a).elim
    · exact fun a => (inactive a).elim
    · exact fun a => (inactive a).elim
    · exact fun a => (inactive a).elim
    · intro key here loaded
      have nonempty : h ≠ [] := by obtain ⟨_,hist,_⟩ := p.origin; rw [hist]; simp
      have past := (inv.endpoint.refined.wire nonempty).attested key (site ▸ here) (by simpa only [mon] using loaded)
      obtain ⟨prior,z,later,raw,doc,hist,seen,fetched,secret⟩ := past.atResponse
      exact ⟨⟨prior,z,later ++ [e],raw,doc,by simp [hist],seen,fetched,secret⟩,
        input ▸ past.derived,past.scalarSize,by simpa only [bytesAt,frame.memory] using past.scalar⟩
  have low a lo hi := (frame.gateByte a).trans (inv.endpoint.memory.lowPagesClear a lo hi)
  obtain ⟨cuts,kill,life⟩ := cut.cuts (w := w) inv.endpoint.refined.lifetime call pid write frame
    (inv.endpoint.memory.sendPending.frame (by have a := congrArg Monitor.session mon; exact a)) low
  apply no_packet_effect inv p call pid write actor empty kernel _ _ cuts wire oldMachine kill life (.of_stalled call stalled)
  · rw [mon]
  · rw [mon]

end ProvableZdr.Gate.Contracts.Wire

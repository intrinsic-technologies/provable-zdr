import ProvableZdr.Gate.Contracts.Wire.CreditBlock
import ProvableZdr.Gate.Contracts.Wire.AttestPacketReturn

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- A later PID 1 resume observes the original write arguments, retained
socket, and advanced iterator. All three come from the blocked task. -/
theorem credit_block_wire {h e c w pre issued old ch f next b i stop bs} {v : Cursor}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b i)
    (cut : CreditBlock e.after c ch f stop)
    (frame : PacketKernelFacts e.before e.after)
    (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (actor : e.actor = some pid1) (packet : e.events = [.socketOutput ch.socket (.stream bs)])
    (input : rxAt installed (h ++ [e]) = rxAt installed h)
    (session : (monAt installed (h ++ [e])).session = (monAt installed h).session)
    (count : (monAt installed (h ++ [e])).sentBytes = stop)
    (copy : octets bs = f.encode.extract (monAt installed h).sentBytes stop)
    (grew : (monAt installed h).sentBytes < stop) (short : stop < f.encode.size)
    (cur : v.tail = some f ∧ v.ready = b ∧ v.next = i)
    (parse : framesAt installed (h ++ [e]) = framesAt installed h)
    (accepted : f.kind = 0x82 → let a := monAt installed h
      let post := monAt installed (h ++ [e])
      let updated := acceptBytes a (f.encode.extract a.sentBytes stop)
      post.active = updated.active ∧ post.attempts = updated.attempts) :
    WireRefinement installed (h ++ [e]) e.after v := by
  have positive : 0 < stop := by omega
  have inactive : ¬ gateUser e.after := fun active => cut.away active.1
  have site : siteAt (h ++ [e]) e.after = siteAt h e.before := by
    simp [siteAt,List.foldl_append,enterSite,cut.away]
  have observe := session_packet (h := h) actor packet p.channel
  have continued : (monAt installed (h ++ [e])).session.phase = .sending f next := session ▸ p.phase
  constructor
  · exact fun _ a => (inactive a).elim
  · intro d u es other z _ call pid read
    have nr := (cut.resume call pid).2.2
    omega
  · exact fun a => (inactive a).elim
  · intro d u es other z _ call pid _
    obtain ⟨⟨ans,rfl⟩,args,_⟩ := cut.resume call pid
    obtain ⟨task,ent,it,found,ph,_,_,held,completed,total,buffers⟩ := cut.held
    obtain ⟨file,lookup,sid,peer⟩ := cut.peer
    refine ⟨pre,issued,old,ch,f,next,b,i,send_return_origin p entry,p.pc,?_,p.prepared,continued,
      args ▸ p.args,?_,?_,?_,parse.trans p.completeFrames,p.oldBoundary,?_,count ▸ short,?_,?_,?_,?_⟩
    · exact site ▸ p.owner
    · refine ⟨args ▸ p.fd.1,?_,file,?_,sid,peer⟩
      · simp [z,callFileId,found,Task.heldWait,ph,Wait.references,SocketWait.references,held,bind,Option.bind]
      · simpa [z,Edge.callFile,found,Task.heldWait,ph,Wait.references,SocketWait.references,held,bind,Option.bind] using lookup
    · rw [observe]; exact p.channel
    · change bytesAt e.after _ _
      simpa only [bytesAt,frame.memory] using p.source
    · have raw := congrArg Channels.session observe
      change rawAt installed (h ++ [e]) = rawAt installed h ++ octets bs at raw
      rw [count,raw,p.prefixBytes,copy]
      exact append_packet _ _ (Nat.le_of_lt grew)
    · simpa [count,Nat.ne_of_gt positive] using cur
    · intro rep
      obtain ⟨activeEq,arrayEq⟩ := accepted rep
      obtain ⟨n,q,_,_,_,_,live,index⟩ := pending_reply_monitor p rep grew (Nat.le_of_lt short)
      exact ⟨n,{q with emittedReply := some (f, f.encode.extract 0 stop)},activeEq.trans live,
        arrayEq ▸ index,by simp [count,Nat.ne_of_gt positive]⟩
    · exact ⟨task,ent,it,found,ph,held,completed.trans count.symm,total,buffers⟩
    · rw [input]
      exact send_record_memory_frame frame.memory p.record
  · exact fun a => (inactive a).elim
  · exact fun a => (inactive a).elim
  · exact fun a => (inactive a).elim
  · exact fun a => (inactive a).elim
  · exact fun a => (inactive a).elim
  · intro key here loaded
    have present : h ≠ [] := by obtain ⟨_,hist,_⟩ := p.origin; rw [hist]; simp
    have old := (inv.endpoint.refined.wire present).attested key (site ▸ here) (by simpa only [session] using loaded)
    obtain ⟨prior,z,later,raw,doc,hist,seen,found,secret⟩ := old.atResponse
    exact ⟨⟨prior,z,later ++ [e],raw,doc,by simp [hist],seen,found,secret⟩,
      input ▸ old.derived,old.scalarSize,by simpa only [bytesAt,frame.memory] using old.scalar⟩

end ProvableZdr.Gate.Contracts.Wire

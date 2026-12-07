import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedReturnCall
import ProvableZdr.Gate.Contracts.Reply.ParkedResult
import ProvableZdr.Gate.Contracts.Wire.WriteResumeAll
import ProvableZdr.Gate.Proof.Machine.Cut.CursorUnique

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Wire Contracts.Reply

private theorem cursor_of_packet {h s w e v candidate} (inv : Invariant installed h s w)
    (post : Invariant installed (h ++ [e]) e.after v)
    (tail : TailSource installed (h ++ [e]) candidate.tail)
    (wd : WireDelta (rxAt installed (h ++ [e])) (planned installed h w) w
      (planned installed (h ++ [e]) candidate) candidate) : v = candidate := by
  have same := Cut.tailSource_unique post.endpoint.tail tail
  have prior := inv.ledger.rebase (packet_sources_extend installed h [e])
  have ledger : Ledger (rxAt installed (h ++ [e])) (planned installed (h ++ [e]) candidate)
      candidate.ready candidate.next := by
    generalize eq : planned installed (h ++ [e]) candidate = fs at *
    cases wd with
    | keep b i => simpa [b,i] using prior
    | send auth => exact prior.snoc auth
  have budget := post.ledger.budget
  rw [planned,same] at budget
  obtain ⟨ready,index⟩ := Cut.nonceSchedule_unique budget ledger.budget
  cases v; cases candidate; simp_all

private theorem packet_archive {h e c w v pre issued old ch f next b j stop bs value}
    {ctx : Machine.ThreadContext}
    (inv : Invariant installed h e.before w) (post : Invariant installed (h ++ [e]) e.after v)
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    (handler : ReturningHandler e.before 0x400170 value [.socketOutput ch.socket (.stream bs)] e.decision)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (result : c.result = some (ctx.get .rax).toInt)
    (kernel : PacketKernelUpdate e.before e.after)
    (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (count : value.toInt = Int.ofNat stop) (grew : (monAt installed h).sentBytes < stop)
    (bound : stop ≤ f.encode.size) (copy : octets bs = f.encode.extract (monAt installed h).sentBytes stop) :
    ParkedWriteResult (h ++ [e]) e.after v ctx := by
  obtain ⟨cut,packet⟩ := returning_handler_cut handler step
  obtain ⟨actor,returned⟩ := packet_call_result call pid cut
  have frame := packet_kernel_facts inv.endpoint kernel
  have silent := nsm_silent (e := e) frame.nsm
  have input := write_return_inputs (h := h) call nr actor packet silent
  obtain ⟨file,fd,sid,peer⟩ := p.fd.2.2
  have target : file.target = .socket ch.socket := by
    cases ft : file.target <;> simp [installed,vsockAPI,ft] at sid
    rw [sid]
  apply packet_parked_result inv p entry call pid nr result fd target sid peer
    (by rw [packet]; rfl) silent (sending_no_terminal_kill installed h p.phase)
  · intro finished
    have eq := (Option.some.inj (returned.symm.trans result)).trans finished
    have sources : SourcesExtend (rxAt installed pre) (rxAt installed (h ++ [e])) := by
      obtain ⟨rest,hist,_⟩ := p.origin
      rw [hist,List.append_assoc]
      exact packet_sources_extend ..
    have out := congrArg Channels.session (session_packet (h := h) actor packet p.channel)
    change rawAt installed (h ++ [e]) = rawAt installed h ++ octets bs at out
    rw [copy] at out
    obtain ⟨candidate,tail,wd,_,full,_⟩ := positive_packet_cursor inv p sources grew bound out
    rw [cursor_of_packet inv post tail wd]
    exact full (Int.ofNat.inj (count.symm.trans eq))
  · rw [input]
    exact send_record_memory_frame frame.memory p.record

private theorem cannot_block {u c ch f n ctx} (held : ParkedWith u ctx)
    (block : CreditBlock u c ch f n) : False := by
  obtain ⟨t,found,parked⟩ := held
  obtain ⟨t',entry,it,row,phase,_⟩ := block.held
  cases Option.some.inj (found.symm.trans row)
  cases parked.symm.trans phase

/-- A completing retry cannot remain credit-blocked. A short return archives its exact
register value. A packet archives the actual cursor, including a newly retired tail. -/
theorem parkedWriteResult_of_resume {h s w answers u es c v pre issued old ch f next b j ctx}
    (inv : Invariant installed h s w) (post : Invariant installed (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u v)
    (p : PendingSend installed h ⟨s,.resume pid1 answers,u,es⟩ c w pre issued old ch f next b j)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (result : c.result = some (ctx.get .rax).toInt) (held : ParkedWith u ctx)
    (outcome : WriteOutcome h pre issued ⟨s,.resume pid1 answers,u,es⟩ c ch f) :
    ParkedWriteResult (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u v ctx := by
  let e : Edge := ⟨s,.resume pid1 answers,u,es⟩
  cases outcome with
  | wait _ cut _ _ | blocked _ cut _ _ _ _ _ => exact (cannot_block held cut).elim
  | error ret short =>
    cases ret with
    | reply decision => cases decision
    | resume away handler kernel entry =>
      have actual := (packet_call_result call pid (returning_handler_cut handler step).1).2
      refine ⟨⟨h,e,[],pre,issued,old,w,ch,f,next,b,j,c,rfl,send_return_origin p entry,call,pid,nr,result,p,?_⟩⟩
      intro full
      exact (Int.ne_of_lt short ((Option.some.inj (actual.symm.trans result)).trans full)).elim
  | returned ret count grew bound copy =>
    cases ret with
    | reply decision => cases decision
    | resume away handler kernel entry =>
      exact packet_archive inv post p handler step call pid nr result kernel entry count grew bound copy

/-- Install the saved registers over the successor's address space at the write RET. -/
theorem returnedSend_of_parkedWriteResult {h s v ctx} (saved : ParkedWriteResult h s v ctx)
    (pc : ctx.RIP.toNat = ReleasePC.writeRet) :
    ∃ finish ret f next, ReturnedSend installed h (ctx.installUser s) v finish ret f next := by
  obtain ⟨pre,finish,post,callPre,issued,old,atReturn,ch,f,next,b,j,c,hist,origin,call,pid,nr,result,p,done⟩ := saved.completed
  refine ⟨finish,_,f,next,⟨⟨pre,callPre,issued,post,old,atReturn,ch,b,j,c,hist,origin,call,pid,nr,result,p,?_⟩,
    fun _ => rfl,?_,?_,?_⟩⟩
  · intro ok
    obtain ⟨tail,ready,pos,phase,record⟩ := done ok
    refine ⟨tail,ready,pos,phase,?_⟩
    change (if ctx.RIP.toNat = ReleasePC.repCommitted then _ else _)
    simp only [pc,show ReleasePC.writeRet ≠ ReleasePC.repCommitted by decide,ite_false]
    exact send_record_memory_frame (fun _ _ => rfl) record
  · intro doc
    exact ((by decide : ReleasePC.writeRet ≠ ReleasePC.documentCmp) (pc.symm.trans doc)).elim
  · intro jump
    change ctx.RIP.toNat ∈ _ at jump
    rw [pc] at jump
    exact ((by decide : ReleasePC.writeRet ∉ ReleasePC.writeJumps) jump).elim
  · intro rep
    change ctx.RIP.toNat ∈ _ at rep
    rw [pc] at rep
    exact absurd rep (by decide)

end ProvableZdr.Gate.Proof.Sub.ParkedPid1

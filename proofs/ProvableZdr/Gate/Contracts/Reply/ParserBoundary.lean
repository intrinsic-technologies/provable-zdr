import ProvableZdr.Gate.Contracts.Reply.ForwardDescriptor
import ProvableZdr.Gate.Contracts.Reply.PacketMonitor
import ProvableZdr.Gate.Contracts.Reply.ParserSocket
import ProvableZdr.Gate.Contracts.Reply.ReservedIssue
import ProvableZdr.Gate.Contracts.Reply.CallerArguments
import ProvableZdr.Gate.Contracts.Reply.WriteDescriptorSite

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- A positive write on port 5000, with the port resolved immediately
before this stream operation in the observed list. -/
structure PositiveSessionPacket (h : List Edge) (edge : Edge) (id : SocketId) (payload : ByteArray) : Prop where
  stream : SocketOp.stream id payload ∈ edge.events.filterMap installed.vsock.output
  positive : payload ≠ .empty
  session : ∃ ops suffix, edge.events.filterMap installed.vsock.output = ops ++ .stream id payload :: suffix ∧
    (channels (vsockOut installed.vsock (history h) ++ ops.map (edge.actor,·))).active.lookup id = some 5000

/-- Evidence at the original issue of a write from outside the five protocol
writers, observed on the second socket while the parser holds this REP. -/
inductive OtherSessionWrite (h : List Edge) (edge : Edge) (w : Cursor) (f : Frame) : Prop where
  | packet {c file id payload entry earlier issue delay} (reserved : w.tail = some f)
      (call : edge.call = some c) (parent : c.tid = pid1) (number : c.nr = 1)
      (descriptor : edge.callFile c = some file) (socket : file.target = .socket id)
      (packet : PositiveSessionPacket h edge id payload)
      (interval : EntryInterval h entry earlier issue delay) (saved : UsesWriteEntry edge entry)
      (entryNumber : (Engine.syscallNumber entry.context).toNat = 1)
      (args : c.args = Engine.syscallArguments entry.context)
      (record : CallSetup.parentInstruction issue = some CallSetup.writePrelude.issue)
      (beforeIssue : ∃ v, Invariant installed earlier issue.before v ∧ v.tail = some f)
      (unowned : ¬ (siteAt earlier issue.before).writes)
      (caller : OtherWriteCaller earlier) : OtherSessionWrite h edge w f

/-- A non-session alternative must have had this same incomplete REP at its
own CALL. The decoded argument registers there are those consumed by the
actual packet, even when the syscall resumed much later. -/
theorem OtherSessionWrite.caller {h edge w f} (other : OtherSessionWrite h edge w f)
    (source : Invariant installed h edge.before w) (reserve : NewPlanWriter f)
    (absent : f ∉ framesAt installed h) :
    ∃ pre s i u body c file id payload old entry issue delay,
      EntryInterval h entry (pre ++ (⟨s,.run i,u,[]⟩ : Edge) :: body) issue delay ∧
      UsesWriteEntry edge entry ∧ (Engine.syscallNumber entry.context).toNat = 1 ∧ CallSetup.parentInstruction issue = some CallSetup.writePrelude.issue ∧
      (∀ z ∈ body, CallSetup.WrapperPeer ⟨⟨s,.run i,u,[]⟩,5⟩ z) ∧
      body.filterMap CallSetup.parentInstruction = CallSetup.writePrelude.sites ∧
      s.RIP.toNat ∈ [0x40057f,0x4031e9,0x403379,0x405dcd] ∧
      Control.selected s ∧ LinuxUserProofs.Bridge.Ordinary pid1 s i u ∧
      Invariant installed pre s old ∧ old.tail = some f ∧
      edge.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧ edge.callFile c = some file ∧ file.target = .socket id ∧
      PositiveSessionPacket h edge id payload ∧ c.args.arg1 = s.regValue .rdi ∧ c.args.arg2 = s.regValue .rsi ∧ c.args.arg3 = s.regValue .rdx := by
  obtain ⟨_,call,who,nr,fd,target,packet,span,saved,entryNumber,args,record,prior,unowned,caller⟩ := other
  obtain ⟨v,issueInv,held⟩ := prior
  obtain ⟨pre,s,i,u,body,old,history,atCall,sel,ordinary,pc,visible,peers⟩ := caller
  have site := write_prelude_sites (history ▸ issueInv) visible peers record
  have first := (write_call_sites_iff s.RIP.toNat).2 (.inr pc)
  have registers := write_caller_arguments source span history sel ordinary first.1 visible peers record
  have parent := CallSetup.last_segment (e := (⟨s,.run i,u,[]⟩ : Edge)) (history ▸ issueInv.reached)
  have path : CallSetup.DispatcherPath s ((⟨s,.run i,u,[]⟩ : Edge) :: body) _ :=
    .cons parent.1 (fun _ => trivial) parent.2
  have member := planned_before_segment reserve path (history ▸ issueInv) atCall
    (fun a e b split yes => unowned (by rw [history,← site a e b split]; exact yes))
    (List.mem_append_right _ (by simp [held]))
  have before : pre <+: h := by
    exact (show pre <+: _ from ⟨_,history.symm⟩).trans ⟨_,span.split.symm⟩
  have priorTail := (List.mem_append.mp member).resolve_left
    (fun seen => absent ((frames_of_prefix (m := installed) before).sublist.subset seen))
  have same : old.tail = some f := by
    cases mode : old.tail with
    | none => simp [mode] at priorTail
    | some g => obtain rfl := List.mem_singleton.mp (by simpa only [mode,Option.toList_some] using priorTail : f ∈ [g]); rfl
  exact ⟨pre,s,i,u,body,_,_,_,_,old,_,_,_,history ▸ span,saved,entryNumber,record,peers,visible,pc,sel,ordinary,atCall,same,
    call,who,nr,fd,target,packet,by simpa only [args] using registers⟩


theorem other_site_of_pc {pc : Nat} (listed : pc ∈ [0x40057f,0x4031e9,0x403379,0x405dcd]) :
    ∃ site : OtherWriteSite, pc = site.pc := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact ⟨.heartbeat,rfl⟩
  · exact ⟨.weights,rfl⟩
  · exact ⟨.childStdin,rfl⟩
  · exact ⟨.childStatus,rfl⟩

end ProvableZdr.Gate.Contracts.Reply

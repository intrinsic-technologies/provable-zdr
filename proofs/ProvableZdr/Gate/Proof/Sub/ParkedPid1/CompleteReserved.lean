import ProvableZdr.Gate.Contracts.Reply.ParserBoundary
import ProvableZdr.Gate.Contracts.Reply.WriteDescriptor
import ProvableZdr.Gate.Contracts.Reply.CompleteFromInvariant
import ProvableZdr.Gate.Contracts.Reply.ReleaseWrite
import ProvableZdr.Gate.Contracts.Reply.WriteOwner
import ProvableZdr.Gate.Contracts.Reply.WriteEntry
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Contracts.Reply.WrapperIssue
import ProvableZdr.Gate.Contracts.Descriptors.Pid1
import ProvableZdr.Gate.Proof.Machine.Invariant

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserPrelude Contracts.Reply

/-- Copy of `Contracts.Reply.NonSocketWrite` (MachineDescriptor.lean, not in
the main-proof build): the class of a write's saved unsigned arg1. -/
private def NonSocketWrite (n : DescriptorNumber) : Prop :=
  ∀ target, Pid1WriteTargetAt n target → ∀ id, target ≠ .socket id

/-- Copy of `Contracts.Reply.exclude_socket_write` (MachineDescriptor.lean). -/
private theorem exclude_socket_write {e : Edge} {c : Call} {entry file id} (fds : Pid1Fds e.before)
    (saved : UsesWriteEntry e entry) (seen : e.call = some c) (parent : c.tid = pid1)
    (number : (Engine.syscallNumber entry.context).toNat = 1)
    (different : NonSocketWrite (c.args.arg1.setWidth 32).toNat)
    (lookup : e.callFile c = some file) (socket : file.target = .socket id) : False := by
  have raw : Engine.syscallNumber entry.context = 1 := BitVec.eq_of_toNat_eq number
  have excludes {target : OpenTarget} (classified : Pid1WriteTargetAt (c.args.arg1.setWidth 32).toNat target)
      (read : ∃ actual, e.callFile c = some actual ∧ actual.target = target) : False := by
    obtain ⟨actual,found,kind⟩ := read
    cases Option.some.inj (found.symm.trans lookup)
    exact different _ classified id (kind.symm.trans socket)
  cases saved with
  | reply selected dec ref pending same =>
    have args : c.args = Engine.syscallArguments entry.context := by
      simp [Edge.call,dec,selected,pending,same] at seen
      cases seen
      rfl
    obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task ref
    obtain ⟨ofd,target,view,typed⟩ := fds.writePending
      ⟨_,found,same ▸ phase,raw,show _ = (c.args.arg1.setWidth 32).toNat by rw [args]⟩
    exact excludes typed (view.reply dec found (same ▸ phase) parent rfl).2
  | resume dec task found phase =>
    have args : c.args = Engine.syscallArguments entry.context := by
      simp [Edge.call,dec,found,phase] at seen
      cases seen
      rfl
    rename_i wait
    cases head : wait.references.head? with
    | none => simp [Edge.callFile,dec,found,Task.heldWait,phase,head] at lookup
    | some ofd =>
      obtain ⟨_,target,view,typed⟩ := fds.writeBlocked ⟨task,wait,ofd,found,phase,raw,head⟩
      exact excludes (args ▸ typed) (view.resume c dec found phase).2

/-- The descriptor number of a PID-1 write whose descriptor resolves to the
checkpoint or a pipe is not 1: slot 1 holds a socket or nothing. The class
depends only on the number, so no later prelude row is needed. -/
theorem non_socket_of_target {s : KernelState} {n ofd} {target : OpenTarget} (fds : Pid1Fds s)
    (desc : descriptorId s pid1 n = some ofd ∧ ∃ file, s.external.openFiles.openFiles.get? ofd = some file ∧ file.target = target)
    (kind : target = .file 7 ∨ ∃ pipe, target = .pipe pipe) : NonSocketWrite n := by
  have outside : n ≠ 1 := by
    rintro rfl
    obtain ⟨lookup,file,opened,same⟩ := desc
    have read : descriptorFile? s pid1 1 = some file := by
      unfold descriptorId at lookup
      unfold descriptorFile?
      cases task : s.external.task? pid1 <;> simp [task] at lookup ⊢
      rename_i t
      cases table : s.external.fileTable? t.fileTable <;> simp [table] at lookup ⊢
      rename_i tab
      cases entry : tab.descriptors[1]? <;> simp [entry] at lookup ⊢
      subst lookup
      simpa using opened
    rcases fds.1.2.1 with none | ⟨actual,found,socket⟩
    · simp [read] at none
    · cases Option.some.inj (found.symm.trans read)
      obtain ⟨id,sock⟩ := socket
      rcases kind with regular | ⟨_,pipe⟩
      · rw [same,regular] at sock; cases sock
      · rw [same,pipe] at sock; cases sock
  exact fun _ classified => classified.2.2.2 outside

/-- The release case that first reserves a REP is its writer. -/
theorem newPlanWriter_of_tag {f : Frame} (tag : f.kind = 0x82)
    (covered : ∀ site : Site, GateCase site) : NewPlanWriter f := by
  intro h e w v inv step after actor fresh present
  rw [owner_of_new_plan inv step actor tag fresh after present (covered _)]
  simp [Site.writes]

/-- A non-session caller of the measured write wrapper cannot produce the
session packet: the heartbeat is excluded by the held REP, the other three
resolve their descriptor to the checkpoint or a pipe at the CALL. -/
theorem not_other_session_write {h : List Edge} {edge : Edge} {w : Cursor} {f : Frame}
    (source : Invariant installed h edge.before w) (reserve : NewPlanWriter f)
    (absent : f ∉ framesAt installed h)
    (descriptorAt : ∀ site, ReachedDescriptorAt site) : ¬ OtherSessionWrite h edge w f := by
  intro alternate
  obtain ⟨before,caller,inputs,u,body,c,file,id,payload,old,entry,issue,delay,interval,saved,entryNumber,record,peers,
    visible,pc,selected,ordinary,atCall,held,call,parent,write,lookup,socket,packet,fd,buffer,count⟩ :=
      alternate.caller source reserve absent
  obtain ⟨site,position⟩ := other_site_of_pc pc
  obtain ⟨ofd,original,descriptor,opened,kind⟩ := reserved_write_target site
    (descriptorAt site) atCall selected position held
  have different := non_socket_of_target (reached_machineInv atCall).fds
    ⟨descriptor,original,opened,rfl⟩ kind
  exact exclude_socket_write (reached_machineInv source).fds saved call parent entryNumber
    (by simpa only [fd] using different) lookup socket

/-- `GateContract.complete_reply.reserved`: a session packet carrying a REP
already reserved at the cursor tail is written at a writing site. The
alternative wrapper callers are refuted at their own CALL. -/
theorem reserved_writes {pre : List Edge} {edge : Edge} {w : Cursor} {f : Frame}
    {id : Nat} {payload : ByteArray} {c : Call} {file : OpenFile}
    {entry : SyscallEntry} {entryPre : List Edge} {entryEdge : Edge} {entryBody : List Edge}
    (tag : f.kind = 0x82) (covered : ∀ site : Site, GateCase site)
    (descriptorAt : ∀ site, ReachedDescriptorAt site)
    (source : Invariant installed pre edge.before w)
    (step : Engine.step P edge.before edge.decision = .next edge.after edge.events)
    (valid : (monAt installed (pre ++ [edge])).valid = true)
    (absent : f ∉ framesAt installed pre)
    (stream : SocketOp.stream id payload ∈ edge.events.filterMap installed.vsock.output)
    (positive : payload ≠ .empty)
    (session : ∃ ops suffix, edge.events.filterMap installed.vsock.output = ops ++ .stream id payload :: suffix ∧
      (channels (vsockOut installed.vsock (history pre) ++ ops.map (edge.actor,·))).active.lookup id = some 5000)
    (call : edge.call = some c) (who : c.tid = pid1) (fileAt : edge.callFile c = some file)
    (interval : EntryInterval pre entry entryPre entryEdge entryBody) (saved : UsesWriteEntry edge entry)
    (number : c.nr = (Engine.syscallNumber entry.context).toNat)
    (arguments : c.args = Engine.syscallArguments entry.context) (write : c.nr = 1)
    (reserved : w.tail = some f) : (siteAt pre edge.before).writes := by
  have reserve : NewPlanWriter f := @newPlanWriter_of_tag f tag covered
  have target := stream_target valid call fileAt stream
  obtain ⟨old,archived⟩ := source.prefix entryPre.length entryEdge (by simp [interval.split])
  have issue : Invariant installed entryPre entryEdge.before old := by simpa [interval.split] using archived
  have record := GateContract.packet_write_issue source step call who stream positive session interval saved
  rw [interval.packet_site saved]
  apply Classical.byContradiction
  intro unowned
  have caller := (write_owner_at_issue issue interval.step record).resolve_left unowned
  have prior := reserved_before_issue source interval reserve unowned reserved absent
  exact not_other_session_write source reserve absent descriptorAt
    (.packet reserved call who write fileAt target ⟨stream,positive,session⟩ interval saved
      (number.symm.trans write) arguments record prior unowned caller)

end ProvableZdr.Gate.Proof.Sub.ParkedPid1

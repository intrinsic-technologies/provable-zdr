import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Contracts.Wire.WrapperCut

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserPrelude

private theorem file_lookup {s tid fd id} (desc : descriptorId s tid fd = some id) :
    descriptorFile? s tid fd = s.external.openFiles.openFiles.get? id := by
  unfold descriptorId at desc
  unfold descriptorFile?
  cases t : s.external.task? tid with
  | none => simp [t] at desc
  | some task =>
    cases f : s.external.fileTable? task.fileTable with
    | none => simp [t,f] at desc
    | some tab =>
      cases v : tab.descriptors[fd]? with
      | none => simp [t,f,v] at desc
      | some ent =>
        simp [t,f,v] at desc ⊢
        rw [desc]

/-- On the initial reply, the observed descriptor is the parent's current
descriptor. A later resume uses the held open-file description instead. -/
theorem live_initial_reply {m s u es answers c ch} (live : SessionFd.live ch m s)
    (actor : c.tid = pid1) (fd : (c.args.arg1.setWidth 32).toNat = ch.fd) :
    ch.call m ⟨s,.reply answers,u,es⟩ c := by
  obtain ⟨desc,file,opened,sock,peer⟩ := live
  refine ⟨fd,?_,file,?_,sock,peer⟩
  · change descriptorId s c.tid _ = _
    rwa [actor,fd]
  · change descriptorFile? s c.tid _ = _
    rwa [actor,fd,file_lookup desc]

private theorem append_entry {m : Model} {h pre issued s u i} (last : LastWireCall h pre issued m.vsock true)
    (pc : s.RIP = 0x4000ce ∨ s.RIP = 0x40016e) :
    LastWireCall (h ++ [⟨s,.run i,u,[]⟩]) pre issued m.vsock false := by
  apply last.release.snoc
  · intro _ _
    change s.RIP.toNat ∉ _
    rcases pc with a|a <;> rw [a] <;> decide +kernel
  · intro _ obs; contradiction
  · simp

/-- The read syscall's initial reply observes the original header stack base
or fixed body base, including after any earlier short read. -/
theorem read_initial_cursor {h s w i u final es answers c}
    (inv : Invariant installed h s w) (hist : h ≠ []) (active : gateUser s)
    (owner : siteAt h s = .readFrame) (pc : s.RIP = 0x4000ce)
    (frame : WrapperFrame installed h ⟨s,.run i,u,[]⟩) (parent : c.tid = pid1)
    (args : c.args.arg1 = s.regValue .rdi ∧ c.args.arg2 = s.regValue .rsi ∧ c.args.arg3 = s.regValue .rdx) :
    ∃ pre issued, ∃ (p : ReadPart), ∃ base copied ch,
      LastWireCall (h ++ [⟨s,.run i,u,[]⟩]) pre issued installed.vsock ∧ issued.before.RIP.toNat = p.pc ∧
      ReadCursor installed (h ++ [⟨s,.run i,u,[]⟩]) u p base copied ∧
      SessionFd.call ch installed ⟨u,.reply answers,final,es⟩ c ∧
      base = (match p with | .header => (issued.before.regValue .rsp).toNat + 8 | .body .. => 0x4510c0) ∧
      c.args.arg2.toNat = base + copied.size ∧ c.args.arg3.toNat = p.capacity - copied.size := by
  obtain ⟨pre,issued,p,base,copied,ch,last,ip,cur,fd,reg1,reg2,reg3,sourceBase⟩ :=
    (inv.endpoint.refined.wire hist).readWrapper active owner (pc ▸ (by decide +kernel))
  exact ⟨pre,issued,p,base,copied,ch,append_entry (m := installed) last (.inl pc),ip,frame.cursor cur,
    live_initial_reply (frame.descriptor _ fd) parent (args.1 ▸ reg1),sourceBase,args.2.1 ▸ reg2,args.2.2 ▸ reg3⟩

/-- Enter the actual write's initial reply at byte zero. The caller's frame
and active REP attempt come from the user wrapper. The source endpoint's
tail witness proves that earlier stream bytes end at a frame boundary. -/
theorem write_initial_pending {h s w i u final es answers c}
    (inv : Invariant installed h s w) (hist : h ≠ []) (active : gateUser s)
    (owner : (siteAt h s).writes) (pc : s.RIP = 0x40016e)
    (frame : WrapperFrame installed h ⟨s,.run i,u,[]⟩) (parent : c.tid = pid1)
    (args : c.args.arg1 = s.regValue .rdi ∧ c.args.arg2 = s.regValue .rsi ∧ c.args.arg3 = s.regValue .rdx) :
    ∃ pre issued old ch f next b j,
      PendingSend installed (h ++ [⟨s,.run i,u,[]⟩]) ⟨u,.reply answers,final,es⟩ c w pre issued old ch f next b j := by
  obtain ⟨pre,issued,ch,f,next,b,j,last,ip,original,atCall,raw,frames,rep⟩ :=
    (inv.endpoint.refined.wire hist).writeWrapper active owner (pc ▸ (by decide +kernel))
  let e := Edge.mk s (.run i) u []
  have rawSame : rawAt installed (h ++ [e]) = rawAt installed h := by simp [rawAt,vsockOut,e]
  have framesSame : framesAt installed (h ++ [e]) = framesAt installed h := by simp [framesAt,sessionFrames,vsockOut,e]
  have zero : (monAt installed (h ++ [e])).sentBytes = 0 := by rw [frame.mon]; exact atCall.fresh.2
  have boundary := inv.endpoint.tail
  rw [atCall.fresh.1] at boundary
  change (rawAt installed h).size = encodedLength (framesAt installed h) at boundary
  refine ⟨pre,issued,w,ch,f,next,b,j,append_entry (m := installed) last (.inr pc),ip,?_,original,?_,
    ⟨args.2.1.trans atCall.args.2.1,args.2.2.trans atCall.args.2.2⟩,
    live_initial_reply (frame.descriptor _ atCall.fd) parent (args.1 ▸ atCall.args.1),?_,?_,
    framesSame.trans frames,?_,?_,?_,?_,?_,zero,?_⟩
  · simpa only [frame.owner] using atCall.owner
  · simpa only [frame.mon] using atCall.phase
  · simpa [vsockOut,e] using atCall.channel
  · change bytesAt u _ _
    simpa only [bytesAt,frame.bytes] using atCall.source
  · simpa only [raw,frames] using boundary
  · change rawAt installed (h ++ [e]) = _
    rw [rawSame,raw,zero]
    simp
  · rw [zero,wire_size]; omega
  · rw [zero]; exact ⟨atCall.fresh.1,rfl,rfl⟩
  · simpa only [frame.mon,atCall.fresh.2,ite_true] using rep
  · have mem (a : Nat) (v : ByteArray) : bytesAt u a v ↔ bytesAt s a v := by
      change bytesAt e.after a v ↔ bytesAt e.before a v
      exact iff_of_eq (congrArg (fun v₀ => v₀ = some v) (frame.bytes a v.size))
    have keys (k : Keys) : keysAt u k ↔ keysAt s k := by simp only [keysAt,mem]
    have rd (phase : Phase) (ready : Bool) (n : Nat) :
        RecordMemory u (rxAt installed h) phase ready n ↔ RecordMemory s (rxAt installed h) phase ready n := by
      cases phase <;> simp only [RecordMemory,mem,keys]
    have old := atCall.record
    rw [frame.inputs]
    cases next <;> simp only [SendRecord,rd,mem] at old ⊢ <;> first | exact old | split at * <;> assumption

end ProvableZdr.Gate.Contracts.Wire

import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A resume after the matching SYSCALL can emit the saved frame's bytes.
The prior syscall entry witnesses that this edge lies beyond the quiet cut. -/
theorem LastWireCall.snoc_after_entry {h pre issued api} (origin : LastWireCall h pre issued api false)
    (e : Edge) (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (fresh : gateUser e.before → (∃ i, e.decision = .run i) →
      e.before.RIP.toNat ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites) :
    LastWireCall (h ++ [e]) pre issued api false := by
  apply origin.snoc e fresh (before := by simp)
  intro none
  obtain ⟨z,inTail,entered⟩ := entry
  rw [none _ inTail] at entered
  contradiction

/-- The saved read base comes from the stack or body slot at the actual CALL. -/
theorem ReadWrapperCut.issued {m h e p base copied ch}
    (active : gateUser e.before) (ran : ∃ i, e.decision = .run i)
    (source : e.before.RIP.toNat = ReadPart.pc p)
    (baseAt : base = (match p with | .header => (e.before.regValue .rsp).toNat + 8 | .body .. => 0x4510c0))
    (cursor : ReadCursor m (h ++ [e]) e.after p base copied) (live : SessionFd.live ch m e.after)
    (args : (e.after.regValue .rdi |>.setWidth 32).toNat = ch.fd ∧
      (e.after.regValue .rsi).toNat = base + copied.size ∧ (e.after.regValue .rdx).toNat = p.capacity - copied.size) :
    ReadWrapperCut m (h ++ [e]) e.after := fun _ _ _ =>
  ⟨h,e,p,base,copied,ch,LastWireCall.begin active ran (source ▸ (by cases p <;> simp [ReadPart.pc])),source,cursor,live,args.1,args.2.1,args.2.2,baseAt⟩

/-- On the issuing CALL, the output stream and active attempt still precede
byte zero. The CPU may have pushed the return address to its stack. -/
theorem WriteWrapperCut.issued {m h e w ch f next b j}
    (active : gateUser e.before) (ran : ∃ i, e.decision = .run i)
    (source : e.before.RIP.toNat ∈ ReleasePC.frameWrites)
    (issued : PreparedSend m h e.before w ch f next b j)
    (prepared : PreparedSend m (h ++ [e]) e.after w ch f next b j)
    (empty : e.events = []) (mon : monAt m (h ++ [e]) = {monAt m h with pos := (monAt m h).pos+1})
    (rep : f.kind = 0x82 → ∃ i q, (monAt m h).active = some i ∧
      (monAt m h).attempts[i]? = some q ∧ q.emittedReply = none) :
    WriteWrapperCut m (h ++ [e]) e.after w := by
  intro _ _ _
  refine ⟨h,e,ch,f,next,b,j,LastWireCall.begin active ran (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ source)),source,issued,prepared,?_,?_,?_⟩
  · simp [rawAt,vsockOut,empty]
  · simp [framesAt,sessionFrames,vsockOut,empty]
  · simpa only [mon] using rep

/-- The register and memory facts affected by the concrete write CALL suffice
to move its prepared frame over the pushed return address. -/
theorem writeWrapper_of_call {m h e w ch f next b j}
    (user : gateUser e.before) (ran : ∃ i, e.decision = .run i) (pc : e.before.RIP.toNat ∈ ReleasePC.frameWrites)
    (prepared : PreparedSend m h e.before w ch f next b j)
    (wrapper : e.after.RIP.toNat ∈ ReleasePC.writeWrapper)
    (owner : siteAt (h ++ [e]) e.after = siteAt h e.before)
    (regs : ∀ r ∈ [X86.Syntax.Reg.rdi,.rsi,.rdx], e.after.regValue r = e.before.regValue r)
    (live : ch.live m e.after) (bytes : bytesAt e.after 0x5510e1 f.encode)
    (record : SendRecord e.after (rxAt m h) f next w)
    (mon : monAt m (h ++ [e]) = {monAt m h with pos := (monAt m h).pos+1})
    (inputs : rxAt m (h ++ [e]) = rxAt m h) (empty : e.events = [])
    (rep : f.kind = 0x82 → ∃ i q, (monAt m h).active = some i ∧
      (monAt m h).attempts[i]? = some q ∧ q.emittedReply = none) :
    WriteWrapperCut m (h ++ [e]) e.after w := by
  have disjoint : ∀ k ∈ ReleasePC.writeWrapper, k ∉ ReleasePC.frameWrites := by decide +kernel
  have now : PreparedSend m (h ++ [e]) e.after w ch f next b j :=
    ⟨by simpa only [mon] using prepared.phase,by simpa only [owner] using prepared.owner,
     fun hit => (disjoint _ wrapper hit).elim,by simpa only [mon] using prepared.fresh,prepared.fits,bytes,
     by simpa only [regs .rdi (by decide),regs .rsi (by decide),regs .rdx (by decide)] using prepared.args,
     live,by simpa [vsockOut,empty] using prepared.channel,inputs ▸ prepared.authorized,inputs ▸ record⟩
  exact WriteWrapperCut.issued user ran pc prepared now empty mon rep

/-- Observations used by both wrapper cuts on a peer step or an instruction
that leaves the three syscall arguments and PID 1's memory intact. -/
structure WrapperFrame (m : Model) (h : List Edge) (e : Edge) : Prop where
  regs : ∀ r ∈ [X86.Syntax.Reg.rdi,.rsi,.rdx], e.after.regValue r = e.before.regValue r
  bytes : ∀ a n, memory e.after pid1 a n = memory e.before pid1 a n
  descriptor : ∀ ch : SessionFd, ch.live m e.before → ch.live m e.after
  owner : siteAt (h ++ [e]) e.after = siteAt h e.before
  mon : monAt m (h ++ [e]) = {monAt m h with pos := (monAt m h).pos+1}
  inputs : rxAt m (h ++ [e]) = rxAt m h
  quiet : e.events.filterMap m.vsock.output = []

theorem WrapperFrame.cursor {m h e} (frame : WrapperFrame m h e) {p base copied}
    (old : ReadCursor m h e.before p base copied) : ReadCursor m (h ++ [e]) e.after p base copied := by
  exact ⟨by simpa only [frame.mon] using old.pending,old.remaining,
    by simpa only [bytesAt,frame.bytes] using old.buffer,by simpa only [frame.mon] using old.header⟩

private theorem WrapperFrame.stream {m h e} (frame : WrapperFrame m h e) :
    vsockOut m.vsock (history (h ++ [e])) = vsockOut m.vsock (history h) := by
  simp [vsockOut,frame.quiet]

theorem WrapperFrame.prepared {m h e} (frame : WrapperFrame m h e) {w ch f next b j}
    (old : PreparedSend m h e.before w ch f next b j)
    (kind : e.after.RIP.toNat ∈ ReleasePC.frameWrites → writeKind e.after.RIP.toNat = some f.kind) :
    PreparedSend m (h ++ [e]) e.after w ch f next b j := by
  have mem (addr : Nat) (v : ByteArray) : bytesAt e.after addr v ↔ bytesAt e.before addr v := by
    simp only [bytesAt,frame.bytes]
  have keys (k : Keys) : keysAt e.after k ↔ keysAt e.before k := by simp only [keysAt,mem]
  have record (phase : Phase) (ready : Bool) (next : Nat) :
      RecordMemory e.after (rxAt m h) phase ready next ↔ RecordMemory e.before (rxAt m h) phase ready next := by
    cases phase <;> simp only [RecordMemory,mem,keys]
  refine ⟨by simpa only [frame.mon] using old.phase,by simpa only [frame.owner] using old.owner,
    kind,by simpa only [frame.mon] using old.fresh,old.fits,(mem _ _).mpr old.source,?_,
    frame.descriptor _ old.fd,by simpa only [frame.stream] using old.channel,frame.inputs ▸ old.authorized,?_⟩
  · simpa only [frame.regs .rdi (by decide),frame.regs .rsi (by decide),frame.regs .rdx (by decide)] using old.args
  · have prev := old.record
    rw [frame.inputs]
    cases next <;> simp only [SendRecord,record,mem] at prev ⊢ <;> first | exact prev | split at * <;> assumption

theorem ReadWrapperCut.advance {m h e} (old : ReadWrapperCut m h e.before) (frame : WrapperFrame m h e)
    (user : gateUser e.after → gateUser e.before)
    (site : e.after.RIP.toNat ∈ ReleasePC.readWrapper → e.before.RIP.toNat ∈ ReleasePC.readWrapper)
    (fresh : gateUser e.before → (∃ i, e.decision = .run i) →
      e.before.RIP.toNat ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites)
    (early : ∀ issued, wireSyscallEntry issued e = false) :
    ReadWrapperCut m (h ++ [e]) e.after := by
  intro selected owner pc
  obtain ⟨pre,issued,p,base,copied,ch,last,src,cur,fd,a,b,n,baseAt⟩ := old (user selected) (frame.owner ▸ owner) (site pc)
  refine ⟨pre,issued,p,base,copied,ch,last.snoc e fresh (fun _ _ => frame.quiet) (fun _ => early _),src,
    frame.cursor cur,frame.descriptor _ fd,?_,?_,?_,baseAt⟩
  · rw [frame.regs .rdi (by decide)]; exact a
  · rw [frame.regs .rsi (by decide)]; exact b
  · rw [frame.regs .rdx (by decide)]; exact n

theorem WriteWrapperCut.advance {m h e w} (old : WriteWrapperCut m h e.before w) (frame : WrapperFrame m h e)
    (user : gateUser e.after → gateUser e.before)
    (site : e.after.RIP.toNat ∈ ReleasePC.writeWrapper → e.before.RIP.toNat ∈ ReleasePC.writeWrapper)
    (fresh : gateUser e.before → (∃ i, e.decision = .run i) →
      e.before.RIP.toNat ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites)
    (early : ∀ issued, wireSyscallEntry issued e = false) :
    WriteWrapperCut m (h ++ [e]) e.after w := by
  intro selected owner pc
  obtain ⟨pre,issued,ch,f,next,b,j,last,src,origin,prepared,raw,frames,rep⟩ :=
    old (user selected) (frame.owner ▸ owner) (site pc)
  have disjoint : ∀ k ∈ ReleasePC.writeWrapper, k ∉ ReleasePC.frameWrites := by decide +kernel
  refine ⟨pre,issued,ch,f,next,b,j,last.snoc e fresh (fun _ _ => frame.quiet) (fun _ => early _),src,origin,
    frame.prepared prepared (fun hit => (disjoint _ pc hit).elim),?_,?_,?_⟩
  · simpa only [rawAt,frame.stream] using raw
  · simpa only [framesAt,sessionFrames,frame.stream] using frames
  · simpa only [frame.mon] using rep

end ProvableZdr.Gate.Proof

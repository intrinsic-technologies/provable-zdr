import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedInterval
import ProvableZdr.Gate.Contracts.Wire.WrapperCut

/-! Wire witnesses kept between two observations of the same PID-1 user context. -/
namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser

/-- The monitor position and the child's own attempt fields may change during a parked interval. -/
structure WireInterval (h : List Edge) (s : KernelState) (tail : List Edge) (u : KernelState) : Prop where
  context : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s
  bytes : ∀ {a bs}, bytesAt s a bs → bytesAt u a bs
  descriptor : ∀ ch : SessionFd, ch.live installed s → ch.live installed u
  owner : siteAt (h ++ tail) u = siteAt h s
  receivedFrames : (rxAt installed (h ++ tail)).frames = (rxAt installed h).frames
  draws : (rxAt installed (h ++ tail)).draws = (rxAt installed h).draws
  documents : (rxAt installed (h ++ tail)).nsm = (rxAt installed h).nsm
  stream : vsockOut installed.vsock (history (h ++ tail)) = vsockOut installed.vsock (history h)
  session : (monAt installed (h ++ tail)).session = (monAt installed h).session
  sent : (monAt installed (h ++ tail)).sentBytes = (monAt installed h).sentBytes
  reply : (∃ i q, (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧
      q.emittedReply = none) →
    ∃ i q, (monAt installed (h ++ tail)).active = some i ∧
      (monAt installed (h ++ tail)).attempts[i]? = some q ∧ q.emittedReply = none
  peers : ∀ e ∈ tail, CryptoBridge.Other pid1 e.before e.decision
  silent : ∀ e ∈ tail, replyOrResume e = true → e.events.filterMap installed.vsock.output = []

namespace WireInterval
variable {h tail : List Edge} {s u : KernelState} (frame : WireInterval h s tail u)
include frame

theorem ip : u.RIP = s.RIP := congrArg Machine.ThreadContext.RIP frame.context

theorem regs (r : X86.Syntax.Reg) : u.regValue r = s.regValue r := by
  have restored := congrArg (·.get r) frame.context
  cases r <;> exact restored

theorem origin {pre call mode} (old : LastWireCall h pre call installed.vsock mode) :
    LastWireCall (h ++ tail) pre call installed.vsock mode := by
  have extend {path : List Edge} (peers : ∀ e ∈ path, CryptoBridge.Other pid1 e.before e.decision)
      (silent : ∀ e ∈ path, replyOrResume e = true → e.events.filterMap installed.vsock.output = []) :
      ∀ {past}, LastWireCall past pre call installed.vsock mode →
        LastWireCall (past ++ path) pre call installed.vsock mode := by
    induction path with
    | nil => simp
    | cons e rest ih =>
      intro past prior
      rw [← List.singleton_append, ← List.append_assoc]
      apply ih (fun z mem => peers z (.tail e mem)) (fun z mem => silent z (.tail e mem))
      apply prior.snoc e
      · rintro selected ⟨i, ran⟩
        exact (peers e List.mem_cons_self i ran selected.1).elim
      · exact fun _ => silent e List.mem_cons_self
      · intro _
        cases ran : e.decision <;> simp [wireSyscallEntry, ran]
        case run i =>
          by_cases chosen : e.before.external.current = some pid1
          · exact (peers e List.mem_cons_self i ran chosen).elim
          · simp [chosen]
  exact extend frame.peers frame.silent old

theorem cursor {p a bs} (old : ReadCursor installed h s p a bs) :
    ReadCursor installed (h ++ tail) u p a bs :=
  ⟨by simpa only [frame.session] using old.pending, old.remaining,
    frame.bytes old.buffer,
    by simpa only [frame.session] using old.header⟩

private theorem secret : sk (rxAt installed (h ++ tail)) = sk (rxAt installed h) := by
  simp only [sk, frame.draws]

private theorem keys : loadKeys (rxAt installed (h ++ tail)) = loadKeys (rxAt installed h) := by
  simp only [loadKeys, frame.secret, frame.receivedFrames, frame.documents]

private theorem reserve {b i f c j} (held : Reserve (rxAt installed h) b i f c j) :
    Reserve (rxAt installed (h ++ tail)) b i f c j := by
  cases held with
  | fail => exact .fail _ _
  | doc old => exact .doc (by simpa only [IsDoc, frame.documents] using old)
  | ready old sealedFrame => exact .ready (by simpa only [HasKeys, frame.keys] using old) sealedFrame
  | reply old sealedFrame => exact .reply (by simpa only [HasKeys, frame.keys] using old) sealedFrame

theorem record (phase : Phase) (ready : Bool) (next : Nat) :
    RecordMemory s (rxAt installed h) phase ready next →
      RecordMemory u (rxAt installed (h ++ tail)) phase ready next := by
  have liftKeys {k} (held : keysAt s k) : keysAt u k :=
    ⟨held.1,held.2.1,frame.bytes held.2.2.1,frame.bytes held.2.2.2⟩
  cases phase <;> simp only [RecordMemory, HasKeys, frame.secret, frame.keys] <;> try exact id
  case attest => rintro ⟨tag,r,i⟩; exact ⟨frame.bytes tag,r,i⟩
  case load =>
    rintro ⟨tag,key,size,scalar,r,i⟩
    exact ⟨frame.bytes tag,key,size,frame.bytes scalar,r,i⟩
  case weights =>
    rintro ⟨tag,load,key,kw,size,j,pos,r,i⟩
    exact ⟨frame.bytes tag,load,liftKeys key,frame.bytes kw,size,j,frame.bytes pos,r,i⟩
  case ready =>
    rintro ⟨tag,known,key,counter,bound,r,i⟩
    exact ⟨frame.bytes tag,known,liftKeys key,frame.bytes counter,bound,r,i⟩

theorem sendRecord {f next w} (old : SendRecord s (rxAt installed h) f next w) :
    SendRecord u (rxAt installed (h ++ tail)) f next w := by
  cases next <;> simp only [SendRecord] at old ⊢ <;> first | exact old | exact frame.record _ _ _ old | skip
  case paused =>
    intro rep
    exact ⟨frame.bytes (old rep).1, (old rep).2⟩
  split <;> rename_i kind
  · simp only [kind,ite_true] at old
    exact ⟨frame.record _ _ _ old.1,old.2⟩
  · simp only [kind,ite_false] at old
    exact frame.record _ _ _ old

theorem prepared {w ch f next b j} (old : PreparedSend installed h s w ch f next b j) :
    PreparedSend installed (h ++ tail) u w ch f next b j := by
  refine ⟨by simpa only [frame.session] using old.phase, by simpa only [frame.owner] using old.owner,
    by simpa only [frame.ip] using old.kindAtCall, by simpa only [frame.sent] using old.fresh,
    old.fits, frame.bytes old.source, ?_, frame.descriptor ch old.fd,
    by simpa only [frame.stream] using old.channel, frame.reserve old.authorized,
    frame.sendRecord old.record⟩
  simpa only [frame.regs] using old.args

theorem returnedRead (old : ReturnedRead installed h s) : ReturnedRead installed (h ++ tail) u := by
  obtain ⟨pre,post,callPre,issued,finish,c,ret,p,base,bs,ch,hist,last,pc,call,tid,nr,result,
    reg,fd,cur,ptr,len,positive,intr⟩ := old.completed
  refine ⟨pre,post ++ tail,callPre,issued,finish,c,ret,p,base,bs,ch,by simp [hist,List.append_assoc],
    frame.origin last,pc,call,tid,nr,result,by simpa only [frame.regs] using reg,
    fd,cur,ptr,len,?_,fun eq => frame.cursor (intr eq)⟩
  intro pos
  obtain ⟨data,copied,len,bound,stored⟩ := positive pos
  exact ⟨data,copied,len,bound,frame.bytes stored⟩

theorem returnedSend {w finish ret f next} (old : ReturnedSend installed h s w finish ret f next) :
    ReturnedSend installed (h ++ tail) u w finish ret f next := by
  obtain ⟨pre,callPre,issued,post,oldCursor,atReturn,ch,b,j,c,hist,origin,call,tid,nr,result,pending,done⟩ :=
    old.completed
  refine ⟨⟨pre,callPre,issued,post ++ tail,oldCursor,atReturn,ch,b,j,c,by simp [hist,List.append_assoc],
    frame.origin origin,call,tid,nr,result,pending,?_⟩,?_,?_,?_,?_⟩
  · intro success
    obtain ⟨a,b,c,d,body⟩ := done success
    refine ⟨a,b,c,by simpa only [frame.session] using d,?_⟩
    rw [frame.ip]
    by_cases atRep : s.RIP.toNat = ReleasePC.repCommitted
    · simp only [atRep, ↓reduceIte] at body ⊢
      exact frame.record _ _ _ body
    · simp only [atRep, ↓reduceIte] at body ⊢
      exact frame.sendRecord body
  · simpa only [frame.ip,frame.regs] using old.register
  · simpa only [frame.ip,frame.regs] using old.docLength
  · have flags : u.RFLAGS = s.RFLAGS := congrArg Machine.ThreadContext.RFLAGS frame.context
    simpa only [frame.ip,flags] using old.checked
  · simpa only [frame.ip] using old.repPath

/-- Resume all user-visible wire clauses with their original witnesses and cursor. -/
theorem wire {w} (old : WireRefinement installed h s w) (before : gateUser s) (after : gateUser u) :
    WireRefinement installed (h ++ tail) u w := by
  constructor
  · intro header _ pc
    obtain ⟨p,base,bs,ch,pos,cur,fd,addr,loop,call⟩ := old.readLoop header before (frame.ip ▸ pc)
    refine ⟨p,base,bs,ch,pos,frame.cursor cur,frame.descriptor ch fd,?_,?_,?_⟩
    · simpa only [frame.regs] using addr
    · simpa only [frame.regs] using loop
    · simpa only [frame.ip,frame.regs] using call
  · intro d v es c _ _ call tid _
    exact (Successor.user_no_call after call tid).elim
  · intro _ pc
    obtain ⟨ch,f,next,b,j,ready⟩ := old.prepared before (frame.ip ▸ pc)
    exact ⟨ch,f,next,b,j,frame.prepared ready⟩
  · intro d v es c _ _ call tid _
    exact (Successor.user_no_call after call tid).elim
  · intro _ site pc
    obtain ⟨pre,issued,p,base,bs,ch,last,atPC,cur,fd,a,b,n,start⟩ :=
      old.readWrapper before (frame.owner ▸ site) (frame.ip ▸ pc)
    refine ⟨pre,issued,p,base,bs,ch,frame.origin last,atPC,frame.cursor cur,frame.descriptor ch fd,?_,?_,?_,start⟩
    · simpa only [frame.regs] using a
    · simpa only [frame.regs] using b
    · simpa only [frame.regs] using n
  · intro _ site pc
    obtain ⟨pre,issued,ch,f,next,b,j,last,atPC,prepared,ready,raw,frames,free⟩ :=
      old.writeWrapper before (frame.owner ▸ site) (frame.ip ▸ pc)
    exact ⟨pre,issued,ch,f,next,b,j,frame.origin last,atPC,prepared,frame.prepared ready,
      by simpa only [rawAt,frame.stream] using raw,by simpa only [framesAt,sessionFrames,frame.stream] using frames,
      fun kind => frame.reply (free kind)⟩
  · intro _ site pc
    exact frame.returnedRead (old.returnedRead before (frame.owner ▸ site) (frame.ip ▸ pc))
  · intro _ site pc
    obtain ⟨finish,ret,f,next,sent⟩ := old.returnedSend before (frame.owner ▸ site) (frame.ip ▸ pc)
    exact ⟨finish,ret,f,next,frame.returnedSend sent⟩
  · intro _ lo hi
    rw [frame.session]
    exact frame.record _ _ _ (old.record before (frame.ip ▸ lo) (frame.ip ▸ hi))
  · intro key site phase
    have cert := old.attested key (frame.owner ▸ site) (frame.session ▸ phase)
    obtain ⟨pre,z,post,raw,doc,split,seen,found,secret⟩ := cert.atResponse
    exact ⟨⟨pre,z,post ++ tail,raw,doc,by simp [split,List.append_assoc],seen,found,secret⟩,
      frame.secret ▸ cert.derived,cert.scalarSize,frame.bytes cert.scalar⟩

end WireInterval
end ProvableZdr.Gate.Proof.Sub.ParkedPid1

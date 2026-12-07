import ProvableZdr.Gate.Contracts.Wire.ReadFrameReply
import ProvableZdr.Gate.Contracts.Wire.ReadFrameControl
import ProvableZdr.Gate.Contracts.Wire.PacketKernel
import ProvableZdr.Gate.Contracts.Wire.PacketSources
import ProvableZdr.Gate.Contracts.Wire.SocketRoute
import ProvableZdr.Gate.Contracts.Wire.Syscall
import ProvableZdr.Gate.Proof.Network

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs LinuxUserPrelude

set_option quotPrecheck false
local notation "NextFrame" => privconst% ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame
local notation "nextAppend" => privconst% ProvableZdr.Gate.Contracts.Wire.PacketSources ProvableZdr.Gate.Contracts.Wire.next_append
local notation "foldBytes" => privconst% ProvableZdr.Gate.Contracts.Wire.PacketSources ProvableZdr.Gate.Contracts.Wire.fold_bytes

private theorem read_nsm {m h e c} (old : NSMRequestsOk m (history h) (rxAt m h))
    (empty : (m.nsm.observe e).1 = []) (call : e.call = some c) (nr : c.nr = 0) :
    NSMRequestsOk m (history (h ++ [e])) (rxAt m (h ++ [e])) := by
  have requests : nsmRequests m (history (h ++ [e])) = nsmRequests m (history h) := by
    simp [nsmRequests,empty]
  rcases old with none | ⟨n,key,pk,challengeAt,keyAt,derived,one⟩
  · exact .inl (requests.trans none)
  have prefixFrames : (rxAt m h).frames <+: (rxAt m (h ++ [e])).frames := by
    unfold rxAt history received
    simp only [List.filterMap_append,List.foldl_append]
    rw [foldBytes _ (List.foldl _ _ _)]
    exact records_prefix _ _
  obtain ⟨suffix,append⟩ := prefixFrames
  have unchanged : (rxAt m (h ++ [e])).draws = (rxAt m h).draws := by
    simp [rxAt,received,List.filterMap_append,call,nr,bind,Option.bind,guard,failure,Alternative.failure]
  refine .inr ⟨n,key,pk,?_,by simpa only [sk,unchanged] using keyAt,derived,requests.trans one⟩
  unfold challenge at challengeAt ⊢
  cases first : NextFrame .attest 1 (rxAt m h).frames with
  | none => simp [first,bind,Option.bind] at challengeAt
  | some pair =>
    obtain ⟨f,rest⟩ := pair
    rw [← append,nextAppend _ suffix first]
    simpa [first,bind,Option.bind] using challengeAt

/-- Linux facts about a read and its copyout. The filesystem frame covers
file-backed bytes, allowing the read to write the private receive buffer. -/
structure ReadKernelFrame (e : Edge) : Prop where
  output : e.events.filterMap installed.vsock.output = []
  nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests
  files : FileSystemUnchanged e.before e.after
  tty : ∀ tid, e.after.external.tty? tid = e.before.external.tty? tid
  sockets : EngineSocketFree e.after
  signals : Cleanup.Pid1SignalsQuiet e.after.external
  process : Pid1ProcessFacts e.after.external
  kvm : VM.NoKvm e.after.external
  taskKeys : ∀ t, t ∈ e.after.external.tasks → t ∈ e.before.external.tasks
  groupKeys : ∀ g, g ∈ e.after.external.processes → g ∈ e.before.external.processes
  low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte e.after a = none

/-- Backward read history and the measured processor state at the wrapper.
The phase, memory cuts, child lifetime and kill cuts follow from the read. -/
structure ReadSuccessor (h : List Edge) (e : Edge) (w : Cursor) : Prop where
  control : ReadControl e.after
  wire : WireRefinement installed (h ++ [e]) e.after w
  attempts : AttemptRefinement installed (history (h ++ [e]))
  machine : Control.MachineControl (h ++ [e]) e.after

private theorem read_no_exec {e : Edge} {c} (call : e.call = some c) (read : c.nr = 0)
    (t : Tid) : executed e t = false := by
  cases d : e.decision <;> simp [executed,d]
  cases cur : e.before.external.current with
  | none => simp
  | some tid =>
    by_cases eq : tid = t
    · subst t
      cases pending : e.before.external.pendingSyscall? tid with
      | none => simp [Edge.call,d,cur,pending] at call
      | some p =>
        have found : e.before.external.task? tid = some p.task := Option.get_mem p.present
        have ph := p.pending
        have off : p.task.phase ≠ .exec := by
          intro ex
          change p.task.phase.syscallEntry?.isSome = true at ph
          simp [ex,Task.Phase.syscallEntry?] at ph
        simp [Edge.call,d,cur,pending] at call
        subst c
        have nr : Engine.syscallNumber p.entry.context ≠ 59 := by
          intro isExec
          change (Engine.syscallNumber p.entry.context).toNat = 0 at read
          rw [isExec] at read
          contradiction
        simp [found,off]
        split
        · rename_i isExec; exact (nr isExec).elim
        · rfl
    · simp [eq]

/-- At a classified session read, derive the complete one-edge effect,
including the parser, unchanged wire plan, and the old attestation transcript. -/
theorem readHeaderBody {h s w d u es c} (inv : Invariant installed h s w) (hist : h ≠ [])
    (site : siteAt h s = .readFrame) (reading : Receiving (monAt installed h).session.phase)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (second : (socketHistory installed (history h)).creations = 2)
    (kernel : ReadKernelFrame ⟨s,d,u,es⟩) (reply : ReadReplyData h ⟨s,d,u,es⟩ c)
    (source : ReadSuccessor h ⟨s,d,u,es⟩ w) :
    let e := Edge.mk s d u es
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] ∧
      ReadTrace e c (monAt installed h).session (monAt installed (h ++ [e])).session := by
  let e := Edge.mk s d u es
  have silent := nsm_silent (e := e) kernel.nsm
  have noNsm := congrArg Prod.fst silent
  obtain ⟨trace,valid⟩ := read_reply_trace inv hist site reading call pid nr kernel.output silent reply
  change e.call = some c at call
  obtain ⟨cuts,kill,life⟩ := source.control.cuts inv call pid nr kernel.taskKeys kernel.groupKeys
    (trace.pending_after reading) kernel.low
  have refined : Refinement installed (h ++ [e]) e.after w :=
    ⟨fun _ => source.wire,source.attempts,source.machine,kill,life⟩
  have out : e.events.filterMap installed.vsock.output = [] := kernel.output
  have obs : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut,out]
  have raw := congrArg (fun ops => (channels ops).session) obs
  have parsed : framesAt installed (h ++ [e]) = framesAt installed h := congrArg records raw
  have plan : planned installed (h ++ [e]) w = planned installed h w := by simp only [planned,parsed]
  have prior : ¬OverflowSeen h := by
    intro seen
    have terminal := (inv.endpoint.overflow seen).1
    generalize ph : (monAt installed h).session.phase = phase at reading terminal
    cases reading <;> contradiction
  have noOverflow : ¬OverflowSeen (h ++ [e]) := by
    rintro ⟨z,member,late⟩
    rcases List.mem_append.mp member with past | last
    · exact prior ⟨z,past,late⟩
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨other,_,atCall,_,num,_⟩ := late
      obtain rfl := Option.some.inj (call.symm.trans atCall)
      omega
  have shape : ModelFileShape s.external.fileSystem := by
    cases inv.reached with
    | boot => contradiction
    | @snoc before start dec _ ev _ _ => exact shape_after (inv.edges ⟨start,dec,s,ev⟩ (by simp)).files
  have edge : EdgeFacts installed e := by
    refine ⟨onlyModelFile_of_frame shape kernel.files,inv.endpoint.sockets,kernel.sockets,?_,?_,?_⟩
    · intro tid
      unfold ttyWritten
      rw [kernel.tty]
      cases e.before.external.tty? tid <;> simp
    · intro other same
      obtain rfl := Option.some.inj (call.symm.trans same)
      exact read_permitted pid nr
    · intro tid ran
      rw [read_no_exec call nr] at ran
      contradiction
  have sockets : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    unfold socketHistory
    rw [List.foldl_append]
    change (List.foldl _ (socketHistory installed (history h)) [e]) = _
    simp only [List.foldl_cons,List.foldl_nil,call,nr,second,pid,out]
    rfl
  obtain ⟨count,socketOK,chOK,connects,heartbeat,echo⟩ := inv.endpoint.channels
  have channel : ChannelFacts installed (h ++ [e]) :=
    ⟨by simpa [List.filter_append,call,nr] using count,sockets ▸ socketOK,obs ▸ chOK,
      obs ▸ connects,obs ▸ heartbeat,obs ▸ echo⟩
  have bytes : (rawAt installed (h ++ [e])).toList <+:
      (planned installed (h ++ [e]) w).flatMap (fun f => f.encode.toList) := by
    rw [show rawAt installed (h ++ [e]) = rawAt installed h from raw,plan]
    exact inv.endpoint.bytes
  exact ⟨⟨edge,⟨cuts,tailSource_quiet inv.endpoint.tail parsed raw,channel,valid,
    bytes,
    read_nsm inv.endpoint.nsm noNsm call nr,kernel.sockets,fun seen => (noOverflow seen).elim,
    refined,kernel.signals,kernel.process,kernel.kvm⟩,packet_sources_extend ..,fun seen => (prior seen).elim,
    plan ▸ .keep rfl rfl,
    inv.index_of_keep plan (.noSent plan (.of_nonwrite call (by omega)))⟩,plan,noNsm,trace⟩

end ProvableZdr.Gate.Contracts.Wire

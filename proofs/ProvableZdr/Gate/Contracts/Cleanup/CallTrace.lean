import ProvableZdr.Gate.Proof.Engine

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser

/-- Trace projections carried by a silent cleanup syscall. The after-state
may have changed descriptors, file contents, a wait status, or the clock. -/
structure CleanupCallTrace (h : List Edge) (w : Cursor) (e : Edge) : Prop where
  sources : SameSources (rxAt installed h) (rxAt installed (h ++ [e]))
  tail : TailSource installed (h ++ [e]) w.tail
  channels : ChannelFacts installed (h ++ [e])
  bytes : (rawAt installed (h ++ [e])).toList <+:
    (planned installed (h ++ [e]) w).flatMap (fun f => f.encode.toList)
  nsm : NSMRequestsOk installed (history (h ++ [e])) (rxAt installed (h ++ [e]))
  plan : planned installed (h ++ [e]) w = planned installed h w
  requests : (installed.nsm.observe e).1 = []

theorem cleanup_call_trace {h s w d u es c} (inv : Invariant installed h s w)
    (call : (Edge.mk s d u es).call = some c) (nr : c.nr ∈ [2,3,34,61,62,230])
    (silent : es.filterMap installed.vsock.output = [])
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    CleanupCallTrace h w ⟨s,d,u,es⟩ := by
  let e := Edge.mk s d u es
  change e.call = some c at call
  change e.events.filterMap installed.vsock.output = [] at silent
  have ns := nsm_silent (e := e) log
  have read : c.nr ≠ 0 := by rintro zero; simp [zero] at nr
  have draw : c.nr ≠ 318 := by rintro random; simp [random] at nr
  have sock : c.nr ≠ 41 := by rintro socket; simp [socket] at nr
  have same : SameSources (rxAt installed h) (rxAt installed (h ++ [e])) := by
    simp [SameSources,rxAt,received,call,read,draw,ns,List.filterMap_append,guard,bind,Option.bind,failure,Alternative.failure]
  have ops : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut,silent]
  have raw : rawAt installed (h ++ [e]) = rawAt installed h := congrArg (fun o => (channels o).session) ops
  have plan : planned installed (h ++ [e]) w = planned installed h w := by
    unfold planned framesAt sessionFrames
    rw [ops]
  have hist : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    simp [socketHistory,List.foldl_append,call,sock,read,silent,Id.run]; rfl
  have chans : ChannelFacts installed (h ++ [e]) := by
    refine ⟨?_,hist ▸ inv.endpoint.channels.sockets,?_,?_,?_,?_⟩
    · simpa [List.filter_append,call,sock] using inv.endpoint.channels.count
    all_goals rw [ops]
    · exact inv.endpoint.channels.channel
    · exact inv.endpoint.channels.connects
    · exact inv.endpoint.channels.heartbeat
    · exact inv.endpoint.channels.echo
  refine ⟨same,tailSource_quiet inv.endpoint.tail (congrArg records raw) raw,chans,?_,
    same_nsm same (congrArg Prod.fst ns) inv.endpoint.nsm,plan,congrArg Prod.fst ns⟩
  rw [raw,plan]; exact inv.endpoint.bytes

end ProvableZdr.Gate.Proof.Cleanup

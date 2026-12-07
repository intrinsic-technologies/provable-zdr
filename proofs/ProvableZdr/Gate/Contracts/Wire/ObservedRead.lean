import ProvableZdr.Gate.Contracts.Wire.Input
import ProvableZdr.Gate.Proof.Network

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- An actual session read that returns EINTR preserves the entire installed monitor. -/
theorem observed_read_retry {e : Edge} {c : Call} {ch : SessionFd} (a : Monitor) (fd : SessionFd.call ch installed e c)
    (call : e.call = some c) (parent : c.tid = pid1) (read : c.nr = 0)
    (result : c.result = some (-4)) (quiet : e.events = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    observe installed a e = a := by
  obtain ⟨s,d,u,es⟩ := e
  change es = [] at quiet
  subst es
  obtain ⟨_,_,file,atFd,_,peer⟩ := fd
  have ns := nsm_silent (e := ⟨s,d,u,[]⟩) log
  unfold observe
  simp only [call, Option.bind_some, atFd, peer, ns, List.filterMap_nil, List.forIn'_nil,
    List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, parent, read, result,
    Id.run, bind, pure, forIn]
  simp
  split <;> rfl

/-- Positive bytes recovered from the read buffer enter the frozen session parser.
This includes the read that completes the header or the body and changes phase. -/
theorem observed_read_bytes {e : Edge} {c : Call} {ch : SessionFd} (a : Monitor) (fd : SessionFd.call ch installed e c)
    (call : e.call = some c) (parent : c.tid = pid1) (read : c.nr = 0)
    {ret : Int} (result : c.result = some ret) (positive : 0 < ret)
    {b : ByteArray} (bytes : returnedBytes e c c.args.arg2 = some b)
    (receiving : Receiving a.session.phase) (quiet : e.events = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (observe installed a e).session = step a.session (.wire b) := by
  obtain ⟨s,d,u,es⟩ := e
  change es = [] at quiet
  subst es
  obtain ⟨_,_,file,atFd,_,peer⟩ := fd
  have ns := nsm_silent (e := ⟨s,d,u,[]⟩) log
  have retry : (ret == -4) = false := beq_eq_false_iff_ne.mpr (by omega)
  unfold observe
  simp only [call, Option.bind_some, atFd, peer, ns, List.filterMap_nil, List.forIn'_nil,
    List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, parent, read, result, retry,
    Int.not_le.mpr positive, bytes, Id.run, bind, pure, forIn]
  simp
  cases old : a.session.phase <;> rw [old] at receiving <;> cases receiving
  all_goals
    conv => lhs; arg 1; whnf
    simp only [old]
    repeat' first | rfl | split

/-- The archived CALL supplies the live session socket for an accepted read or
its later resumption. Positive completions feed the bytes read back from the
actual caller buffer, including on the edge that completes the frame. -/
theorem reached_read_bytes {h s w d u es c ret b}
    (inv : Invariant installed h s w) (nonempty : h ≠ []) (owner : siteAt h s = .readFrame)
    (call : (Edge.mk s d u es).call = some c) (parent : c.tid = pid1) (read : c.nr = 0)
    (result : c.result = some ret) (positive : 0 < ret)
    (bytes : returnedBytes ⟨s,d,u,es⟩ c c.args.arg2 = some b)
    (receiving : Receiving (monAt installed h).session.phase) (quiet : es = [])
    (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    (monAt installed (h ++ [⟨s,d,u,es⟩])).session =
      step (monAt installed h).session (.wire b) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,fd,_⟩ := (inv.endpoint.refined.wire nonempty).reading
    d u es c owner call parent read
  have seen := observed_read_bytes (monAt installed h) fd call parent read result positive
    bytes receiving quiet log
  simpa only [monAt, monitor, history, List.foldl_append, List.foldl_cons, List.foldl_nil] using seen

end ProvableZdr.Gate.Contracts.Wire

import ProvableZdr.Gate.Proof.Engine
import ProvableZdr.Gate.LinuxLemmas.Socket

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser

/-- The two boot read loops share a syscall wrapper. Neither the regular marker
file nor the port-9000 peer supplies bytes to the framed port-5000 input. This
also applies to failures, blocked calls and partial reads. -/
theorem boot_read_sources {h : List Edge} {e : Edge} {c : Call} {f : OpenFile}
    (call : e.call = some c) (read : c.nr = 0) (parent : c.tid = pid1)
    (file : e.callFile c = some f)
    (route : f.target = .file 6 ∨ installed.vsock.peer e.before f = some (3,9000))
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    SameSources (rxAt installed h) (rxAt installed (h ++ [e])) := by
  have noRead : (installed.vsock.peer e.before f == some (3,5000)) = false := by
    rcases route with regular | heartbeat
    · have noPeer : installed.vsock.peer e.before f = none := by
        rw [LinuxLemmas.peer_eq, regular]; rfl
      rw [noPeer]; rfl
    · rw [heartbeat]; decide
  have apart := beq_eq_false_iff_ne.mp noRead
  have ns := nsm_silent log
  simp [SameSources,rxAt,received,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,call,read,parent,file,apart,ns,
    guard,bind,Option.bind,failure,Alternative.failure]

/-- Sends use the measured heartbeat channel; opening the marker or NSM
device supplies no session input. Only a submitted NSM request can contribute
a response through the NSM observer. -/
theorem boot_send_open_sources {h : List Edge} {e : Edge} {c : Call}
    (call : e.call = some c) (nr : c.nr = 1 ∨ c.nr = 2)
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    SameSources (rxAt installed h) (rxAt installed (h ++ [e])) ∧
    installed.nsm.observe e = ([],[]) := by
  have silent := nsm_silent log
  refine ⟨?_,silent⟩
  rcases nr with nr | nr <;>
    simp [SameSources,rxAt,received,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,call,nr,silent,guard,bind,Option.bind,
      failure,Alternative.failure]

/-- The descriptor-control calls cannot supply framed bytes, a random draw
or an NSM response when the device log is unchanged. -/
theorem socket_control_sources {h : List Edge} {e : Edge} {c : Call}
    (call : e.call = some c) (nr : c.nr = 41 ∨ c.nr = 42 ∨ c.nr = 3)
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    SameSources (rxAt installed h) (rxAt installed (h ++ [e])) := by
  have empty := nsm_silent log
  rcases nr with n | n | n <;>
    simp [SameSources,rxAt,received,List.filterMap_append,List.filterMap_cons,
      List.filterMap_nil,call,n,empty,guard,bind,Option.bind,failure,Alternative.failure]

/-- PID 1 contributes no child stdout, and an edge without exit events
contributes no process endings. These complete the five-field received
equality used by the shared non-emitting classification. -/
theorem boot_parent_received {h : List Edge} {e : Edge}
    (inputs : SameSources (rxAt installed h) (rxAt installed (h ++ [e])))
    (actor : e.actor = some pid1)
    (noExit : e.events.filterMap (fun ev => match ev with
      | .exit pid status => some (pid,status)
      | _ => none) = []) :
    rxAt installed (h ++ [e]) = rxAt installed h := by
  have out : (rxAt installed (h ++ [e])).stdout = (rxAt installed h).stdout := by
    simp [rxAt,received,List.filterMap_append,actor,guard,bind,Option.bind,
      failure,Alternative.failure]
  have endings : (rxAt installed (h ++ [e])).endings = (rxAt installed h).endings := by
    simp only [rxAt,received,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact (congrArg (fun xs => (rxAt installed h).endings ++ xs) noExit).trans (List.append_nil _)
  obtain ⟨frames,draws,nsm⟩ := inputs
  generalize next : rxAt installed (h ++ [e]) = b at frames draws nsm out endings ⊢
  generalize prev : rxAt installed h = a at frames draws nsm out endings ⊢
  cases a; cases b
  congr

end ProvableZdr.Gate.Proof.Boot

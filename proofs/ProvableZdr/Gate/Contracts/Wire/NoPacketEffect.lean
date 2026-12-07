import ProvableZdr.Gate.Contracts.Wire.FirstReadyBlocked
import ProvableZdr.Gate.Contracts.Wire.ReadyMachine
import ProvableZdr.Gate.Contracts.Wire.KillHistory
import ProvableZdr.Gate.Contracts.Wire.SocketRoute

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- A PID 1 write with no emitted events retains its wire plan and socket
history. Only its task-specific cuts and monitor fields depend on the outcome. -/
theorem no_packet_attempt_effect {h e c w pre issued old ch f next b i}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b i)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1)
    (actor : e.actor = some pid1) (empty : e.events = []) (kernel : PacketKernelUpdate e.before e.after)
    (valid : (monAt installed (h ++ [e])).valid = (monAt installed h).valid)
    (attempts : AttemptRefinement installed (history (h ++ [e])))
    (cuts : MachineCuts installed (h ++ [e]) e.after w) (wire : WireRefinement installed (h ++ [e]) e.after w)
    (machine : Control.MachineControl (h ++ [e]) e.after) (kill : KillCut installed (h ++ [e]) e.after)
    (life : ChildLifetime (h ++ [e]) e.after) (full : Pid1Entries.Reply.NoFullWrite installed e f) :
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  have frame := packet_kernel_facts inv.endpoint kernel
  have silent := nsm_silent (e := e) frame.nsm
  have input : rxAt installed (h ++ [e]) = rxAt installed h := by
    simp [rxAt,received,List.filterMap_append,call,write,actor,empty,silent,bind,Option.bind,guard,failure,Alternative.failure]
  have obs : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut,empty]
  have raw : rawAt installed (h ++ [e]) = rawAt installed h := congrArg (fun out => (channels out).session) obs
  have parse : framesAt installed (h ++ [e]) = framesAt installed h := congrArg records raw
  have plan : planned installed (h ++ [e]) w = planned installed h w := by simp only [planned,parse]
  have chHistory : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    have ops : e.events.filterMap installed.vsock.output = [] := by rw [empty]; rfl
    unfold socketHistory
    rw [List.foldl_append]
    generalize List.foldl _ _ h = past
    simp only [List.foldl_cons,List.foldl_nil,call,write,ops,show ((1 : Nat) == 41) = false by decide,
      show ((1 : Nat) == 0) = false by decide,Bool.false_and,Bool.false_eq_true,ite_false,List.forIn_nil]
    rfl
  have chans : ChannelFacts installed (h ++ [e]) := by
    obtain ⟨count,sockets,valid,connects,heartbeat,echo⟩ := inv.endpoint.channels
    exact ⟨by simpa [List.filter_append,call,write] using count,chHistory ▸ sockets,obs ▸ valid,obs ▸ connects,
      obs ▸ heartbeat,obs ▸ echo⟩
  refine ⟨⟨first_packet_edge_facts inv p kernel call pid write,⟨cuts,tailSource_quiet inv.endpoint.tail parse raw,chans,
    valid.trans inv.endpoint.monitor,?_,?_,frame.sockets,?_,
    ⟨fun _ => wire,attempts,machine,kill,life⟩,frame.quiet,frame.process,frame.kvm⟩,packet_sources_extend ..,
    first_packet_overflow inv p,plan ▸ .keep rfl rfl,
    inv.index_of_keep plan (.of_wire p (.inl plan) (fun _ _ => full))⟩,plan,congrArg Prod.fst silent⟩
  · simpa only [raw,plan] using inv.endpoint.bytes
  · rw [input]; simpa [NSMRequestsOk,nsmRequests,silent] using inv.endpoint.nsm
  · intro ⟨past,mem,overflow⟩
    rcases List.mem_append.mp mem with prior | last
    · have paused := (inv.endpoint.overflow ⟨past,prior,overflow⟩).1
      rw [p.phase] at paused; contradiction
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨other,_,lookup,_,nr,_⟩ := overflow
      obtain rfl := Option.some.inj (call.symm.trans lookup); omega

theorem no_packet_effect {h e c w pre issued old ch f next b i}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b i)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1)
    (actor : e.actor = some pid1) (empty : e.events = []) (kernel : PacketKernelUpdate e.before e.after)
    (valid : (monAt installed (h ++ [e])).valid = (monAt installed h).valid)
    (stable : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts)
    (cuts : MachineCuts installed (h ++ [e]) e.after w) (wire : WireRefinement installed (h ++ [e]) e.after w)
    (machine : Control.MachineControl (h ++ [e]) e.after) (kill : KillCut installed (h ++ [e]) e.after)
    (life : ChildLifetime (h ++ [e]) e.after) (full : Pid1Entries.Reply.NoFullWrite installed e f) :
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  have frame := packet_kernel_facts inv.endpoint kernel
  have off (n : Nat) (neq : 1 ≠ n) : ∀ d, e.call = some d → d.tid = pid1 → d.nr ≠ n := by
    intro d same _
    obtain rfl := Option.some.inj (call.symm.trans same)
    exact write ▸ neq
  have notPid (tid : Tid) (lt : 1 < tid.val) : tid ≠ pid1 := by rintro rfl; exact (by decide : ¬1 < pid1.val) lt
  have attempts : AttemptRefinement installed (history (h ++ [e])) := by
    apply Successor.attempts_quiet_syscall inv.endpoint.refined.attempts rfl stable
      (off _ (by decide)) (off _ (by decide)) (Successor.sinkRead_none_of_nr (off _ (by decide)))
    · intro tid lt
      cases d : e.decision <;> simp [executed,d]
      have cur : e.before.external.current = some pid1 := by simpa [Edge.actor,d] using actor
      simp [cur,Ne.symm (notPid tid lt)]
    · intro tid lt
      cases d : e.decision <;> simp [childSelected,d]
      all_goals simp_all [Edge.actor] <;> exact Ne.symm (notPid tid lt)
    · exact empty
    · exact fun tid lt => frame.peers tid (notPid tid lt)
    · exact fun tid _ => frame.groups _
  exact no_packet_attempt_effect inv p call pid write actor empty kernel valid attempts cuts wire machine kill life full

end ProvableZdr.Gate.Contracts.Wire

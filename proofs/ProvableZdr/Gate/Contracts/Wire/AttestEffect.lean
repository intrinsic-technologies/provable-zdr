import ProvableZdr.Gate.Contracts.Wire.PacketSources
import ProvableZdr.Gate.Proof.Successor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

local macro "keyPrefix" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Gate.Contracts.Wire.PacketSources `ProvableZdr.Gate.Contracts.Wire.key_append)

/-- Appending a getrandom result preserves a previously selected key.
The socket challenge also survives, so every previously logged NSM
request still has its original witness. -/
theorem attest_draw_nsm_ok {h : List Edge} {e : Edge} {c}
    (old : NSMRequestsOk installed (history h) (rxAt installed h))
    (call : e.call = some c) (nr : c.nr = 318)
    (silent : (installed.nsm.observe e).1 = []) :
    NSMRequestsOk installed (history (h ++ [e])) (rxAt installed (h ++ [e])) := by
  have logs : nsmRequests installed (history (h ++ [e])) = nsmRequests installed (history h) := by
    simp [nsmRequests,silent]
  rcases old with empty | ⟨nonce,key,pk,chosen,secret,encoded,requests⟩
  · exact Or.inl (logs.trans empty)
  · have frames : (rxAt installed (h ++ [e])).frames = (rxAt installed h).frames := by
      simp [rxAt,received,call,nr,guard]
    have draws : (rxAt installed h).draws <+: (rxAt installed (h ++ [e])).draws := by
      unfold rxAt received
      simp only [history,List.filterMap_append]
      exact List.prefix_append ..
    exact Or.inr ⟨nonce,key,pk,by simpa [challenge,frames] using chosen,
      keyPrefix draws secret,encoded,logs.trans requests⟩

/-- An ioctl or getrandom reply preserves attempt refinement when the
monitor retains its attempt array and child task and process entries agree. -/
theorem attest_return_attempts {h : List Edge} {e : Edge} {c}
    (old : AttemptRefinement installed (history h))
    (call : e.call = some c) (nr : c.nr = 16 ∨ c.nr = 318)
    (actor : e.actor = some pid1) (empty : e.events = [])
    (attempts : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts)
    (tasks : ∀ tid : Tid, 1 < tid.val → e.after.external.task? tid = e.before.external.task? tid)
    (procs : ∀ tid : Tid, 1 < tid.val →
      e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId) :
    AttemptRefinement installed (history (h ++ [e])) := by
  have away (n : Nat) (x : 16 ≠ n) (y : 318 ≠ n) :
      ∀ a, e.call = some a → a.tid = pid1 → a.nr ≠ n := by
    intro a found _
    obtain rfl := Option.some.inj (found.symm.trans call)
    rcases nr with h | h <;> rwa [h]
  have nonparent (tid : Tid) (lt : 1 < tid.val) : tid ≠ pid1 := by
    intro eq
    subst tid
    exact (by decide : ¬ 1 < pid1.val) lt
  apply Successor.attempts_quiet_syscall old rfl attempts (away _ (by decide) (by decide))
    (away _ (by decide) (by decide)) (Successor.sinkRead_none_of_nr (away _ (by decide) (by decide))) _ _ empty tasks procs
  · intro tid lt
    cases d : e.decision <;> simp [executed,d]
    have cur : e.before.external.current = some pid1 := by simpa [Edge.actor,d] using actor
    simp [cur,Ne.symm (nonparent tid lt)]
  · intro tid lt
    cases d : e.decision <;> simp [childSelected,d]
    all_goals simp_all [Edge.actor,d] <;> exact Ne.symm (nonparent tid lt)

/-- Build the unchanged wire plan, preserved channel and overflow facts,
and the full effect from the return's machine and attestation witnesses. -/
theorem attest_return_effect {h : List Edge} {e : Edge} {w c}
    (inv : Invariant installed h e.before w)
    (call : e.call = some c) (number : c.nr = 16 ∨ c.nr = 318) (empty : e.events = [])
    (phase : (∃ key, (monAt installed h).session.phase = .nsm key) ∨
      ∃ nonce n, (monAt installed h).session.phase = .drawing nonce n)
    (valid : (monAt installed (h ++ [e])).valid = true)
    (nsm : NSMRequestsOk installed (history (h ++ [e])) (rxAt installed (h ++ [e])))
    (cuts : MachineCuts installed (h ++ [e]) e.after w) (refined : Refinement installed (h ++ [e]) e.after w)
    (edge : EdgeFacts installed e) (quiet : Cleanup.Pid1SignalsQuiet e.after.external)
    (process : Pid1ProcessFacts e.after.external) (kvm : LinuxUserProofs.VM.NoKvm e.after.external) :
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w := by
  have out : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut,empty]
  have raw : rawAt installed (h ++ [e]) = rawAt installed h := congrArg (fun xs => (channels xs).session) out
  have frames : framesAt installed (h ++ [e]) = framesAt installed h := congrArg records raw
  have plan : planned installed (h ++ [e]) w = planned installed h w := by simp only [planned,frames]
  have sock : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    unfold socketHistory
    rw [List.foldl_append]
    generalize List.foldl _ _ h = past
    have noCreate : (c.nr == 41) = false := by rcases number with nr | nr <;> rw [nr] <;> decide
    have noRead : (c.nr == 0) = false := by rcases number with nr | nr <;> rw [nr] <;> decide
    have ops : e.events.filterMap installed.vsock.output = [] := by rw [empty]; rfl
    simp only [List.foldl_cons,List.foldl_nil,call,noCreate,noRead,ops,Bool.false_and,
      Bool.false_eq_true,ite_false,List.forIn_nil]
    rfl
  have channelsOk : ChannelFacts installed (h ++ [e]) := by
    obtain ⟨count,sockets,valid,connects,heartbeat,echo⟩ := inv.endpoint.channels
    refine ⟨?_,sock ▸ sockets,out ▸ valid,out ▸ connects,out ▸ heartbeat,out ▸ echo⟩
    rcases number with nr | nr <;> simpa [List.filter_append,call,nr] using count
  have earlier : ¬ OverflowSeen h := by
    intro seen
    have late := (inv.endpoint.overflow seen).1
    rcases phase with ⟨_,atPhase⟩ | ⟨_,_,atPhase⟩ <;> rw [atPhase] at late <;> contradiction
  have final : ¬ OverflowSeen (h ++ [e]) := by
    rintro ⟨past,mem,bad⟩
    rcases List.mem_append.mp mem with before | last
    · exact earlier ⟨past,before,bad⟩
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨other,_,lookup,_,nr,_⟩ := bad
      obtain rfl := Option.some.inj (call.symm.trans lookup)
      rcases number with n | n <;> omega
  refine ⟨⟨edge,⟨cuts,tailSource_quiet inv.endpoint.tail frames raw,channelsOk,valid,?_,nsm,
    edge.after,fun seen => (final seen).elim,refined,quiet,process,kvm⟩,packet_sources_extend ..,
    fun seen => (earlier seen).elim,plan ▸ .keep rfl rfl,
    inv.index_of_keep plan (.noSent plan (.of_nonwrite call (by rcases number with nr | nr <;> omega)))⟩,plan⟩
  simpa only [raw,plan] using inv.endpoint.bytes

end ProvableZdr.Gate.Contracts.Wire

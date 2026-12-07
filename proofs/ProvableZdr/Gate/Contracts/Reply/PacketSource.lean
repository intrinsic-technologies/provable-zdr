import ProvableZdr.Gate.Contracts.Reply.EdgeCut
import ProvableZdr.Gate.Contracts.Reply.Complete

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate LinuxUser

private theorem quiet_one (base : List (Option Tid × SocketOp)) (t : Option Tid) (op : SocketOp)
    (quiet : t = some pid1 → ∀ id bs, op = .stream id bs → bs = .empty) :
    (channels (base ++ [(t,op)])).session = (channels base).session := by
  unfold channels
  rw [List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil]
  generalize List.foldl _ _ base = st
  cases op with
  | connect => dsimp only; split <;> rfl
  | close => dsimp only; split <;> rfl
  | other | shutdown => rfl
  | stream id bs =>
    by_cases parent : t = some pid1
    · subst t
      have empty := quiet rfl id bs rfl
      subst bs
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      split <;> simp
    · simp [parent,bne_iff_ne]

private theorem quiet_ops (base : List (Option Tid × SocketOp)) (t : Option Tid) (ops : List SocketOp)
    (quiet : t = some pid1 → ∀ id bs, SocketOp.stream id bs ∈ ops → bs = .empty) :
    (channels (base ++ ops.map (t,·))).session = (channels base).session := by
  induction ops generalizing base with
  | nil => simp
  | cons op rest ih =>
    have last := quiet_one base t op (fun parent id bs eq => quiet parent id bs (by simp [eq]))
    have tail := ih (base ++ [(t,op)]) (fun parent id bs mem => quiet parent id bs (List.mem_cons_of_mem _ mem))
    simpa [List.append_assoc] using tail.trans last

theorem prior_to_parent_call {h : List Edge} {e : Edge} {c : Call}
    (source : Proof.Reached Proof.installed h e.before) (seen : e.call = some c) (parent : c.tid = pid1) :
    h ≠ [] := by
  intro empty
  have boot : ∃ b, sBoot Proof.installed gateElf b = some e.before := by
    generalize eqn : e.before = s at source ⊢
    cases source with
    | boot _ loaded => exact ⟨_,loaded⟩
    | snoc => simp at empty
  obtain ⟨_,loaded⟩ := boot
  obtain ⟨t,task,ph⟩ := (Proof.boot_pid1_process loaded).2
  have who := (call_actor seen).trans (congrArg some parent)
  cases dec : e.decision <;> try {solve | simp [Edge.call,dec] at seen}
  case reply =>
    have cur : e.before.external.current = some pid1 := by simpa [Edge.actor,dec] using who
    have nonePending : e.before.external.pendingSyscall? pid1 = none := by
      unfold KernelData.pendingSyscall?
      cases found : e.before.external.taskAt? pid1 with
      | none => rfl
      | some ref =>
        have equal : ref.task = t := by simp [KernelData.TaskAt.task,task]
        simp [cur,equal,ph,Task.Phase.syscallEntry?]
    simp [Edge.call,dec,cur,nonePending] at seen
  case resume tid answers =>
    have id : tid = pid1 := by simpa [Edge.actor,dec] using who
    simp [Edge.call,dec,id,task,ph] at seen

def scanStreams (socket : Option Nat) (peer : Option (Nat × Nat))
    (ops : List SocketOp) (a : Monitor) : Monitor := Id.run do
  let mut a := a
  for op in ops do
    if let .stream id bs := op then
      if a.terminalKill || socket != some id then a := {a with valid := false}
      else if peer == some (3,5000) then a := acceptBytes a bs
      else if peer != some (3,9000) then a := {a with valid := false}
  return a

private theorem scanStreams_valid {socket peer} (ops : List SocketOp) (a : Monitor) :
    (scanStreams socket peer ops a).valid = true →
      a.valid = true ∧ ∀ id bs, .stream id bs ∈ ops → socket = some id := by
  induction ops generalizing a with
  | nil => simp [scanStreams]
  | cons op rest ih =>
    cases op with
    | stream id bs =>
      by_cases mismatch : a.terminalKill = true ∨ socket ≠ some id
      · intro ok
        have bad := (ih {a with valid := false} (by simpa [scanStreams,mismatch] using ok)).1
        contradiction
      · have equal : socket = some id := Classical.byContradiction fun bad => mismatch (.inr bad)
        have extend (ids : ∀ j data, SocketOp.stream j data ∈ rest → socket = some j) :
            ∀ j data, SocketOp.stream j data ∈ .stream id bs :: rest → socket = some j := by
          intro j data member
          rcases List.mem_cons.mp member with head | tail
          · cases head; exact equal
          · exact ids j data tail
        by_cases session : peer = some (3,5000)
        · intro ok
          obtain ⟨before,ids⟩ := ih (acceptBytes a bs) (by simpa [scanStreams,mismatch,session] using ok)
          exact ⟨valid_before_accept before,extend ids⟩
        · by_cases beat : peer ≠ some (3,9000)
          · intro ok
            have bad := (ih {a with valid := false} (by simpa [scanStreams,mismatch,session,beat] using ok)).1
            contradiction
          · intro ok
            obtain ⟨before,ids⟩ := ih a (by simpa [scanStreams,mismatch,session,beat] using ok)
            exact ⟨before,extend ids⟩
    | _ =>
      intro ok
      obtain ⟨before,ids⟩ := ih a (by simpa [scanStreams] using ok)
      exact ⟨before,by simpa using ids⟩

/-- Every stream packet of a valid edge refers to the socket identified
by that edge's real descriptor, including packets from a blocked syscall. -/
theorem stream_socket {m : Model} {h : List Edge} {e : Edge} {id bs}
    (valid : (Proof.monAt m (h ++ [e])).valid = true)
    (mem : SocketOp.stream id bs ∈ e.events.filterMap m.vsock.output) :
    (e.call.bind e.callFile).bind m.vsock.socketId = some id := by
  exact (scanStreams_valid _ _ (valid_before_packets valid)).2 id bs mem

theorem stream_file {m : Model} {h : List Edge} {e : Edge} {id bs}
    (valid : (Proof.monAt m (h ++ [e])).valid = true)
    (actor : e.actor = some pid1)
    (mem : SocketOp.stream id bs ∈ e.events.filterMap m.vsock.output) :
    ∃ c file, e.call = some c ∧ c.tid = pid1 ∧ e.callFile c = some file := by
  have socket := stream_socket valid mem
  cases call : e.call with
  | none => simp [call] at socket
  | some c =>
    cases fd : e.callFile c with
    | none => simp [call,fd] at socket
    | some file => exact ⟨c,file,rfl,Option.some.inj ((call_actor call).symm.trans actor),fd⟩

theorem stream_target {h : List Edge} {e : Edge} {id bs c file}
    (valid : (Proof.monAt Proof.installed (h ++ [e])).valid = true)
    (call : e.call = some c) (fd : e.callFile c = some file)
    (mem : SocketOp.stream id bs ∈ e.events.filterMap Proof.installed.vsock.output) :
    file.target = .socket id := by
  have socket : Proof.installed.vsock.socketId file = some id := by simpa [call,fd] using stream_socket valid mem
  change (match file.target with | .socket n => some n | _ => none) = some id at socket
  cases which : file.target <;> simp_all

end ProvableZdr.Gate.Contracts.Reply

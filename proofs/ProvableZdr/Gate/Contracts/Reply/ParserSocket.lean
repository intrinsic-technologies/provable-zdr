import ProvableZdr.Gate.Contracts.Reply.PacketSource

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

private theorem changed_one {base : List (Option Tid × SocketOp)} {actor op}
    (change : (channels (base ++ [(actor,op)])).session ≠ (channels base).session) :
    ∃ id bs, op = .stream id bs ∧ actor = some pid1 ∧
      (channels base).active.lookup id = some 5000 ∧ bs ≠ .empty := by
  unfold channels at change ⊢
  rw [List.foldl_append] at change
  simp only [List.foldl_cons,List.foldl_nil] at change
  generalize found : List.foldl _ _ base = st at change ⊢
  cases op with
  | connect => dsimp only at change; split at change <;> contradiction
  | close => dsimp only at change; split at change <;> contradiction
  | shutdown | other => exact (change rfl).elim
  | stream id bs =>
    have parent : actor = some pid1 := by
      by_cases who : actor = some pid1
      · exact who
      · simp [who,bne_iff_ne] at change
    subst actor
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at change
    split at change <;> try contradiction
    rename_i linked
    refine ⟨id,bs,rfl,rfl,linked,?_⟩
    rintro rfl
    simp at change

private theorem changed_ops {base : List (Option Tid × SocketOp)} {actor} {ops : List SocketOp}
    (change : (channels (base ++ ops.map (actor,·))).session ≠ (channels base).session) :
    ∃ pre id bs post, ops = pre ++ .stream id bs :: post ∧ actor = some pid1 ∧
      (channels (base ++ pre.map (actor,·))).active.lookup id = some 5000 ∧ bs ≠ .empty := by
  induction ops generalizing base with
  | nil => simp at change
  | cons op rest ih =>
    by_cases head : (channels (base ++ [(actor,op)])).session = (channels base).session
    · have tail : (channels ((base ++ [(actor,op)]) ++ rest.map (actor,·))).session ≠
          (channels (base ++ [(actor,op)])).session := by simpa [List.append_assoc,head] using change
      obtain ⟨pre,id,bs,post,cut,pid,port,positive⟩ := ih tail
      refine ⟨op :: pre,id,bs,post,by simp [cut],pid,?_,positive⟩
      simpa [List.append_assoc] using port
    · obtain ⟨id,bs,sent,pid,port,positive⟩ := changed_one head
      exact ⟨[],id,bs,rest,by simp [sent],pid,by simpa using port,positive⟩

/-- An increase in the session byte stream comes from PID 1, including when
the parser is still inside a reserved frame. -/
theorem actor_of_raw_change {m : Model} {h : List Edge} {e : Edge}
    (changed : rawAt m (h ++ [e]) ≠ rawAt m h) : e.actor = some pid1 := by
  have ops : (channels (vsockOut m.vsock (history h) ++
      (e.events.filterMap m.vsock.output).map (e.actor,·))).session ≠ (channels (vsockOut m.vsock (history h))).session := by
    simpa only [rawAt,vsockOut,history,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using changed
  obtain ⟨_,_,_,_,_,parent,_,_⟩ := changed_ops ops
  exact parent

/-- On the first edge that completes the parsed frame, recover a packet
on the session socket. The lookup includes preceding events on the same edge. -/
theorem parser_session_stream {m : Model} {h : List Edge} {e : Edge} {f : Frame}
    (absent : f ∉ framesAt m h) (present : f ∈ framesAt m (h ++ [e])) :
    ∃ id bs, e.actor = some pid1 ∧ .stream id bs ∈ e.events.filterMap m.vsock.output ∧ bs ≠ .empty ∧
      ∃ pre post, e.events.filterMap m.vsock.output = pre ++ .stream id bs :: post ∧
        (channels (vsockOut m.vsock (history h) ++ pre.map (e.actor,·))).active.lookup id = some 5000 := by
  have changed : rawAt m (h ++ [e]) ≠ rawAt m h := by
    intro same
    have fs : framesAt m (h ++ [e]) = framesAt m h := congrArg records same
    exact absent (fs ▸ present)
  have ops : (channels (vsockOut m.vsock (history h) ++
      (e.events.filterMap m.vsock.output).map (e.actor,·))).session ≠ (channels (vsockOut m.vsock (history h))).session := by
    simpa only [rawAt,vsockOut,history,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using changed
  obtain ⟨pre,id,bs,post,cut,parent,port,positive⟩ := changed_ops ops
  exact ⟨id,bs,parent,by simp [cut],positive,pre,post,cut,port⟩

end ProvableZdr.Gate.Contracts.Reply

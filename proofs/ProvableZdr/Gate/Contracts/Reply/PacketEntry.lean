import ProvableZdr.Gate.Contracts.Reply.ParentDispatch
import ProvableZdr.Gate.Contracts.Reply.WriteEntry

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- Both a pending syscall and its blocked retry retain the original entry. -/
def SavedEntry (s : KernelState) (entry : SyscallEntry) : Prop :=
  ∃ task, s.external.task? pid1 = some task ∧
    (task.phase = .syscall entry ∨ ∃ reason, task.phase = .blocked entry reason)

/-- The last edge introducing this saved entry. Identical registers in an
older invocation do not join the two intervals across a user-mode return. -/
structure EntryInterval (h : List Edge) (entry : SyscallEntry) (pre : List Edge)
    (first : Edge) (rest : List Edge) : Prop where
  split : h = pre ++ first :: rest
  step : Engine.step P first.before first.decision = .next first.after first.events
  before : ¬ SavedEntry first.before entry
  after : SavedEntry first.after entry
  continuous : ∀ e ∈ rest, SavedEntry e.before entry ∧ SavedEntry e.after entry

/-- A saved entry at a reached state has a last introducing edge. -/
theorem entry_interval {h s entry} (reach : Reached installed h s) (saved : SavedEntry s entry) :
    ∃ pre first rest, EntryInterval h entry pre first rest := by
  induction reach with
  | boot _ loaded =>
    obtain ⟨t,found,user⟩ := (boot_pid1_process loaded).2
    obtain ⟨u,lookup,phase⟩ := saved
    obtain rfl := Option.some.inj (lookup.symm.trans found)
    rw [user] at phase
    rcases phase with pending | ⟨_,blocked⟩ <;> contradiction
  | @snoc hist k d u es _ ran ih =>
    let e : Edge := ⟨k,d,u,es⟩
    by_cases old : SavedEntry k entry
    · obtain ⟨pre,first,rest,r⟩ := ih old
      refine ⟨pre,first,rest ++ [e],by simp [r.split,e,List.append_assoc],r.step,r.before,r.after,?_⟩
      intro x mem
      rcases List.mem_append.mp mem with earlier | last
      · exact r.continuous _ earlier
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨old,saved⟩
    · exact ⟨hist,e,[],rfl,ran,old,saved,by simp⟩

/-- Recover the actual saved entry and its entire uninterrupted lifetime for
either a directly issued packet or a packet on a blocked write's resume. -/
theorem packet_entry {h e c w} (inv : Invariant installed h e.before w)
    (dispatch : ParentDispatch e c) :
    ∃ entry pre first rest, EntryInterval h entry pre first rest ∧ UsesWriteEntry e entry ∧
      c.nr = (Engine.syscallNumber entry.context).toNat ∧ c.args = Engine.syscallArguments entry.context := by
  cases dispatch with
  | reply _ ref _ dec pending nr args handler done =>
    obtain ⟨task,phase,selected⟩ := Attempt.ref_task ref
    obtain ⟨pre,first,rest,r⟩ := entry_interval inv.reached ⟨_,task,.inl phase⟩
    exact ⟨_,pre,first,rest,r,.reply selected dec ref pending rfl,nr,args⟩
  | resume _ t entry wait _ dec task phase nr args handler kernel events =>
    obtain ⟨pre,first,rest,r⟩ := entry_interval inv.reached ⟨_,task,.inr ⟨_,phase⟩⟩
    exact ⟨entry,pre,first,rest,r,.resume dec t task phase,nr,args⟩

end ProvableZdr.Gate.Contracts.Reply

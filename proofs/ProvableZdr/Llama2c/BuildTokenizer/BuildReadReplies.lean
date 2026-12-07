import ProvableZdr.Llama2c.BuildTokenizer.BuildReply

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- A permitted non-open syscall describes every completion recorded for this reply. -/
theorem syscallReply {s : KernelState} {number : BitVec 64} {answers} {P : Syscalls.RawArguments → Prop}
    (made : MadeCall s number P) (allowed : ∀ args, P args → Spec.Llama2c.ttyArgsOk number.toNat args=true)
    (other : number.toNat≠Spec.Llama2c.SYS_open) : replyRule (s,.reply answers) := by
  intro pair member
  change pair∈((Ladder.completedSyscall Spec.P s answers).map (s,·)).toList at member
  obtain ⟨call,record,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp member)
  obtain ⟨tid,ref,_,num,valid⟩ := made
  have task : s.external.task? tid=some ref.task := TaskAt.lookup ref.toTaskAt
  have phase {t : Task.Phase} (h : t.syscallEntry?.isSome=true) : t=.syscall (t.syscallEntry?.get h) := by
    cases t <;> first | rfl | contradiction
  have at_ : ref.task.phase=.syscall ref.entry := phase ref.pending
  unfold Ladder.completedSyscall at record
  simp only [Option.bind_eq_bind,ref.selected,task,at_,Option.bind_some,Option.pure_def] at record
  split at record <;> try contradiction
  split at record <;> try contradiction
  split at record <;> try contradiction
  split at record <;> try contradiction
  all_goals
    cases record
    refine ⟨ref.selected,rfl,?_,?_⟩
    · change Spec.Llama2c.ttyArgsOk _ _=true
      simpa only [←num,syscallNumber_eq] using allowed _ valid
    · intro eq; apply False.elim; apply other
      simpa only [←num,syscallNumber_eq] using eq

/-- A callback's only recorded event is its actual read or readv, with
    the permission proof attached to the same pending syscall arguments. -/
theorem callbackReplies {a o log} (post : ReadFile.Post a o log) : SafeLog log := by
  obtain ⟨_,_,before,answers,tid,raw,out,m,v,file,rfl,_,_,made,_⟩ := post
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  by_cases one : word a.caller.args 2=1
  · rw [ite_eq_left one] at made
    apply syscallReply made _ (by decide)
    intro args h
    rw [show (0:BitVec 64).toNat=0 by decide]
    simpa only [ite_eq_left one] using h.2.2.2
  · rw [ite_eq_right one] at made
    apply syscallReply made _ (by decide)
    intro args h
    rw [show (19:BitVec 64).toNat=19 by decide]
    simpa only [ite_eq_right one] using h.2.2.2

theorem readHistorySafe {c n m log} (h : Fread.History c n m log) : SafeLog log := by
  induction h with
  | start b => intro r hr; exact (List.not_mem_nil hr).elim
  | next past step _ ih => exact safeAppend ih (callbackReplies step.result)

/-- All recorded completions in any positive-size fread, including its
    zero-count exit arm, are permitted by the frozen syscall specification. -/
theorem readReplies {c o log} (post : Fread.regularSpec.post c o log) : SafeLog log := by
  cases post.2.1 with
  | full past _ => exact readHistorySafe past
  | sticky past _ _ _ => exact readHistorySafe past
  | stopped past _ step _ _ _ => exact safeAppend (readHistorySafe past) (callbackReplies step.result)

end ProvableZdr.Llama2c.BuildTokenizer.Build

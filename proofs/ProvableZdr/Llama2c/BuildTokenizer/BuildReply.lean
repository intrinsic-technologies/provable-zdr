import ProvableZdr.Llama2c.BuildTokenizer.BuildPlan

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open LinuxUser

private theorem currentOfRecord {s ans c} (h : Ladder.completedSyscall Spec.P s ans=some c) :
    s.external.current=some c.tid := by
  cases cur : s.external.current with
  | none => simp [Ladder.completedSyscall,cur] at h
  | some tid =>
    simp only [Ladder.completedSyscall,cur,Option.bind_eq_bind,Option.bind_some] at h
    obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> first | contradiction | exact congrArg (fun y : Ladder.Syscall => some y.tid) (Option.some.inj h)

/-- Convert a callee's recorded syscall permissions to the ordered release
    reply rule. The recorded tid is taken from the real pre-reply machine. -/
theorem safeOfAllowed {rs : Log} {tid : Tid} (allowed : ∀ e∈rs, ∀ answers, e.2=.reply answers →
    ∀ c, Ladder.completedSyscall Spec.P e.1 answers=some c → Spec.Llama2c.TtyCallOk tid e.1 c) : SafeLog rs := by
  intro r hr p hp
  obtain ⟨s,d⟩ := r
  cases d <;> simp only [callAt,List.not_mem_nil] at hp
  rename_i ans
  cases record : Ladder.completedSyscall Spec.P s ans with
  | none => simp [record] at hp
  | some call =>
    simp [record] at hp
    subst p
    have good := allowed (s,.reply ans) hr ans rfl call record
    exact ⟨currentOfRecord record,good.1 ▸ good⟩

theorem safeAppend {a b : Log} (first : SafeLog a) (next : SafeLog b) : SafeLog (a++b) := by
  intro r h
  rcases List.mem_append.mp h with ha | hb
  · exact first r ha
  · exact next r hb

end ProvableZdr.Llama2c.BuildTokenizer.Build

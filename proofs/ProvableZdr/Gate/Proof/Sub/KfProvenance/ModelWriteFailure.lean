import ProvableZdr.Gate.Proof.Files.ModelHistory
import ProvableZdr.Gate.Contracts.Reply.MonitorWindow

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser
open ProvableZdr.Gate.Proof.Files
open ProvableZdr.Gate.Contracts.Reply (cls)

set_option quotPrecheck false
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

private theorem failed_write_done {a : Monitor} {e : Edge} {c : Call} {f : OpenFile} {n : Int}
    (acct : Acct a) (ok : (observe installed a e).valid = true)
    (seen : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : e.callFile c = some f) (target : f.target = .file 7)
    (result : c.result = some n) (nonpositive : n ≤ 0) (noRetry : n ≠ -4) :
    stage (observe installed a e).session = .done := by
  obtain ⟨next,gen,bad | ⟨⟨kw,keys,j,phase⟩,actual | ⟨i,q,_,found,actual⟩⟩⟩ :=
    observe_model_write installed a e seen pid nr file target result
  · rw [ok] at bad; cases bad
  · rw [actual] at ok ⊢
    have fields : (FileStep next e c n).valid = false ∨ FileStep next e c n = Feed next (.fileResult false) := by
      rw [Contracts.Attempt.fileStep_def]
      have sameFile : (OpenTarget.file 7 != OpenTarget.file 7) = false := by decide
      by_cases zeroArg : c.args.arg3 = 0#64
      · simp [Id.run,phase,file,target,sameFile,nr,noRetry,zeroArg]; exact .inl rfl
      by_cases negative : n < 0
      · simp [Id.run,phase,file,target,sameFile,nr,noRetry,zeroArg,negative] <;> exact .inr rfl
      · obtain rfl : n = 0 := by omega
        simp [Id.run,phase,file,target,sameFile,nr,zeroArg]; exact .inl rfl
    rcases fields with bad | neg
    · rw [ok] at bad; cases bad
    · rw [neg,(Contracts.Reply.feed_eff _ _).1]
      exact step_failed phase
  · rw [actual] at ok
    have valid := (requestStep_eff next q e c n).2.1 ok
    obtain ⟨nextAcct,_⟩ := stored_gen acct gen valid
    have classAt : stage next.session = .writing j := by rw [stage,phase]; rfl
    obtain ⟨_,_,_,_,_,_,empty⟩ := nextAcct.writing j classAt
    have bound := (Array.getElem?_eq_some_iff.mp found).1
    omega

/-- A nonpositive, non-EINTR model write cannot precede a valid writing state.
The monitor rejects zero writes and moves a negative result into its terminal stage. -/
theorem no_writing_after_failed_model_write {pre : List Edge} {e : Edge} {tail : List Edge}
    {c f n kw keys j} (seen : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : e.callFile c = some f) (target : f.target = .file 7)
    (result : c.result = some n) (nonpositive : n ≤ 0) (noRetry : n ≠ -4)
    (valid : (monAt installed (pre ++ e :: tail)).valid = true)
    (writing : (monAt installed (pre ++ e :: tail)).session.phase = .writing kw keys j) : False := by
  let h := pre ++ e :: tail
  have found : h[pre.length]? = some e := by simp [h]
  have prefixOK := Contracts.Reply.valid_prefix (m := installed) (pre := pre) (suffix := e :: tail) valid
  have nextOK := Contracts.Reply.valid_prefix (m := installed) (pre := pre ++ [e]) (suffix := tail)
    (by simpa only [List.append_assoc,List.singleton_append] using valid)
  have afterOK : (observe installed (monAt installed pre) e).valid = true := by
    simpa [monAt,monitor,List.foldl_append] using nextOK
  have doneStage := failed_write_done (acct_history pre prefixOK) afterOK seen pid nr file target
    result nonpositive noRetry
  have doneAt : cls (Contracts.Reply.monK h (pre.length+1)).session.phase = .done := by
    rw [(Contracts.Reply.monK_snoc found).2.2.1]
    have preAt : Contracts.Reply.monK h pre.length = monAt installed pre := by simp [Contracts.Reply.monK,h]
    rw [preAt]
    cases cl : cls (observe installed (monAt installed pre) e).session.phase <;>
      simp_all only [stage,Stage.of,reduceCtorEq]
  have doneEnd := Contracts.Reply.done_mono h (k' := h.length) (by simp [h]) doneAt
  rw [Contracts.Reply.monK_all] at doneEnd
  change cls (monAt installed (pre ++ e :: tail)).session.phase = .done at doneEnd
  rw [writing] at doneEnd
  cases doneEnd

end ProvableZdr.Gate.Proof.Sub.KfProvenance

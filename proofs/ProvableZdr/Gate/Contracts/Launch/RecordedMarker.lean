import ProvableZdr.Gate.Contracts.Attempt.History

namespace ProvableZdr.Gate.Proof.MarkerHistory
open Spec Spec.Gate LinuxUser

/-- The actual fork and the later successful read of this attempt's status
byte. The fork partition excludes waits for earlier child incarnations. -/
theorem recorded_read_with_prior {model : Model} {tr : Trace} {last} {i : Nat} {q : Spec.Gate.Attempt} {tid : Tid} {byte : UInt8}
    (boot : Contracts.Attempt.BootPrefix model tr.edges last)
    (calls : Contracts.Attempt.PermittedCalls model tr.edges) (outcomes : Contracts.Attempt.ChildOutcome model)
    (index : (monitor model tr).attempts[i]? = some q) (emitted : q.emittedReply.isSome = true)
    (child : q.child = some tid) (marker : q.marker = some (octets [byte])) :
    ∃ (prior : List Edge) (fork : Edge) (tail : List Edge) (c : Call) (status : PipeId)
      (j : Nat) (read : Edge) (reader : Call) (file : OpenFile),
      attemptEdges tr q = prior ++ fork :: tail ∧ fork.call = some c ∧ c.tid = pid1 ∧
      c.nr = 57 ∧ c.result = some (Int.ofNat tid.val) ∧ 1 < tid.val ∧ q.pipes[2]? = some status ∧ tail[j]? = some read ∧
      read.call = some reader ∧ reader.tid = pid1 ∧ reader.nr = 0 ∧ reader.args.arg3 ≠ 0 ∧
      read.callFile reader = some file ∧ file.target = .pipe status ∧ reader.result = some 1 ∧
      returnedBytes read reader reader.args.arg2 = some (octets [byte]) ∧
      ∀ x ∈ prior, ∀ c, x.call = some c → c.tid = pid1 → c.nr ≠ 61 := by
  obtain ⟨status,_,_,pipe,_,_⟩ := Contracts.Attempt.marker_read_of_record index marker
  obtain ⟨pre,fork,tail,c,split,issued,who,nr,result,big,_,_,quiet,_⟩ :=
    outcomes boot calls i q tid status index emitted child pipe
  obtain ⟨p,j,e,pipe',atRead,reader,file,seen,pid,zero,capacity,opened,target,bytes⟩ :=
    Contracts.Attempt.marker_read_after_fork index marker split issued nr quiet
  have same : p = status := Option.some.inj (pipe'.symm.trans pipe)
  subst p
  have count : reader.result = some 1 := Contracts.Attempt.returned_count bytes
  exact ⟨pre,fork,tail,c,status,j,e,reader,file,split,issued,who,nr,result,big,pipe,atRead,seen,pid,zero,
    capacity,opened,target,count,bytes,fun x hx c hc pid => (quiet x hx c hc pid).1⟩

end ProvableZdr.Gate.Proof.MarkerHistory

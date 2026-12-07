import ProvableZdr.Gate.Proof.Sub.ChildExecPath.StringsRun

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra

abbrev nativeInput := privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.input

private theorem lifted_run {α : Type} {op : SysM α} {c last : Context} {x : α}
    (done_ : op.run c = .ok (x,last)) :
    ((liftM op : ExceptT Errno SysM α).run).run c = .ok (.ok x,last) := by
  change (do let (value,last) ← op.run c; pure (Except.ok value,last)) = _
  rw [done_]; rfl

private theorem lifted_stop {α : Type} {op : SysM α} {c : Context} {err : Stop}
    (done_ : op.run c = .error err) :
    ((liftM op : ExceptT Errno SysM α).run).run c = .error err := by
  change (do let (value,last) ← op.run c; pure (Except.ok value,last)) = _
  rw [done_]; rfl

/-- The native input read of the gate call refuses with `E2BIG`, stops (a growth gap that
`mayFail` selects, or the reply), or reads the gate's input; the kernel is unchanged. -/
theorem NativeVectors.input_run {k sp} (v : NativeVectors k sp) (c : Context) (kernel : c.kernel = k)
    (stackLimit : Nat) (mayFail : Nat → Bool) : ∃ last, last.kernel = k ∧
    ((nativeInput pathBytes argvBase 0x4070d8 stackLimit mayFail).run.run c = .ok (.error .E2BIG,last) ∨
     (∃ err, (nativeInput pathBytes argvBase 0x4070d8 stackLimit mayFail).run.run c = .error err) ∨
     (nativeInput pathBytes argvBase 0x4070d8 stackLimit mayFail).run.run c = .ok (.ok Llama2c.input,last)) := by
  have argv := v.argv_read c kernel
  have env := v.env_read c kernel
  let limit := Loader.argumentLimit stackLimit
  let reserved := Loader.argumentPointerBytes argumentAddresses.reverse.length 0
  let budget := min (limit-reserved) (max (stackLimit / Loader.pageSize * Loader.pageSize) Loader.pageSize - 8)
  unfold nativeInput
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.input))))
  -- The two pointer reads leave the context intact.
  simp only [copy_bind_ok _ argv,copy_bind_ok _ env]
  simp only [List.length_nil]
  by_cases tight : limit ≤ reserved
  · dsimp only [limit,reserved] at tight
    exact ⟨c,kernel,.inl (by rw [ite_eq_left tight]; rfl)⟩
  · dsimp only [limit,reserved] at tight
    rw [ite_eq_right tight]
    by_cases small : budget < pathBytes.length+1
    · dsimp only [budget,limit,reserved] at small
      exact ⟨c,kernel,.inl (by rw [ite_eq_left small]; rfl)⟩
    · dsimp only [budget,limit,reserved] at small
      rw [ite_eq_right small]
      by_cases grows : mayFail (pathBytes.length+1) = true
      · exact ⟨c,kernel,.inr (.inl ⟨_,by rw [if_pos grows]; rfl⟩)⟩
      · rw [if_neg grows]
        -- The `E2BIG` answer of `get_arg_page` only reads the reply.
        cases asked : (readIfNext (.error .E2BIG)).run c with
        | error err =>
          exact ⟨c,kernel,.inr (.inl ⟨err,copy_bind_stop _ (lifted_stop asked)⟩)⟩
        | ok pair =>
          obtain ⟨next,last⟩ := pair
          have kept : last.kernel = k := (LinuxLemmas.Execve.Reads.readIfNext _ asked).trans kernel
          refine ⟨last,kept,?_⟩
          simp only [copy_bind_ok _ (lifted_run asked)]
          cases next with
          | true => exact .inl rfl
          | false =>
            have empty : (nativeStrings [] (budget-(pathBytes.length+1)) (pathBytes.length+1) mayFail).run.run last =
                .ok (.ok ([],budget-(pathBytes.length+1),pathBytes.length+1),last) := rfl
            dsimp only [budget,limit,reserved,nativeStrings] at empty
            simp only [Bool.false_eq_true,ite_false,↓reduceIte,copy_bind_ok _ empty]
            let order := (List.finRange 12).reverse
            have addresses : order.map argAddress = argumentAddresses.reverse := by decide +kernel
            have texts : order.reverse.map argText = Llama2c.releaseArgv := by decide +kernel
            have strings := v.strings order last kept (budget-(pathBytes.length+1)) (pathBytes.length+1) mayFail
            rw [addresses,texts] at strings
            rcases strings with refused | ⟨err,stop⟩ | ⟨⟨rem,used⟩,loaded⟩
            · exact .inl (copy_bind_error _ refused)
            · exact .inr (.inl ⟨err,copy_bind_stop _ stop⟩)
            · right; right
              apply Eq.trans (copy_bind_ok _ loaded)
              simp only [show Llama2c.releaseArgv.isEmpty = false by decide,Bool.false_and,Bool.false_eq_true,
                ite_false,↓reduceIte]
              rw [show pathBytes = "/engine".toUTF8.toList by decide +kernel]
              rfl

/-- A run of the native input read that does not stop leaves the kernel, and gives `E2BIG` or the
gate's input. -/
theorem NativeVectors.input_read {k sp} (v : NativeVectors k sp) (c : Context) (kernel : c.kernel = k)
    (stackLimit : Nat) (mayFail : Nat → Bool) {result : Except Errno Loader.Input} {last : Context}
    (ran : (nativeInput pathBytes argvBase 0x4070d8 stackLimit mayFail).run.run c = .ok (result,last)) :
    last.kernel = k ∧ (result = .error .E2BIG ∨ result = .ok Llama2c.input) := by
  obtain ⟨last',same,failed | ⟨err,stop⟩ | success⟩ := v.input_run c kernel stackLimit mayFail
  · rw [failed] at ran; cases ran; exact ⟨same,.inl rfl⟩
  · rw [stop] at ran; cases ran
  · rw [success] at ran; cases ran; exact ⟨same,.inr rfl⟩

/-- The successful loader read has the concrete input selected by the gate.

Once the actual exec read has returned `.ok`, the `E2BIG` branches are impossible, so the twelve
pointer reads and their string copies determine the loader input. The arguments are explicit
here because this lemma is also usable at the `ExecRead` boundary without importing that
record. -/
theorem NativeVectors.input_of_read {k sp} (v : NativeVectors k sp) (c : Context)
    (kernel : c.kernel = k) {path : List UInt8} {argv env : Nat} {stackLimit : Nat}
    {mayFail : Nat → Bool} {input : Loader.Input} {last : Context}
    (path_eq : path = pathBytes) (argv_eq : argv = argvBase) (env_eq : env = 0x4070d8)
    (fetched : (nativeInput path argv env stackLimit mayFail).run.run c =
      .ok (.ok input,last)) :
    input = Llama2c.input := by
  rw [path_eq, argv_eq, env_eq] at fetched
  rcases (v.input_read c kernel stackLimit mayFail fetched).2 with failed | success
  · cases failed
  · exact Except.ok.inj success

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

import P256.Proofs.Field.Inverse.SafeGcd.Core
import P256.Proofs.Field.Inverse.SafeGcd.Path
import P256.Proofs.Field.Inverse.Value

namespace P256.Proofs.Field.Inverse.SafeGcd.Core
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
open X86Proofs.Refine X86Proofs.PreVMRefine Prelude P256.Proofs.Program
open P256.Spec.Operations P256.Spec.Program.Routines Standards.SECG.ECC
open P256.Proofs.SecretKeyFromBytes.Scalar

/-- The arithmetic result belongs to the first machine return to the inverse
wrapper. Any enclosing runner that reaches that same state obtains the ABI result. -/
theorem nested_return [Bindings] {s : RamState} {outer : ReturnBoundary} {z : Nat}
    (pre : SafeGcdPre s outer) (returnWord : (returnBoundary s).rip = 0x11411e)
    (input : MontgomeryAt s (s.regValue .rsi) z) :
    ∃ n t, Returns (returnBoundary s) n s t ∧
      (∀ {k}, Advances outer k s t → CalleeResult s t outer 40 704) ∧
      (z ≠ 0 → MontgomeryAt t (s.regValue .rdi) (Curve.inverse domain.p z)) ∧
      t.external[s.regValue .rdi+32]? = some (if z = 0 then 0 else 1) := by
  have outside : ReturnOutside (returnBoundary s) Machine.fnCode :=
    outside_coreCode (.inr (by rw [returnWord]; decide))
  obtain ⟨n,t,run,ready,post,words,choice,readable,mx,fc⟩ := outcome (code := Machine.fnCode)
    (initial := s) (fr := Input.activation s) (controls := s) (p := Input.inputs s) (fun _ h => h)
    (Input.entry_ready pre) pre.rip (RamWriteFrame.refl _ _) outside (Input.entry_atoms pre)
  have atReturn : AtBoundary (returnBoundary s) t := ⟨post.rip,Value.eq_bits post.rsp⟩
  have bytes := Correction.Execution.output_nat256 words (readable.sub (Nat.le_refl _)
    (by change (s.regValue .rdi).toNat+32 ≤ (s.regValue .rdi).toNat+33; omega))
  obtain ⟨conditions,modulus,argument,scale⟩ := Input.inputs_conditions pre input.2
    (Nat.mod_lt _ Projective.Algebra.modulus_pos)
  refine ⟨n,t,run.resolve_left (fun h => h.2 atReturn),fun run => Output.result_of_post pre ⟨_,run⟩ ready post mx fc,?_,?_⟩
  · intro nz
    have product := Arithmetic.result_product (Input.inputs s) conditions modulus
      (by rw [argument]; exact montgomery_input_positive input.1 nz)
    rw [Support.packed_limbs,modulus,argument,scale] at product
    exact montgomery_result input.1 nz bytes product
  · by_cases hz : z = 0
    · subst z
      have arg : Shared.Arithmetic.argument (Input.inputs s) = 0 := by simpa using argument
      exact Output.byte_at readable (choice.trans (Arithmetic.resultChoice_zero (Input.inputs s) arg))
    · rw [ite_eq_right hz]
      exact Output.byte_at readable (choice.trans (Arithmetic.resultChoice_one (Input.inputs s) conditions modulus
        (by rw [argument]; exact montgomery_input_positive input.1 hz)))

/-- The enclosing and nested runners take the same machine steps through the
first return, which carries both the callee frame and its arithmetic result. -/
theorem returnPath [Bindings] {s : RamState} {outer : ReturnBoundary} {z : Nat}
    (pre : SafeGcdPre s outer) (returnWord : (returnBoundary s).rip = 0x11411e)
    (input : MontgomeryAt s (s.regValue .rsi) z) :
    ∃ n t, ReturnPath (returnBoundary s) outer n s t ∧ CalleeResult s t outer 40 704 ∧
      (z ≠ 0 → MontgomeryAt t (s.regValue .rdi) (Curve.inverse domain.p z)) ∧
      t.external[s.regValue .rdi+32]? = some (if z = 0 then 0 else 1) := by
  obtain ⟨_,t,done,abi,value,flag⟩ := nested_return pre returnWord input
  obtain ⟨last,endState,_⟩ := execution_correct pre
  obtain ⟨_,outerPath⟩ := endState.execution
  have start : ¬ AtBoundary (returnBoundary s) s := by
    rintro ⟨ip,_⟩
    rw [pre.rip,returnWord] at ip
    contradiction
  obtain ⟨n,path⟩ := path_of_return start done outerPath ⟨endState.rip,endState.rsp⟩
  exact ⟨n,t,path,abi path.advances,value,flag⟩

/-- The five panic continuations cannot occur in the raw prefix before the
first return. Each would cause the same deterministic runner to stop early
when used as an alternative return boundary. -/
theorem excludes_panic [Bindings] {s t : RamState} {outer : ReturnBoundary} {j : Nat}
    (pre : SafeGcdPre s outer) (returnWord : (returnBoundary s).rip = 0x11411e)
    (upto : Advances (returnBoundary s) j s t) : t.RIP.toNat ∉ panicContinuations := by
  intro panic
  let forbidden : ReturnBoundary := ⟨t.RIP,stackPtr t⟩
  have different (q : Nat) (hq : q ∈ panicContinuations) : q ≠ 0x111b70 ∧ q ≠ 0x11411e := by
    simp only [panicContinuations,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
  have away : ReturnOutside forbidden Machine.fnCode := by
    intro x hx eq
    have clear := (mem_coreCode.mp hx).2.2.2
    change x.1 = t.RIP at eq
    have same := congrArg BitVec.toNat eq
    rcases clear t.RIP.toNat panic with before | after <;> omega
  have retNe : (Input.activation s).ret ≠ forbidden.rip := by
    change (returnBoundary s).rip ≠ t.RIP
    rw [returnWord]
    intro eq
    exact (different _ panic).2 (congrArg BitVec.toNat eq.symm)
  obtain ⟨_,u,exec,_,post,_⟩ := advances (code := Machine.fnCode) (initial := s) (fr := Input.activation s)
    (controls := s) (p := Input.inputs s) (fun _ h => h) (Input.entry_ready pre) pre.rip (RamWriteFrame.refl _ _)
    away (.inl retNe) (Input.entry_atoms pre)
  apply prefix_avoids (forbidden := forbidden) (by
    intro ⟨ip,_⟩
    rw [pre.rip,returnWord] at ip
    contradiction) (by
    intro ⟨ip,_⟩
    change s.RIP = t.RIP at ip
    exact (different _ panic).1 (congrArg BitVec.toNat (ip.symm.trans pre.rip))) exec
    ⟨post.rip,Value.eq_bits post.rsp⟩ upto ⟨rfl,rfl⟩

end P256.Proofs.Field.Inverse.SafeGcd.Core

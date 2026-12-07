import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadClosure

/-! No block of the 13 `fread` closure functions lies in a closed dead set.
    A Boolean greatest-fixpoint filter over the block labels is sound for
    `DeadBlock`, and the kernel evaluates it to the empty list. As a result
    every running closure thread satisfies `Permits` statically, without a
    returning walk. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Mallocng.ScratchDepth.Interior ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.BuildTokenizer.Machine

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-! ### Boolean mirrors of `DeadTerm`, `DeadBody`, `DeadAfter` -/

def termB (T : Nat → Bool) {n : Nat} : Terminator Target Target.sig Reg.count n → Bool
  | .br ⟨.local k, _⟩ => T k
  | .condBr _ ⟨.local k₁, _⟩ ⟨.local k₂, _⟩ => T k₁ && T k₂
  | .switchBr _ cases => cases.all (fun p => match p.2.target with | .local k => T k | _ => false)
  | .call ⟨.trap, _⟩ ⟨.local _, _, _, _⟩ => true
  | _ => false

def bodyB (T : Nat → Bool) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp op _ next => if isCutOp op then true else bodyB T next
  | _, .terminate tr => termB T tr

def afterB (T : Nat → Bool) : Nat → {n : Nat} → Body KernelData n → Bool
  | 0, _, body => bodyB T body
  | c + 1, _, .letOp _ _ next => afterB T c next
  | _ + 1, _, .terminate _ => false

theorem termB_of {S : Nat → Prop} {T : Nat → Bool} (h : ∀ k, S k → T k = true) {n : Nat}
    {tr : Terminator Target Target.sig Reg.count n} (d : DeadTerm S tr) : termB T tr = true := by
  cases tr with
  | br e =>
    obtain ⟨lbl, args⟩ := e
    cases lbl with
    | «local» k => exact h k d
    | _ => exact d.elim
  | condBr c e₁ e₂ =>
    obtain ⟨l₁, a₁⟩ := e₁
    obtain ⟨l₂, a₂⟩ := e₂
    cases l₁ with
    | «local» k₁ =>
      cases l₂ with
      | «local» k₂ =>
        show (T k₁ && T k₂) = true
        rw [h k₁ d.1, h k₂ d.2]; rfl
      | _ => exact d.elim
    | _ => exact d.elim
  | switchBr i cases =>
    show cases.all _ = true
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨k, hk, hs⟩ := d p hp
    rw [hk]
    exact h k hs
  | call callee cont =>
    obtain ⟨lbl, args⟩ := callee
    obtain ⟨tgt, kept, arity, guard⟩ := cont
    cases lbl <;> cases tgt <;> first | rfl | exact d.elim
  | switchCall _ _ _ => exact d.elim
  | ret _ _ => exact d.elim

theorem bodyB_of {S : Nat → Prop} {T : Nat → Bool} (h : ∀ k, S k → T k = true) {n : Nat}
    {body : Body KernelData n} (d : DeadBody S body) : bodyB T body = true := by
  induction body with
  | letOp op operands next ih =>
    simp only [DeadBody] at d
    simp only [bodyB]
    split at d
    · rename_i hcut; simp [hcut]
    · rename_i hcut; simp [hcut]; exact ih d
  | terminate tr => exact termB_of h d

theorem afterB_of {S : Nat → Prop} {T : Nat → Bool} (h : ∀ k, S k → T k = true) {c n : Nat}
    {body : Body KernelData n} (d : DeadAfter S c body) : afterB T c body = true := by
  induction c generalizing n body with
  | zero => exact bodyB_of h d
  | succ c ih =>
    cases body with
    | letOp op operands next => exact ih d
    | terminate tr => exact d.elim

/-! ### Greatest-fixpoint filter -/

section Filter
variable (F : Func KernelData)

def deadIn (D : List Nat) (j : Nat) : Bool := !(F.blocks j).isSome || D.contains j

def blockDeadB (T : Nat → Bool) (j : Nat) : Bool :=
  match F.blocks j with
  | none => true
  | some body => afterB T ((F.counts j).dropLast.sum) body

def deadStep (D : List Nat) : List Nat := D.filter (blockDeadB F (deadIn F D))

def deadIter : Nat → List Nat → List Nat
  | 0, D => D
  | k + 1, D => deadIter k (deadStep F D)

def presentLabels (N : Nat) : List Nat := (List.range N).filter (fun b => (F.blocks b).isSome)

variable {F}

theorem deadStep_covers {S : Nat → Prop} (dead : DeadSet F S) {D : List Nat}
    (cov : ∀ j, S j → deadIn F D j = true) : ∀ j, S j → deadIn F (deadStep F D) j = true := by
  intro j hj
  cases found : F.blocks j with
  | none => simp [deadIn, found]
  | some body =>
    have inD : D.contains j = true := by
      have := cov j hj
      simpa [deadIn, found] using this
    have ok : blockDeadB F (deadIn F D) j = true := by
      unfold blockDeadB
      rw [found]
      exact afterB_of cov (dead j hj body found)
    simp only [deadIn, found, Option.isSome_some, Bool.not_true, Bool.false_or, deadStep,
      List.contains_iff_mem, List.mem_filter]
    simp only [List.contains_iff_mem] at inD
    exact ⟨inD, ok⟩

theorem deadIter_covers {S : Nat → Prop} (dead : DeadSet F S) :
    ∀ (k : Nat) {D : List Nat}, (∀ j, S j → deadIn F D j = true) →
      ∀ j, S j → deadIn F (deadIter F k D) j = true := by
  intro k
  induction k with
  | zero => intro D cov; exact cov
  | succ k ih => intro D cov; exact ih (deadStep_covers dead cov)

/-- If the filter empties, no present block is dead. -/
theorem noDead_of_check (N : Nat) (past : ∀ b, N ≤ b → F.blocks b = none) (K : Nat)
    (check : deadIter F K (presentLabels F N) = []) :
    ∀ b, (F.blocks b).isSome = true → ¬ DeadBlock F b := by
  rintro b present ⟨S, dead, hb⟩
  have base : ∀ j, S j → deadIn F (presentLabels F N) j = true := by
    intro j _
    cases found : F.blocks j with
    | none => simp [deadIn, found]
    | some body =>
      have lt : j < N := by
        apply Nat.lt_of_not_ge
        intro ge
        rw [past j ge] at found
        contradiction
      simp [deadIn, presentLabels, found, lt]
  have := deadIter_covers dead K base b hb
  rw [check] at this
  simp [deadIn, present] at this

end Filter

/-! ### The 13 closure functions -/

local macro "no_dead" sym:str fn:ident place:ident past:ident n:num : tactic => `(tactic|
  (have known : image.entry $sym = some ⟨$fn, $place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   intro e found
   cases Option.some.inj (known.symm.trans found)
   exact noDead_of_check $n ($past $place) 40 (by decide +kernel)))

/-- No present block of any `fread` closure function is dead. -/
theorem freadNoDead : ∀ f, freadMember f → ∀ e, image.entry f = some e →
    ∀ b, (e.func.blocks b).isSome = true → ¬ DeadBlock e.func b := by
  intro f hf
  simp only [freadMember, freadClosureNames, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · no_dead "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past 1
  · no_dead "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past 15
  · no_dead "__stdio_read" Fn.__stdio_read.fn place___stdio_read Fn.__stdio_read.blocks_past 15
  · no_dead "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past 17
  · no_dead "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past 7
  · no_dead "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past 4
  · no_dead "__toread" Fn.__toread.fn place___toread Fn.__toread.blocks_past 6
  · no_dead "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past 8
  · no_dead "fread" Fn.fread.fn place_fread Fn.fread.blocks_past 22
  · no_dead "memchr" Fn.memchr.fn place_memchr Fn.memchr.blocks_past 24
  · no_dead "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past 8
  · no_dead "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past 8
  · no_dead "string_read" Fn.string_read.fn place_string_read Fn.string_read.blocks_past 6

/-- Every thread at a registered block of the `fread` closure is permitted. -/
theorem freadPermits {root t s} (active : ThreadAt instrs root t s) :
    Permits (layout freadClosure) t := by
  intro member reach e found
  obtain ⟨e', found', ⟨body, registered⟩, _⟩ := active
  have same := Option.some.inj (found'.symm.trans found)
  subst e'
  have present : (e.func.blocks t.label).isSome = true := by rw [registered]; rfl
  have notDead := freadNoDead t.fn member e found t.label present
  refine ⟨notDead, ?_⟩
  rcases layoutClassifies freadClosure _ e found t.label member reach present with live | neut | ep | dead
  · exact .inl live
  · exact .inr (.inl neut)
  · exact .inr (.inr ep)
  · exact (notDead dead).elim

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

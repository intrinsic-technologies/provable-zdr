import X86Proofs.VM.Preserve
import ProvableZdr.Llama2c.Basic.Sites
import ProvableZdr.Llama2c.Musl.Fmt.StrtodAtof

/-! # The x87 cut sites are never reached on the `atof("0")` run

The generator replaces each of the 141 x87 instructions it does not lift by a `cut`
operation, which is stuck (`OpOn.eval_of_isCut`). `Fmt.Strtod.atof_within`
proves that the run from atof's entry completes. This module turns that into an
explicit statement: no thread the run reaches holds a block body whose operation
composition contains a cut, and every cut site of `Img.cutSites` in the chain's
functions (`decfloat`, `__floatscan`; `atof`, `strtod`, `strtox` and `__shlim`
have none) is such a block. So none of the 82 x87 sites in these functions
executes, including all those other than the two live transfers at 0x40d09d
and 0x40c134. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Cuts
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The operation composition of a block contains a cut. -/
def hasCut {σ : Type} : {n : Nat} → Body σ n → Bool
  | _, .letOp op _ next => op.isCut || hasCut next
  | _, .terminate _ => false

/-- A block with a cut on its composition is stuck: every operation before the cut
either is stuck itself or leads to the cut. -/
theorem eval_hasCut (code : X86.UserProcess.CodeMap) : {n : Nat} → (body : Body KernelData n) →
    hasCut body = true → ∀ (scope : CFG.Values Value n) (store : KernelData),
    body.eval (dialect code) scope store = .stuck
  | _, .letOp op operands next, h, scope, store => by
    simp only [hasCut, Bool.or_eq_true] at h
    simp only [Block.eval]
    rcases h with h | h
    · rw [dialect_eval, OpOn.eval_of_isCut code h]
    · cases e : (dialect code).eval op (scope.select operands) store with
      | none => rfl
      | some r => obtain ⟨v, s⟩ := r; exact eval_hasCut code next h _ _
  | _, .terminate t, h, _, _ => by simp [hasCut] at h

/-- A thread whose remaining body has a cut does not finish its block. -/
theorem blockStep_hasCut {w : Thread KernelData} {F : Func KernelData} (hF : image.func w.fn = some F)
    (h : hasCut w.cursor.body = true) : w.blockStep image = .stuck := by
  rw [Thread.blockStep_of_func hF]
  change Thread.transfer image w.fn w.label w.stack (w.cursor.body.eval (dialect image.code) w.cursor.scope
    w.cursor.store) = _
  rw [eval_hasCut _ _ h _ _]
  rfl

/-- Instruction steps are deterministic: a shorter run is a prefix of a longer one. -/
theorem stepsPrefix {img : Image KernelData} {n m : Nat} {t u u' : Thread KernelData}
    (h : StepsN img n t u) (h' : StepsN img m t u') (le : n ≤ m) : StepsN img (m - n) u u' := by
  induction h generalizing m u' with
  | zero => simpa using h'
  | @succ n a b c hs rest ih =>
    cases h' with
    | zero => omega
    | @succ m' _ b' _ hs' rest' =>
      rw [hs] at hs'
      cases hs'
      have := ih rest' (by omega)
      simpa [show m' + 1 - (n + 1) = m' - n by omega] using this

/-- Every thread on a completed run steps on: none is stuck. -/
theorem ExecWithin.never_stuck {img : Image KernelData} {B : Nat} {t : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count} (run : ExecWithin img B t o) {n : Nat} {w : Thread KernelData}
    (hw : StepsN img n t w) : w.step img ≠ .stuck := by
  obtain ⟨k, u, -, hs, hu⟩ := run
  intro stuck
  by_cases le : n ≤ k
  · have rest := stepsPrefix hw hs le
    generalize k - n = j at rest
    cases rest with
    | zero => rw [stuck] at hu; cases hu
    | succ h _ => rw [stuck] at h; cases h
  · have rest := stepsPrefix hs hw (by omega)
    have pos : 0 < n - k := by omega
    generalize n - k = j at rest pos
    cases rest with
    | zero => omega
    | succ h _ => rw [hu] at h; cases h

/-- No thread on a completed run holds a block with a cut. -/
theorem ExecWithin.never_cut {B : Nat} {t : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count} (run : ExecWithin image B t o) {n : Nat} {w : Thread KernelData}
    (hw : StepsN image n t w) : hasCut w.cursor.body = false := by
  cases hc : hasCut w.cursor.body
  · rfl
  · exfalso
    cases hF : image.func w.fn with
    | none =>
      apply ExecWithin.never_stuck run hw
      unfold Thread.step; rw [hF]
    | some F =>
      obtain ⟨k, u, -, hs, hu⟩ := stepsN_blockStep w hF
      rw [blockStep_hasCut hF hc] at hu
      exact ExecWithin.never_stuck run (hw.trans hs) hu

/-- **No cut on the `atof("0")` run.** From atof's entry, under the release
precondition, the run returns `+0.0` and no thread it reaches is about to run a
block with a cut, so no unlifted x87 instruction executes. -/
theorem atof_never_cut (c : Call) (args : Regs) (m : KernelData) (pre : Strtod.atofSpec.pre c args m) :
    ∃ t o, Thread.enterFn image "atof" args m [] = some t ∧ ExecWithin image 282 t o ∧
      Strtod.atofSpec.post c o ∧ ∀ n w, StepsN image n t w → hasCut w.cursor.body = false := by
  obtain ⟨t, o, ent, run, post⟩ := Strtod.atof_within c args m pre
  exact ⟨t, o, ent, run, post, fun _ _ hw => ExecWithin.never_cut run hw⟩

/-- The functions `atof("0")` runs. -/
def chain : List Sym := ["atof", "strtod", "strtox", "__shlim", "__floatscan", "decfloat"]

/-- A block of a function, looked up, has a cut on its composition. -/
def blockHasCut (F : Func KernelData) (b : Nat) : Bool :=
  match F.blocks b with
  | some body => hasCut body
  | none => false

theorem chain_sites_length : (Img.cutSites.filter (fun s => decide (s.fn ∈ chain))).length = 82 := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- Every cut site the frozen image lists in these functions is a decfloat or
`__floatscan` block whose composition has a cut. -/
theorem chain_sites_cut :
    (Img.cutSites.filter (fun s => decide (s.fn ∈ chain))).all (fun s =>
      (s.fn == "decfloat" && blockHasCut (Fn.decfloat.ir place_decfloat) s.block) ||
      (s.fn == "__floatscan" && blockHasCut (Fn.__floatscan.ir place___floatscan) s.block)) = true := by
  decide +kernel

theorem site_cut {site : CutSite} (hs : site ∈ Img.cutSites) (hc : site.fn ∈ chain) :
    ∃ F body, image.func site.fn = some F ∧ F.blocks site.block = some body ∧ hasCut body = true := by
  have all := List.all_eq_true.mp chain_sites_cut site (List.mem_filter.mpr ⟨hs, by simpa using hc⟩)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at all
  rcases all with ⟨hf, hb⟩ | ⟨hf, hb⟩
  · rw [hf]; unfold blockHasCut at hb
    split at hb
    · rename_i body hbody; exact ⟨_, body, Decfloat.lookup, hbody, hb⟩
    · cases hb
  · rw [hf]; unfold blockHasCut at hb
    split at hb
    · rename_i body hbody; exact ⟨_, body, Floatscan.lookup, hbody, hb⟩
    · cases hb

/-- **None of the 82 x87 cut sites in atof, strtod, strtox, `__shlim`,
`__floatscan` and decfloat is entered on the `atof("0")` run.** A thread that
enters a block has that block as its body (`Thread.enter_of_func`). -/
theorem atof_avoids_cut_sites (c : Call) (args : Regs) (m : KernelData) (pre : Strtod.atofSpec.pre c args m) :
    ∃ t o, Thread.enterFn image "atof" args m [] = some t ∧ ExecWithin image 282 t o ∧
      Strtod.atofSpec.post c o ∧
      ∀ n (v : Regs) (body : Body KernelData) (m' : KernelData) stack site, site ∈ Img.cutSites →
        site.fn ∈ chain → ∀ F, image.func site.fn = some F → F.blocks site.block = some body →
        ¬ StepsN image n t ⟨site.fn, site.block, 0, ⟨v, body, m'⟩, stack⟩ := by
  obtain ⟨t, o, ent, run, post, never⟩ := atof_never_cut c args m pre
  refine ⟨t, o, ent, run, post, fun n v body m' stack site hs hc F hF hb hw => ?_⟩
  obtain ⟨F', body', hF', hb', cut⟩ := site_cut hs hc
  rw [hF] at hF'; cases hF'
  rw [hb] at hb'; cases hb'
  have := never n _ hw
  simp only at this
  rw [cut] at this; cases this

end ProvableZdr.Llama2c.Musl.Fmt.Cuts

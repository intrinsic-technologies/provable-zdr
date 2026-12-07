import X86Proofs.VM.Preserve
import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Img.Image

/-! # A leaf function returns the registers its blocks pass through

`X86Proofs.VM.Preserve` decides, of a function's syntax, that every block passes
a register set through (`Body.passes`) and notes that the run-level statement
is not ported. This module proves it for leaf functions: those whose blocks
only jump inside the function or return (`Body.localOnly`). A completed run from
any block entry returns, at each register of the set, the value it entered
with. `memchr` is such a leaf; this gives its DF (register 22), which B's
`MemchrSearch.search_within` does not state and `memcpy`'s `movsb` needs. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

/-- A block whose terminator jumps only to blocks of its own function or returns
(a cut on its composition makes it stuck, which is also fine). -/
def Body.localOnly {σ : Type} : {n : Nat} → Body σ n → Bool
  | _, .letOp op _ next => op.isCut || Body.localOnly next
  | _, .terminate (.br ⟨.local _, _⟩) => true
  | _, .terminate (.condBr _ ⟨.local _, _⟩ ⟨.local _, _⟩) => true
  | _, .terminate (.ret _ _) => true
  | _, .terminate _ => false

/-- What a local-only block's transfer can be. -/
def LocalTransfer : CFG.Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump loc => ∃ b, loc.label = .local b
  | .call _ _ => False
  | _ => True

theorem Body.localOnly_eval (code : X86.UserProcess.CodeMap) :
    ∀ {n : Nat} (body : Body KernelData n), Body.localOnly body = true →
      ∀ (scope : CFG.Values Value n) (store : KernelData),
        LocalTransfer (body.eval (dialect code) scope store)
  | _, .letOp op operands next, h, scope, store => by
    simp only [Body.localOnly, Bool.or_eq_true] at h
    simp only [Block.eval]
    rcases h with hcut | h
    · rw [dialect_eval, OpOn.eval_of_isCut code hcut]; trivial
    · split
      · exact Body.localOnly_eval code next h _ _
      · trivial
  | _, .terminate t, h, scope, store => by
    simp only [Block.eval]
    match t, h with
    | .br ⟨.local b, _⟩, _ => exact ⟨b, rfl⟩
    | .condBr c ⟨.local b₁, _⟩ ⟨.local b₂, _⟩, _ =>
      simp only [Terminator.eval]
      split
      · exact ⟨b₁, rfl⟩
      · exact ⟨b₂, rfl⟩
    | .ret _ _, _ => trivial

/-- Instruction steps are deterministic: a shorter run is a prefix of a longer one
(as `Fmt.Cuts.stepsPrefix`). -/
theorem stepsPrefix' {img : Image KernelData} {n m : Nat} {t u u' : Thread KernelData}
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

/-- **A leaf keeps a passed register.** If every block of `f` passes register
`r` through and is local-only, a run from any block entry of `f` (with no
frames) that completes returns register `r` as it entered. -/
theorem leaf_keeps {f : Sym} {F : Func KernelData} (hF : image.func f = some F) {r : Nat}
    (hr : r < Reg.count)
    (hb : ∀ b body, F.blocks b = some body → Body.passes (2 ^ r) body = true ∧ Body.localOnly body = true) :
    ∀ (K b : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) (w : Thread KernelData)
      (o : CFG.Output Value KernelData Reg.count), F.blocks b = some body →
      StepsN image K ⟨f, b, 0, ⟨v, body, m⟩, []⟩ w → w.step image = .done o → o.values[r] = v[r] := by
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
  intro b body v m w o hbody run fin
  obtain ⟨passes, loc⟩ := hb b body hbody
  have bit : (2 ^ r).testBit r = true := Nat.testBit_two_pow_self
  obtain ⟨k, u, -, hs, hu⟩ := stepsN_blockStep (img := image) ⟨f, b, 0, ⟨v, body, m⟩, []⟩ hF
  rw [Thread.blockStep_enter hF] at hu
  have tp := Body.passes_eval image.code body passes v m
  have lt := Body.localOnly_eval image.code body loc v m
  by_cases le : k ≤ K
  · have rest := stepsPrefix' hs run le
    generalize hj : K - k = j at rest
    cases rest with
    | zero =>
      rw [fin] at hu
      obtain ⟨-, hret⟩ := Thread.transfer_eq_done hu.symm
      rw [hret] at tp
      exact tp r hr hr bit
    | @succ j' _ u' _ hstep rest' =>
      rw [hu] at hstep
      revert tp lt hstep
      generalize body.eval (dialect image.code) v m = tr
      intro tp lt hstep
      cases tr with
      | jump loc =>
        obtain ⟨b', hl⟩ := lt
        obtain ⟨lab, args, m'⟩ := loc
        simp only at hl
        subst hl
        rw [Thread.transfer_jump_local] at hstep
        cases he : Thread.enter image f b' args m' [] with
        | none => rw [he] at hstep; cases hstep
        | some t' =>
          rw [he] at hstep
          cases hstep
          obtain ⟨F', body', hF', hb', rfl⟩ := Thread.enter_eq_some he
          rw [hF] at hF'; cases hF'
          have := ih j' (by omega) b' body' args m' w o hb' rest' fin
          rw [this]
          exact tp r hr hr hr bit
      | call _ _ => exact lt.elim
      | returned o' =>
        rw [Thread.transfer_returned, Thread.ret_nil] at hstep
        cases hstep
      | stuck => cases hstep
  · have rest := stepsPrefix' run hs (by omega)
    have pos : 0 < k - K := by omega
    generalize k - K = j at rest pos
    cases rest with
    | zero => omega
    | succ h _ => rw [fin] at h; cases h

end ProvableZdr.Llama2c.Musl.Fmt.Scan

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

/-- A table-built function's blocks: both properties for every block, decided on the table. -/
theorem table_blocks {F : Func KernelData} {t : Table (Body KernelData)} {r : Nat}
    (hblocks : ∀ b, F.blocks b = t.get? b)
    (h : Table.all (fun body => Body.passes (2 ^ r) body && Body.localOnly body) t = true) :
    ∀ b body, F.blocks b = some body → Body.passes (2 ^ r) body = true ∧ Body.localOnly body = true := by
  intro b body hb
  rw [hblocks] at hb
  simpa only [Bool.and_eq_true] using Table.all_get? h hb

set_option maxRecDepth 8192 in
theorem lookupMemchr : image.func "memchr" = some (Fn.memchr.ir place_memchr) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.memchr.fn, place_memchr⟩)
    (i := entries.findIdx (fun e => e.fn.name == "memchr")) rfl

/-- memchr's blocks pass DF (register 22) and only jump inside memchr or return. -/
theorem memchr_blocks : ∀ b body, (Fn.memchr.ir place_memchr).blocks b = some body →
    Body.passes (2 ^ 22) body = true ∧ Body.localOnly body = true :=
  table_blocks (fun _ => rfl) (by decide +kernel)

/-- **memchr keeps DF.** -/
theorem memchr_keeps_df {args : Regs} {m : KernelData} {B : Nat} {t : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count}
    (ent : Thread.enterFn image "memchr" args m [] = some t) (run : ExecWithin image B t o) :
    o.values[22] = args[22] := by
  rw [Thread.enterFn_of_func lookupMemchr, Thread.enter_of_func lookupMemchr] at ent
  cases hb : (Fn.memchr.ir place_memchr).blocks (Fn.memchr.ir place_memchr).entry with
  | none => rw [hb] at ent; cases ent
  | some body =>
    rw [hb] at ent
    cases ent
    obtain ⟨k, w, -, hs, hw⟩ := run
    exact leaf_keeps lookupMemchr (by decide) memchr_blocks k _ body args m w o hb hs hw

end ProvableZdr.Llama2c.Musl.Fmt.Scan

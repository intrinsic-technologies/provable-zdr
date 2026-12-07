import ProvableZdr.Llama2c.Certificates.FileReader.Registered
import ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureCertificate
import ProvableZdr.Mallocng.ScratchDepth.Interior.Reach
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts

/-! Block-level static closure excluding `__lockfile` and `__unlockfile`.

    Covers every block of the 23 functions reachable from `__fseeko_unlocked`,
    `__ftello_unlocked`, and `fclose` block 2 onward, plus `fclose`'s unlocked
    tail blocks `{2..5, 12..23}`. Every transfer (jump, branch, call, syscall
    continuation, and nested return) out of a safe block stays inside the safe
    block set, and every safe block belongs to `fileClosureNames` (giving
    `ExpiryLocal` via `fileRegistered_all`). -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Certificates.FileReader.Closure (fileClosureNames fileCount)
open ProvableZdr.Llama2c.Certificates.FileReader.Registered (fileRegistered_all)
open ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff (fileInteriorClosure)
open ProvableZdr.Mallocng.ScratchDepth.Interior

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-- Functions whose entire CFG lies outside `__lockfile` and `__unlockfile`
    and is closed under direct and switch calls. -/
def safeFnAllBlocks : List Sym := [
  "__aio_close",
  "__errno_location",
  "__fseeko_unlocked",
  "__ftello_unlocked",
  "__libc_free",
  "__lock",
  "__lseek",
  "__munmap",
  "__ofl_lock",
  "__ofl_unlock",
  "__stdio_close",
  "__stdio_seek",
  "__stdio_write",
  "__stdout_write",
  "__syscall_ret",
  "__unlist_locked_file",
  "__unlock",
  "__vm_wait",
  "free",
  "get_meta",
  "memcpy",
  "nontrivial_free",
  "sn_write"
]

/-- Block-level membership predicate: all blocks of `safeFnAllBlocks`, plus
    `fclose`'s post-`fflush` unlocked tail `{2..5, 12..23}`. -/
def safeBlock (f : Sym) (b : Nat) : Bool :=
  if f == "fclose" then
    (2 ≤ b && b ≤ 5) || (12 ≤ b && b ≤ 23)
  else
    safeFnAllBlocks.contains f && b < fileCount f

theorem safeBlock_noLock {f : Sym} {b : Nat} (h : safeBlock f b = true) :
    f ≠ "__lockfile" ∧ f ≠ "__unlockfile" := by
  constructor <;> intro eq <;> subst eq <;> simp [safeBlock, safeFnAllBlocks] at h

theorem safeBlock_inFile {f : Sym} {b : Nat} (h : safeBlock f b = true) :
    f ∈ fileClosureNames := by
  unfold safeBlock at h
  by_cases hf : f = "fclose"
  · subst hf; decide +kernel
  · have hne : (f == "fclose") = false := beq_false_of_ne hf
    rw [hne] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have hsub : safeFnAllBlocks.all (fun g => decide (g ∈ fileClosureNames)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hsub f (List.contains_iff_mem.mp h.1))

theorem safeBlock_fseekUnlocked : safeBlock "__fseeko_unlocked" 0 = true := by decide
theorem safeBlock_ftellUnlocked : safeBlock "__ftello_unlocked" 0 = true := by decide
theorem safeBlock_fcloseB2 : safeBlock "fclose" 2 = true := by decide

/-- Direct jump target safety under `safeBlock`. -/
def blockJump (f : Sym) : Target → Bool
  | .local b => safeBlock f b
  | .fn g => safeBlock g 0
  | _ => false

/-- Call target safety under `safeBlock` (syscalls and traps are allowed). -/
def blockCall (f : Sym) : Target → Bool
  | .sys | .trap => true
  | t => blockJump f t

/-- Every exit edge and continuation of `body` stays inside `safeBlock`. -/
def blockTargets (f : Sym) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => blockTargets f next
  | _, .terminate (.br e) => blockJump f e.target
  | _, .terminate (.condBr _ l r) => blockJump f l.target && blockJump f r.target
  | _, .terminate (.switchBr _ es) => es.all fun e => blockJump f e.2.target
  | _, .terminate (.switchCall _ es k) => es.all (fun e => blockCall f e.2.target) && blockJump f k.target
  | _, .terminate (.call e k) => blockCall f e.target && blockJump f k.target
  | _, .terminate (.ret ..) => true

private theorem checkedOf {f : Sym} {e₀ : Entry KernelData}
    (lookup : image.entry f = some e₀)
    (past : ∀ b, fileCount f ≤ b → e₀.func.blocks b = none)
    (checked : ∀ i : Fin (fileCount f),
      !safeBlock f i.val || (e₀.func.blocks i.val).any (blockTargets f) = true) :
    ∀ {e}, image.entry f = some e →
      ∀ b body, safeBlock f b = true → e.func.blocks b = some body → blockTargets f body = true := by
  intro e found b body hsafe hb
  cases Option.some.inj (found.symm.trans lookup)
  have hlt : b < fileCount f := by
    apply Nat.lt_of_not_ge
    intro hge
    rw [past b hge] at hb
    contradiction
  have hc := checked ⟨b, hlt⟩
  simp only [hsafe, Bool.not_true, Bool.false_or, hb, Option.any_some] at hc
  exact hc

local macro "check_safe_sym" sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact checkedOf
    (e₀ := ⟨$fn, $place⟩)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
    ($past $place)
    (by decide +kernel))

private theorem safeBlock_closed_aux {f : Sym} (h : f = "fclose" ∨ f ∈ safeFnAllBlocks) :
    ∀ {e}, image.entry f = some e →
      ∀ b body, safeBlock f b = true → e.func.blocks b = some body → blockTargets f body = true := by
  rcases h with rfl | hmem
  · check_safe_sym "fclose" Fn.fclose.fn place_fclose Fn.fclose.blocks_past
  · simp only [safeFnAllBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · check_safe_sym "__aio_close" Fn.__aio_close.fn place___aio_close Fn.__aio_close.blocks_past
    · check_safe_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
    · check_safe_sym "__fseeko_unlocked" Fn.__fseeko_unlocked.fn place___fseeko_unlocked Fn.__fseeko_unlocked.blocks_past
    · check_safe_sym "__ftello_unlocked" Fn.__ftello_unlocked.fn place___ftello_unlocked Fn.__ftello_unlocked.blocks_past
    · check_safe_sym "__libc_free" Fn.__libc_free.fn place___libc_free Fn.__libc_free.blocks_past
    · check_safe_sym "__lock" Fn.__lock.fn place___lock Fn.__lock.blocks_past
    · check_safe_sym "__lseek" Fn.__lseek.fn place___lseek Fn.__lseek.blocks_past
    · check_safe_sym "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past
    · check_safe_sym "__ofl_lock" Fn.__ofl_lock.fn place___ofl_lock Fn.__ofl_lock.blocks_past
    · check_safe_sym "__ofl_unlock" Fn.__ofl_unlock.fn place___ofl_unlock Fn.__ofl_unlock.blocks_past
    · check_safe_sym "__stdio_close" Fn.__stdio_close.fn place___stdio_close Fn.__stdio_close.blocks_past
    · check_safe_sym "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek Fn.__stdio_seek.blocks_past
    · check_safe_sym "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past
    · check_safe_sym "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past
    · check_safe_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past
    · check_safe_sym "__unlist_locked_file" Fn.__unlist_locked_file.fn place___unlist_locked_file Fn.__unlist_locked_file.blocks_past
    · check_safe_sym "__unlock" Fn.__unlock.fn place___unlock Fn.__unlock.blocks_past
    · check_safe_sym "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past
    · check_safe_sym "free" Fn.free.fn place_free Fn.free.blocks_past
    · check_safe_sym "get_meta" Fn.get_meta.fn place_get_meta Fn.get_meta.blocks_past
    · check_safe_sym "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past
    · check_safe_sym "nontrivial_free" Fn.nontrivial_free.fn place_nontrivial_free Fn.nontrivial_free.blocks_past
    · check_safe_sym "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past

theorem safeBlock_closed {f : Sym} {e : Entry KernelData} {b : Nat} {body : Body KernelData Reg.count}
    (hsafe : safeBlock f b = true) (found : image.entry f = some e)
    (hb : e.func.blocks b = some body) : blockTargets f body = true := by
  have h : f = "fclose" ∨ f ∈ safeFnAllBlocks := by
    by_cases hf : f = "fclose"
    · exact .inl hf
    · right
      unfold safeBlock at hsafe
      rw [beq_false_of_ne hf] at hsafe
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsafe
      exact List.contains_iff_mem.mp hsafe.1
  exact safeBlock_closed_aux h found b body hsafe hb

private theorem tailBlockTargets {f n m} (ops : Ops (OpOn KernelData) n m) {body : Body KernelData m}
    (h : blockTargets f (ops.append body) = true) : blockTargets f body = true := by
  induction ops with
  | nil => exact h
  | letOp _ _ _ ih => exact ih h

private theorem residualBlockTargets {f n} (is : InstrsOn KernelData Target Target.sig n)
    (all_ : blockTargets f is.block = true) (i : Nat) : blockTargets f (is.drop i).2.block = true := by
  induction is generalizing i with
  | last => cases i <;> exact all_
  | cons _ _ _ _ tail ih =>
    cases i with
    | zero => exact all_
    | succ i => exact ih (tailBlockTargets _ all_) i

theorem cursorBlockTargets {t root s} (hat : ThreadAt instrs root t s)
    (hs : safeBlock t.fn t.label = true) : blockTargets t.fn t.cursor.body = true := by
  obtain ⟨e, found, ⟨whole, block⟩, is, _, pos, bodyEq, _⟩ := hat
  have safe := safeBlock_closed hs found block
  rw [← ((instrs.fn _ _ found).block _ _ block).block] at safe
  have tail := residualBlockTargets _ safe t.index
  rw [pos] at tail
  exact bodyEq.symm ▸ tail

theorem cursorLocal_of_safeBlock {t root s} (hat : ThreadAt instrs root t s)
    (hs : safeBlock t.fn t.label = true) : ExpiryLocal code t.cursor.body :=
  cursor_local_for (layout := Musl.Stdio.Interior.layout fileInteriorClosure) hat (safeBlock_inFile hs)

/-- Thread is inside a safe block and every interior call frame above `outer`
    returns to a safe block. -/
structure InSafeBlock (outer : List (Frame KernelData)) (t : Thread KernelData) : Prop where
  safe : safeBlock t.fn t.label = true
  callers : FrameReach (fun f b => safeBlock f b = true) outer t.stack

theorem frameReach_size_le {reach outer stack}
    (h : FrameReach reach outer stack) : sizeOf outer ≤ sizeOf stack := by
  induction h with
  | root => exact Nat.le_refl _
  | call _ _ ih => exact Nat.le_trans ih (by simp_wf)

private def jumpSafe (f : Sym) : Target → Prop
  | .local b => safeBlock f b = true
  | .fn g => safeBlock g 0 = true
  | _ => False

private def callSafe (f : Sym) : Target → Prop
  | .sys | .trap => True
  | t => jumpSafe f t

private def transferSafe (f : Sym) : Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump loc => jumpSafe f loc.label
  | .call loc ret => callSafe f loc.label ∧ jumpSafe f ret.target
  | _ => True

private theorem jumpSafe_of_bool {f t} (h : blockJump f t = true) : jumpSafe f t := by
  cases t with
  | «local» b => exact h
  | fn g => exact h
  | dyn | sys | trap | sigreturn => contradiction

private theorem callSafe_of_bool {f t} (h : blockCall f t = true) : callSafe f t := by
  cases t with
  | sys | trap => trivial
  | «local» b => exact h
  | fn g => exact h
  | dyn | sigreturn => contradiction

private theorem evalSafe {f n} (body : Body KernelData n) (checked : blockTargets f body = true)
    (v : Values Value n) (k : KernelData) : transferSafe f (body.eval (dialect code) v k) := by
  induction body generalizing k with
  | letOp op args next ih =>
    simp only [Block.eval]
    split
    · exact ih checked _ _
    · trivial
  | terminate term =>
    cases term with
    | br e => exact jumpSafe_of_bool checked
    | condBr i yes no =>
      obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp checked
      simp only [Block.eval, Terminator.eval]; split
      · exact jumpSafe_of_bool hy
      · exact jumpSafe_of_bool hn
    | switchBr i es =>
      simp only [Block.eval, Terminator.eval]; split
      · rename_i e found
        exact jumpSafe_of_bool (List.all_eq_true.mp checked _ (mem_of_lookup_edge found))
      · trivial
    | switchCall i es cont =>
      obtain ⟨cases_, resume⟩ := Bool.and_eq_true_iff.mp checked
      simp only [Block.eval, Terminator.eval]; split
      · rename_i e found
        exact ⟨callSafe_of_bool (List.all_eq_true.mp cases_ _ (mem_of_lookup_edge found)),
          jumpSafe_of_bool resume⟩
      · trivial
    | call e cont =>
      obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp checked
      exact ⟨callSafe_of_bool hc, jumpSafe_of_bool hr⟩
    | ret _ _ => trivial

private theorem safeEntry_zero {g : Sym} {F : Func KernelData}
    (hf : image.func g = some F) : F.entry = 0 := by
  obtain ⟨e, found, rfl⟩ := Image.func_eq_some hf
  obtain ⟨registered, _⟩ := Image.ofList_entry_eq_some found
  have hall : entries.all (fun e => e.func.entry == 0) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall e registered)

private theorem inBlock {f b v k stack outer u}
    (en : Thread.enter image f b v k stack = some u)
    (hs : safeBlock f b = true)
    (prior : FrameReach (fun g c => safeBlock g c = true) outer stack) :
    InSafeBlock outer u := by
  obtain ⟨F, _, _, _, rfl⟩ := Thread.enter_eq_some en
  exact ⟨hs, prior⟩

private theorem inFunc {g v k stack outer u}
    (en : Thread.enterFn image g v k stack = some u)
    (hs : safeBlock g 0 = true)
    (prior : FrameReach (fun f c => safeBlock f c = true) outer stack) :
    InSafeBlock outer u := by
  obtain ⟨F, _, hf, _, rfl⟩ := Thread.enterFn_eq_some en
  have hz := safeEntry_zero hf
  exact ⟨by simpa [hz] using hs, prior⟩

private theorem branchSafe {f b frames outer u}
    (prior : FrameReach (fun g c => safeBlock g c = true) outer frames)
    (tr : Transfer Value KernelData Target Target.sig Reg.count)
    (safe : transferSafe f tr)
    (interior : ∀ o, tr = .returned o → frames ≠ outer)
    (go : Thread.transfer image f b frames tr = .next u) :
    InSafeBlock outer u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases prior with
    | root => exact (interior o rfl rfl).elim
    | call caller rest =>
      simp only [Thread.transfer_returned, Thread.ret_call] at go
      split at go
      · exact inBlock (Thread.Outcome.ofOption_eq_next.mp go) caller rest
      · contradiction
  | jump loc =>
    obtain ⟨target, args, k⟩ := loc
    cases target with
    | «local» b' => exact inBlock (Thread.Outcome.ofOption_eq_next.mp go) safe prior
    | fn g => exact inFunc (Thread.Outcome.ofOption_eq_next.mp go) safe prior
    | dyn | sigreturn | sys | trap => exact False.elim safe
  | call loc ret =>
    obtain ⟨target, args, k⟩ := loc
    rcases ret with @⟨_, dest, kept, arity, pc⟩
    cases dest with
    | «local» r =>
      have hr : safeBlock f r = true := safe.2
      cases target with
      | «local» b' => exact inBlock (Thread.Outcome.ofOption_eq_next.mp go) safe.1 (.call hr prior)
      | fn g => exact inFunc (Thread.Outcome.ofOption_eq_next.mp go) safe.1 (.call hr prior)
      | dyn | sigreturn => exact False.elim safe.1
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

/-- Any interior instruction step preserves `InSafeBlock`. -/
theorem InSafeBlock.step {t u outer root s}
    (known : InSafeBlock outer t) (hat : ThreadAt instrs root t s)
    (before : ∀ o, ¬ ReturnThread image outer o t)
    (go : t.step image = .next u) : InSafeBlock outer u := by
  obtain ⟨F, found⟩ := Thread.step_func go (by simp)
  by_cases inner : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go
    · cases go; exact ⟨known.safe, known.callers⟩
    · contradiction
  · rw [Thread.step_last found inner] at go
    exact branchSafe known.callers _ (evalSafe _ (cursorBlockTargets hat known.safe) _ _)
      (fun o ret frames => before o ⟨F, found, inner, frames, ret⟩) go

/-- Any syscall issued from `InSafeBlock` records safe `site`, safe `cont`,
    and safe caller frames. -/
theorem InSafeBlock.syscall {t outer root s args m f site cont stack}
    (known : InSafeBlock outer t) (hat : ThreadAt instrs root t s)
    (go : t.step image = .kernel args m (.block f site cont stack)) :
    safeBlock f site = true ∧ safeBlock f cont = true ∧
      FrameReach (fun g c => safeBlock g c = true) outer stack := by
  obtain ⟨F, found⟩ := Thread.step_func go (by simp)
  by_cases inner : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go <;> cases go
  · rw [Thread.step_last found inner] at go
    have hsafe : transferSafe t.fn (t.cursor.finish (dialect image.code)) :=
      evalSafe _ (cursorBlockTargets hat known.safe) t.cursor.scope t.cursor.store
    change Thread.transfer image t.fn t.label t.stack (t.cursor.finish (dialect image.code)) = _ at go
    generalize t.cursor.finish (dialect image.code) = tr at go hsafe
    cases tr with
    | stuck => cases go
    | returned _ =>
      rw [Thread.transfer_returned] at go
      cases hst : t.stack with
      | nil => rw [hst] at go; cases go
      | cons fr rest =>
        rw [hst] at go
        cases fr with
        | call _ _ _ =>
          rw [Thread.ret_call] at go
          split at go
          · exact absurd go Thread.Outcome.ofOption_ne_kernel
          · cases go
        | restorer =>
          rw [Thread.ret_restorer] at go
          split at go
          · exact absurd go Thread.Outcome.ofOption_ne_kernel
          · cases go
        | signal _ => cases go
    | jump loc =>
      obtain ⟨target, _, _⟩ := loc
      cases target with
      | «local» _ | fn _ | dyn => exact absurd go Thread.Outcome.ofOption_ne_kernel
      | sys | trap => cases go
      | sigreturn => exact False.elim hsafe
    | call loc ret =>
      obtain ⟨target, _, _⟩ := loc
      rcases ret with @⟨_, dest, kept, arity, pc⟩
      cases dest with
      | «local» r =>
        cases target with
        | sys =>
          rw [Thread.transfer_call_sys] at go
          cases go
          exact ⟨known.safe, hsafe.2, known.callers⟩
        | trap =>
          rw [Thread.transfer_call_trap] at go
          cases go
          exact ⟨known.safe, hsafe.2, known.callers⟩
        | «local» _ | fn _ =>
          exact absurd go Thread.Outcome.ofOption_ne_kernel
        | dyn | sigreturn => exact False.elim hsafe.1
      | _ => cases target <;> cases go

end ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile

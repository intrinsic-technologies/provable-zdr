import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.LockOperands
import ProvableZdr.Llama2c.Img.Fn.__lockfile.Instrs
import ProvableZdr.Llama2c.Img.Fn.__unlockfile.Instrs
import ProvableZdr.Llama2c.Img.Fn.__libc_free.Instrs
import ProvableZdr.Llama2c.Img.Fn.__lock.Instrs
import ProvableZdr.Llama2c.Img.Fn.__unlock.Instrs
import ProvableZdr.Llama2c.Img.Fn.nontrivial_free.Instrs
import ProvableZdr.Llama2c.Img.Fn.alloc_slot.Instrs

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Mallocng.ScratchDepth.Interior Observe
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-- A local lock-guard predicate matching `chatReq`'s `.locked` sites without
    requiring `StartLive` or excluding `.halt`/`.ripLock`. -/
def ChatGuardedOp {n m} (map : RegMap) (pc : BitVec 64) (ops : Ops (OpOn KernelData) n m) : Prop :=
  ∀ (s : KernelState) {v w k u}, At map v s → ops.eval (dialect code) v k = some (w, u) →
    ∀ base off, chatReq pc = .locked base off → InLine (gprOf s base + BitVec.ofNat 64 off) 4

private theorem not_locked_of_isBaseLock_false {pc : BitVec 64} {base off : Nat}
    (h : isBaseLock pc = false) (hreq : chatReq pc = .locked base off) : False := by
  unfold chatReq at hreq
  split at hreq
  all_goals first
    | (rename_i eq; unfold isBaseLock at h; rw [eq] at h; contradiction)
    | (split at hreq <;> cases hreq)
    | cases hreq

theorem chatGuardedOp_of_notLock {n m map pc} {ops : Ops (OpOn KernelData) n m}
    (h : isBaseLock pc = false) : ChatGuardedOp map pc ops :=
  fun _ _ _ _ _ _ _ _ _ hreq => (not_locked_of_isBaseLock_false h hreq).elim

inductive ChatGuarded : {n : Nat} → InstrsOn KernelData Target Target.sig n → Prop
  | last {n map pc bytes left body} (notLock : isBaseLock pc = false) :
      ChatGuarded (n := n) (.last map pc bytes left body)
  | cons {n m map pc bytes ops tail} (valid : ChatGuardedOp map pc ops)
      (rest : ChatGuarded (n := m) tail) :
      ChatGuarded (n := n) (.cons map pc bytes ops tail)

theorem ChatGuarded.drop {n} {is : InstrsOn KernelData Target Target.sig n}
    (h : ChatGuarded is) (i : Nat) : ChatGuarded (is.drop i).2 := by
  induction h generalizing i with
  | last h => cases i <;> exact .last h
  | cons head tail ih =>
    cases i with
    | zero => exact .cons head tail
    | succ i => exact ih i

private def noBaseLockInstrs : {n : Nat} → InstrsOn KernelData Target Target.sig n → Bool
  | _, .last _ pc _ _ _ => !isBaseLock pc
  | _, .cons _ pc _ _ rest => !isBaseLock pc && noBaseLockInstrs rest

private theorem chatGuarded_of_noBaseLock {n} (is : InstrsOn KernelData Target Target.sig n)
    (h : noBaseLockInstrs is = true) : ChatGuarded is := by
  induction is with
  | last => exact .last (by simpa [noBaseLockInstrs] using h)
  | cons _ _ _ _ _ ih =>
    obtain ⟨here, more⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (chatGuardedOp_of_notLock (by simpa using here)) (ih more)

private def isLockfileLock (pc : BitVec 64) : Bool :=
  match pc.toNat with
  | 0x40ede1 | 0x40ee63 | 0x40ee09 | 0x40ee14 => true
  | _ => false

private def noLockfileInstrs : {n : Nat} → InstrsOn KernelData Target Target.sig n → Bool
  | _, .last _ pc _ _ _ => !isLockfileLock pc
  | _, .cons _ pc _ _ rest => !isLockfileLock pc && noLockfileInstrs rest

private theorem chatReq_eq_observe_of_notLockfile {pc : BitVec 64} {base off : Nat}
    (hno : isLockfileLock pc = false) (hreq : chatReq pc = .locked base off) :
    requirement pc = .locked base off := by
  unfold chatReq at hreq
  split at hreq
  all_goals first
    | (rename_i eq; unfold requirement; rw [eq]; cases hreq; rfl)
    | (rename_i eq; unfold isLockfileLock at hno; rw [eq] at hno; contradiction)
    | (split at hreq <;> cases hreq)
    | cases hreq

private theorem notBaseLock_of_observeOrd {pc : BitVec 64}
    (hno : isLockfileLock pc = false) (hord : requirement pc = .ordinary) :
    isBaseLock pc = false := by
  unfold isBaseLock
  split
  all_goals first
    | rfl
    | (rename_i eq; unfold requirement at hord; rw [eq] at hord; contradiction)
    | (rename_i eq; unfold isLockfileLock at hno; rw [eq] at hno; contradiction)

/-- Convert an already-proved allocator `Observe.Guarded` block into `ChatGuarded`. -/
private theorem chatGuarded_of_observe {n} {is : InstrsOn KernelData Target Target.sig n}
    (h : Guarded is) (hno : noLockfileInstrs is = true) : ChatGuarded is := by
  induction h with
  | @last _ _ pc _ _ _ hord =>
    exact .last (notBaseLock_of_observeOrd (by simpa [noLockfileInstrs] using hno) hord)
  | @cons _ _ map pc _ ops _ valid _ ih =>
    obtain ⟨here, more⟩ := Bool.and_eq_true_iff.mp hno
    refine .cons ?_ (ih more)
    intro s v w k u at_ ran base off hreq
    have hobs := chatReq_eq_observe_of_notLockfile (by simpa using here) hreq
    have hv := valid s at_ ran
    rw [hobs] at hv
    exact hv

private theorem chatAfterOp {n m arity} {op : OpOn KernelData arity} {xs : Vector (Fin n) arity}
    {more : Ops (OpOn KernelData) (n + 1) m} {v w k u}
    (ran : (Ops.letOp op xs more).eval (dialect code) v k = some (w, u)) :
    ∃ value mid, more.eval (dialect code) (v.push value) mid = some (w, u) := by
  simp only [Ops.eval] at ran
  split at ran
  · exact ⟨_, _, ran⟩
  · contradiction

local macro "chat_lock_op" reg:num slot:num off:num : tactic => `(tactic|
  (intro s v w k u regs ran base disp hreq
   change ChatReq.locked $reg $off = ChatReq.locked base disp at hreq
   cases hreq
   have read := congrArg (Value.get 64) (regs $reg $slot (by decide +kernel)).choose_spec
   change v[$slot].get 64 = gprOf s $reg at read
   obtain ⟨value, mid, rest⟩ := chatAfterOp ran
   have line := exec_tail rest
   simp only [cfg_eval] at line
   first
   | (change InLine ((v.push value)[$slot].get 64 + BitVec.ofNat 64 $off) 4 at line
      rw [Vector.getElem_push_lt (by decide), read] at line
      exact line)
   | (change InLine ((v.push value)[$slot].get 64) 4 at line
      rw [Vector.getElem_push_lt (by decide), read] at line
      change InLine (gprOf s $reg + BitVec.ofNat 64 0) 4
      simpa only [BitVec.add_zero] using line)))

private theorem lockfile1 : ChatGuarded (Fn.__lockfile.instrs_b1 place___lockfile) := by
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  apply ChatGuarded.cons
  · chat_lock_op 2 55 0x8c
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  exact .last (by decide +kernel)

private theorem lockfile4 : ChatGuarded (Fn.__lockfile.instrs_b4 place___lockfile) := by
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  apply ChatGuarded.cons
  · chat_lock_op 7 7 0
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  exact .last (by decide +kernel)

private theorem lockfile5 : ChatGuarded (Fn.__lockfile.instrs_b5 place___lockfile) := by
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  apply ChatGuarded.cons
  · chat_lock_op 7 7 0
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  exact .last (by decide +kernel)

private theorem unlockfile0 : ChatGuarded (Fn.__unlockfile.instrs_b0 place___unlockfile) := by
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  apply ChatGuarded.cons
  · chat_lock_op 2 55 0x8c
  apply ChatGuarded.cons (chatGuardedOp_of_notLock (by decide +kernel))
  exact .last (by decide +kernel)

/-- All blocks of a function with register-based locks satisfy `ChatGuarded`. -/
def GuardedSym (f : Sym) : Prop :=
  ∀ e (found : image.entry f = some e) b body, e.func.blocks b = some body →
    ChatGuarded ((instrs.fn f e found).instrs b)

private theorem guardedLibcFree : GuardedSym "__libc_free" := by
  have known : image.entry "__libc_free" = some ⟨Fn.__libc_free.fn, place___libc_free⟩ := rfl
  have checked : ∀ j : Fin 39, (([20] : List Nat).contains j.val ||
      noBaseLockInstrs (List.getD Fn.__libc_free.instrs_from0 j.val
        (Fn.__libc_free.instrs_b0 place___libc_free))) = true := by decide +kernel
  intro e found b body present
  cases Option.some.inj (known.symm.trans found)
  have inside : b < 39 := by
    apply Nat.lt_of_not_ge
    intro beyond
    change (Fn.__libc_free.ir place___libc_free).blocks b = some body at present
    rw [Fn.__libc_free.blocks_past place___libc_free b beyond] at present
    contradiction
  change ChatGuarded (List.getD Fn.__libc_free.instrs_from0 b (Fn.__libc_free.instrs_b0 place___libc_free))
  by_cases h20 : b = 20
  · subst b
    exact chatGuarded_of_observe (libcFree20 (by decide +kernel)) (by decide +kernel)
  · apply chatGuarded_of_noBaseLock
    have row := checked ⟨b, inside⟩
    simpa [List.contains_cons, h20] using row

private theorem guardedLock : GuardedSym "__lock" := by
  have known : image.entry "__lock" = some ⟨Fn.__lock.fn, place___lock⟩ := rfl
  have checked : ∀ j : Fin 20, (([1, 6, 10, 12] : List Nat).contains j.val ||
      noBaseLockInstrs (List.getD Fn.__lock.instrs_from0 j.val
        (Fn.__lock.instrs_b0 place___lock))) = true := by decide +kernel
  intro e found b body present
  cases Option.some.inj (known.symm.trans found)
  have inside : b < 20 := by
    apply Nat.lt_of_not_ge
    intro beyond
    change (Fn.__lock.ir place___lock).blocks b = some body at present
    rw [Fn.__lock.blocks_past place___lock b beyond] at present
    contradiction
  change ChatGuarded (List.getD Fn.__lock.instrs_from0 b (Fn.__lock.instrs_b0 place___lock))
  by_cases h1 : b = 1
  · subst b; exact chatGuarded_of_observe (lock1 (by decide +kernel)) (by decide +kernel)
  by_cases h6 : b = 6
  · subst b; exact chatGuarded_of_observe (lock6 (by decide +kernel)) (by decide +kernel)
  by_cases h10 : b = 10
  · subst b; exact chatGuarded_of_observe (lock10 (by decide +kernel)) (by decide +kernel)
  by_cases h12 : b = 12
  · subst b; exact chatGuarded_of_observe (lock12 (by decide +kernel)) (by decide +kernel)
  apply chatGuarded_of_noBaseLock
  have row := checked ⟨b, inside⟩
  simpa [List.contains_cons, h1, h6, h10, h12] using row

private theorem guardedUnlock : GuardedSym "__unlock" := by
  have known : image.entry "__unlock" = some ⟨Fn.__unlock.fn, place___unlock⟩ := rfl
  have checked : ∀ j : Fin 9, (([2] : List Nat).contains j.val ||
      noBaseLockInstrs (List.getD Fn.__unlock.instrs_from0 j.val
        (Fn.__unlock.instrs_b0 place___unlock))) = true := by decide +kernel
  intro e found b body present
  cases Option.some.inj (known.symm.trans found)
  have inside : b < 9 := by
    apply Nat.lt_of_not_ge
    intro beyond
    change (Fn.__unlock.ir place___unlock).blocks b = some body at present
    rw [Fn.__unlock.blocks_past place___unlock b beyond] at present
    contradiction
  change ChatGuarded (List.getD Fn.__unlock.instrs_from0 b (Fn.__unlock.instrs_b0 place___unlock))
  by_cases h2 : b = 2
  · subst b; exact chatGuarded_of_observe (unlock2 (by decide +kernel)) (by decide +kernel)
  apply chatGuarded_of_noBaseLock
  have row := checked ⟨b, inside⟩
  simpa [List.contains_cons, h2] using row

private theorem guardedNontrivialFree : GuardedSym "nontrivial_free" := by
  have known : image.entry "nontrivial_free" = some ⟨Fn.nontrivial_free.fn, place_nontrivial_free⟩ := rfl
  have checked : ∀ j : Fin 68, (([12, 57] : List Nat).contains j.val ||
      noBaseLockInstrs (List.getD Fn.nontrivial_free.instrs_from0 j.val
        (Fn.nontrivial_free.instrs_b0 place_nontrivial_free))) = true := by decide +kernel
  intro e found b body present
  cases Option.some.inj (known.symm.trans found)
  have inside : b < 68 := by
    apply Nat.lt_of_not_ge
    intro beyond
    change (Fn.nontrivial_free.ir place_nontrivial_free).blocks b = some body at present
    rw [Fn.nontrivial_free.blocks_past place_nontrivial_free b beyond] at present
    contradiction
  change ChatGuarded (List.getD Fn.nontrivial_free.instrs_from0 b (Fn.nontrivial_free.instrs_b0 place_nontrivial_free))
  by_cases h12 : b = 12
  · subst b; exact chatGuarded_of_observe (nontrivialFree12 (by decide +kernel)) (by decide +kernel)
  by_cases h57 : b = 57
  · subst b; exact chatGuarded_of_observe (nontrivialFree57 (by decide +kernel)) (by decide +kernel)
  apply chatGuarded_of_noBaseLock
  have row := checked ⟨b, inside⟩
  simpa [List.contains_cons, h12, h57] using row

private theorem guardedAllocSlot : GuardedSym "alloc_slot" := by
  have known : image.entry "alloc_slot" = some ⟨Fn.alloc_slot.fn, place_alloc_slot⟩ := rfl
  have checked : ∀ j : Fin 137, (([12] : List Nat).contains j.val ||
      noBaseLockInstrs (List.getD Fn.alloc_slot.instrs_from0 j.val
        (Fn.alloc_slot.instrs_b0 place_alloc_slot))) = true := by decide +kernel
  intro e found b body present
  cases Option.some.inj (known.symm.trans found)
  have inside : b < 137 := by
    apply Nat.lt_of_not_ge
    intro beyond
    change (Fn.alloc_slot.ir place_alloc_slot).blocks b = some body at present
    rw [Fn.alloc_slot.blocks_past place_alloc_slot b beyond] at present
    contradiction
  change ChatGuarded (List.getD Fn.alloc_slot.instrs_from0 b (Fn.alloc_slot.instrs_b0 place_alloc_slot))
  by_cases h12 : b = 12
  · subst b; exact chatGuarded_of_observe (allocSlot12 (by decide +kernel)) (by decide +kernel)
  apply chatGuarded_of_noBaseLock
  have row := checked ⟨b, inside⟩
  simpa [List.contains_cons, h12] using row

private theorem guardedLockfile : GuardedSym "__lockfile" := by
  have known : image.entry "__lockfile" = some ⟨Fn.__lockfile.fn, place___lockfile⟩ := rfl
  have checked : ∀ j : Fin 15, (([1, 4, 5] : List Nat).contains j.val ||
      noBaseLockInstrs (List.getD Fn.__lockfile.instrs_from0 j.val
        (Fn.__lockfile.instrs_b0 place___lockfile))) = true := by decide +kernel
  intro e found b body present
  cases Option.some.inj (known.symm.trans found)
  have inside : b < 15 := by
    apply Nat.lt_of_not_ge
    intro beyond
    change (Fn.__lockfile.ir place___lockfile).blocks b = some body at present
    rw [Fn.__lockfile.blocks_past place___lockfile b beyond] at present
    contradiction
  change ChatGuarded (List.getD Fn.__lockfile.instrs_from0 b (Fn.__lockfile.instrs_b0 place___lockfile))
  by_cases h1 : b = 1
  · subst b; exact lockfile1
  by_cases h4 : b = 4
  · subst b; exact lockfile4
  by_cases h5 : b = 5
  · subst b; exact lockfile5
  apply chatGuarded_of_noBaseLock
  have row := checked ⟨b, inside⟩
  simpa [List.contains_cons, h1, h4, h5] using row

private theorem guardedUnlockfile : GuardedSym "__unlockfile" := by
  have known : image.entry "__unlockfile" = some ⟨Fn.__unlockfile.fn, place___unlockfile⟩ := rfl
  have checked : ∀ j : Fin 8, (([0] : List Nat).contains j.val ||
      noBaseLockInstrs (List.getD Fn.__unlockfile.instrs_from0 j.val
        (Fn.__unlockfile.instrs_b0 place___unlockfile))) = true := by decide +kernel
  intro e found b body present
  cases Option.some.inj (known.symm.trans found)
  have inside : b < 8 := by
    apply Nat.lt_of_not_ge
    intro beyond
    change (Fn.__unlockfile.ir place___unlockfile).blocks b = some body at present
    rw [Fn.__unlockfile.blocks_past place___unlockfile b beyond] at present
    contradiction
  change ChatGuarded (List.getD Fn.__unlockfile.instrs_from0 b (Fn.__unlockfile.instrs_b0 place___unlockfile))
  by_cases h0 : b = 0
  · subst b; exact unlockfile0
  apply chatGuarded_of_noBaseLock
  have row := checked ⟨b, inside⟩
  simpa [List.contains_cons, h0] using row

/-- Extract the one-cache-line operand invariant at any `.locked` PC of a guarded symbol
    from the fact that the thread steps cleanly (`u.step image = .next v`). -/
theorem lockedInLine_of_guarded {t v : Thread KernelData} {s : KernelState} {root}
    (rel : ThreadAt instrs root t s) (cert : GuardedSym t.fn)
    (hstep : t.step image = .next v) :
    ∀ base off, chatReq s.RIP = .locked base off → InLine (gprOf s base + BitVec.ofNat 64 off) 4 := by
  obtain ⟨fn, label, index, ⟨vals, body, k⟩, stack⟩ := t
  obtain ⟨e, found, ⟨whole, registered⟩, is, _, loc, bodyEq, counts, lock, pc, atRegs, _⟩ := rel
  dsimp only at *
  have guards := (cert _ found _ _ registered).drop index
  rw [loc] at guards
  change ChatGuarded is at guards
  rw [pc]
  cases lock with
  | last | kernel =>
    cases guards with
    | last notLock =>
      intro base off hreq
      exact (not_locked_of_isBaseLock_false notLock hreq).elim
  | @cons _ _ map addr bytes ops tail native _ _ =>
    have guarded : ChatGuardedOp map addr ops := by cases guards with | cons h _ => exact h
    simp only [InstrsOn.block] at bodyEq
    subst body
    have len := congrArg List.length counts
    simp only [List.length_drop, InstrsOn.counts, List.length_cons] at len
    have positive := List.length_pos_iff.mpr tail.counts_ne_nil
    have more : index + 1 < (e.func.counts label).length := by omega
    have count : (e.func.counts label)[index] = ops.length := by
      have head := congrArg List.head? counts
      simp only [List.head?_drop, InstrsOn.counts, List.head?_cons] at head
      rw [List.getElem?_eq_getElem (by omega)] at head
      exact Option.some.inj head
    have func := Image.func_of_entry found
    rw [Thread.step_inside (t := ⟨fn, label, index, ⟨vals, ops.append tail.block, k⟩, stack⟩) func more] at hstep
    simp only [Cursor.advance] at hstep
    rw [count, Block.advance_append] at hstep
    cases ran : ops.eval (dialect image.code) vals k with
    | none => rw [ran] at hstep; cases hstep
    | some pair => exact guarded s atRegs ran

/-- Dispatch any register-based locked PC of the 7 locking functions. -/
theorem lockedInLine_of_seven {t v : Thread KernelData} {s : KernelState} {root}
    (rel : ThreadAt instrs root t s) (hstep : t.step image = .next v)
    (hmem : t.fn = "__libc_free" ∨ t.fn = "__lock" ∨ t.fn = "__unlock" ∨
      t.fn = "nontrivial_free" ∨ t.fn = "alloc_slot" ∨
      t.fn = "__lockfile" ∨ t.fn = "__unlockfile") :
    ∀ base off, chatReq s.RIP = .locked base off → InLine (gprOf s base + BitVec.ofNat 64 off) 4 := by
  rcases hmem with h | h | h | h | h | h | h
  · exact lockedInLine_of_guarded rel (h ▸ guardedLibcFree) hstep
  · exact lockedInLine_of_guarded rel (h ▸ guardedLock) hstep
  · exact lockedInLine_of_guarded rel (h ▸ guardedUnlock) hstep
  · exact lockedInLine_of_guarded rel (h ▸ guardedNontrivialFree) hstep
  · exact lockedInLine_of_guarded rel (h ▸ guardedAllocSlot) hstep
  · exact lockedInLine_of_guarded rel (h ▸ guardedLockfile) hstep
  · exact lockedInLine_of_guarded rel (h ▸ guardedUnlockfile) hstep

/-- For any function whose `noBaseLockTable e = true`, `chatReq s.RIP` is never `.locked`. -/
theorem lockedInLine_of_noBaseLock {t : Thread KernelData} {s : KernelState} {e : Entry KernelData} {root}
    (rel : ThreadAt instrs root t s) (found : image.entry t.fn = some e)
    (noLock : noBaseLockTable e = true) :
    ∀ base off, chatReq s.RIP = .locked base off → InLine (gprOf s base + BitVec.ofNat 64 off) 4 := by
  obtain ⟨e', found', rip⟩ := rel.rip
  cases Option.some.inj (found'.symm.trans found)
  have offMem := List.mem_cons.mpr (ProvableZdr.Linux.Decode.get_mem_vals e.fn.code.offsets
    (e.fn.code.firsts.get t.label + t.index))
  have cell := List.all_eq_true.mp noLock _ offMem
  have hnot : isBaseLock s.RIP = false := by
    rw [rip]
    simpa [Placement.pc] using cell
  intro base off hreq
  exact (not_locked_of_isBaseLock_false hnot hreq).elim

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix

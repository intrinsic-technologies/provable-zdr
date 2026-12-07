import ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile.Walk
import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Wrapper
import ProvableZdr.Llama2c.Musl.Stdio.FtellWrapper
import ProvableZdr.Llama2c.Musl.Stdio.FcloseStart
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix

/-! Deterministic unlocked prologues (`UnlockedPrefix`) for `fseek`, `ftell`,
    and `fclose`:
    - `fseek`: `fseek` b0 → b1 → `__fseeko_unlocked` b0 (`safeBlock`).
    - `ftell`: `ftell` b0 → b1 → `__ftello_unlocked` b0 (`safeBlock`).
    - `fclose`: `fclose` b0 → b1 → `fflush` (b0, b1, b2, b5, b7, b8, b9) →
      `fclose` b2 (`safeBlock`). -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Musl.Stdio
open ProvableZdr.Llama2c.Basic
open ProvableZdr.Llama2c.Certificates.FileReader.Registered (fileRegistered_all)
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler (localInsideBlock)
open ProvableZdr.Mallocng.ScratchDepth.Interior
open StackWords

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-- Syntactic check that a block body does not terminate in `.ret`. -/
def noRetBody : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => noRetBody next
  | _, .terminate (.ret ..) => false
  | _, .terminate _ => true

private theorem noRetBody_advance {k : Nat}
    {c c' : Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    (h : c.advance (dialect code) k = some c') (hnr : noRetBody c.body = true) :
    noRetBody c'.body = true := by
  induction k generalizing c with
  | zero => cases h; exact hnr
  | succ k ih =>
    cases c with
    | mk v body m =>
      cases body with
      | terminate _ =>
        simp only [Cursor.advance, Block.advance, Option.some.injEq] at h
        subst h; exact hnr
      | letOp op args next =>
        simp only [Cursor.advance, Block.advance] at h
        split at h
        · rename_i val store' _
          exact ih (c := ⟨v.push val, next, store'⟩) h hnr
        · cases h

private theorem noRetBody_eval {n : Nat} {body : Body KernelData n}
    (hnr : noRetBody body = true) (v : Values Value n) (k : KernelData) (o : CFG.Output Value KernelData Reg.count) :
    body.eval (dialect code) v k ≠ .returned o := by
  induction body generalizing k with
  | letOp op args next ih =>
    simp only [Block.eval]
    split
    · exact ih hnr _ _
    · intro h; cases h
  | terminate tr =>
    cases tr with
    | ret _ _ => cases hnr
    | br _ => simp [Block.eval, Terminator.eval]
    | condBr _ _ _ => simp only [Block.eval, Terminator.eval]; split <;> simp
    | switchBr _ _ => simp only [Block.eval, Terminator.eval]; split <;> simp
    | call _ _ => simp [Block.eval, Terminator.eval]
    | switchCall _ _ _ => simp only [Block.eval, Terminator.eval]; split <;> simp

private theorem insideBlockInfo {u t : Thread KernelData} {n F}
    (path : StepsN image n u t) (fn : image.func u.fn = some F)
    (short : u.index + n < (F.counts u.label).length) (loc : ExpiryLocal code u.cursor.body) :
    t.fn = u.fn ∧ t.label = u.label ∧ t.index = u.index + n ∧ t.stack = u.stack ∧
      ExpiryLocal code t.cursor.body ∧ (noRetBody u.cursor.body = true → noRetBody t.cursor.body = true) := by
  induction path with
  | zero => exact ⟨rfl, rfl, rfl, rfl, loc, id⟩
  | @succ j u mid t first rest ih =>
    have inside : u.index + 1 < (F.counts u.label).length := by omega
    rw [Thread.step_inside fn inside] at first
    split at first
    · rename_i c moved
      cases first
      have cursor := (loc.advance moved 0 {} ⟨.monotonic, 0⟩ default).2.1
      obtain ⟨hfn, hlab, hix, hstk, hloc, hnr⟩ :=
        ih fn (by change u.index + 1 + j < (F.counts u.label).length; omega) cursor
      exact ⟨hfn, hlab, by change t.index = u.index + 1 + j at hix; omega, hstk, hloc,
        fun h0 => hnr (noRetBody_advance moved h0)⟩
    · cases first

private theorem unlockedPrefix_of_stepsN {outer m} {u b : Thread KernelData}
    (w : StepsN image m u b)
    (hall : ∀ j < m, ∀ t, StepsN image j u t →
      (t.fn ≠ "__lockfile" ∧ t.fn ≠ "__unlockfile") ∧
      ExpiryLocal code t.cursor.body ∧
      (∀ o, ¬ ReturnThread image outer o t))
    (rest : UnlockedPrefix outer b) : UnlockedPrefix outer u := by
  induction w with
  | zero => exact rest
  | @succ k u mid _ step tail ih =>
    have h0 := hall 0 (Nat.zero_lt_succ k) u (.zero u)
    exact .step h0.1 h0.2.1 h0.2.2 step
      (ih (fun j hj t hjt => hall (j + 1) (Nat.succ_lt_succ hj) t (.succ step hjt)) rest)

/-- Lift a single `blockStep = .next` whose block either has `noRetBody = true`
    or runs on a stack strictly different from `outer` into `UnlockedPrefix`. -/
private theorem unlockedPrefix_of_blockStep {outer F f lbl} {cur} {stk : List (Frame KernelData)}
    {b : Thread KernelData}
    (fn : image.func f = some F) (go : (⟨f, lbl, 0, cur, stk⟩ : Thread KernelData).blockStep image = .next b)
    (pos : 0 < (F.counts lbl).length)
    (noLock : f ≠ "__lockfile" ∧ f ≠ "__unlockfile")
    (loc : ExpiryLocal code cur.body)
    (noRet : stk ≠ outer ∨ noRetBody cur.body = true)
    (rest : UnlockedPrefix outer b) : UnlockedPrefix outer ⟨f, lbl, 0, cur, stk⟩ := by
  have walk := StepsN.of_blockStep fn go
  apply unlockedPrefix_of_stepsN walk _ rest
  intro j hj t hjt
  have jlt : (0 : Nat) + j < (F.counts lbl).length := by dsimp only at hj; omega
  obtain ⟨hfn, hlab, hix, hstk, hloc, hnr⟩ := insideBlockInfo hjt fn jlt loc
  refine ⟨by rw [hfn]; exact noLock, hloc, ?_⟩
  intro o ret
  obtain ⟨F', hF', hlast, hstack, heval⟩ := ret
  rcases noRet with hne | hnoRet
  · exact hne (hstk.symm.trans hstack)
  · exact noRetBody_eval (hnr hnoRet) _ _ o heval

private theorem entryLocalOf {f : Sym} {b : Nat} {e : Entry KernelData} {body : Body KernelData Reg.count}
    (hmem : f ∈ Certificates.FileReader.Closure.fileClosureNames) (found : image.entry f = some e)
    (hb : e.func.blocks b = some body) : ExpiryLocal code body :=
  (fileRegistered_all f hmem).locality e found b trivial body hb

private theorem fseekLoc (b : Nat) {body} (hb : (Fn.fseek.ir place_fseek).blocks b = some body) :
    ExpiryLocal code body :=
  entryLocalOf (by decide +kernel)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.fseek.fn, place_fseek⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "fseek")) rfl) hb

private theorem ftellLoc (b : Nat) {body} (hb : (Fn.ftell.ir place_ftell).blocks b = some body) :
    ExpiryLocal code body :=
  entryLocalOf (by decide +kernel)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.ftell.fn, place_ftell⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "ftell")) rfl) hb

private theorem fcloseLoc (b : Nat) {body} (hb : (Fn.fclose.ir place_fclose).blocks b = some body) :
    ExpiryLocal code body :=
  entryLocalOf (by decide +kernel)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.fclose.fn, place_fclose⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "fclose")) rfl) hb

private theorem fflushLoc (b : Nat) {body} (hb : (Fn.fflush.ir place_fflush).blocks b = some body) :
    ExpiryLocal code body :=
  entryLocalOf (by decide +kernel)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.fflush.fn, place_fflush⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == "fflush")) rfl) hb

/-- Unlocked prologue of `fseek`: `b0 → b1 → __fseeko_unlocked.b0`. -/
theorem fseekPrefix {c : Call} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (h : Fflush.Entry c) (ret : c.Returnable)
    (ent : Thread.enterFn image "fseek" c.args c.mem outer = some t) :
    UnlockedPrefix outer t := by
  have start : Thread.enterFn image "fseek" c.args c.mem outer =
      some (ReadCheckpoint.Fseek.Public.block 0 Fn.fseek.b0 c.args c.mem outer) := by
    rw [Thread.enterFn_of_func ReadCheckpoint.Fseek.Public.lookup]; rfl
  cases Option.some.inj (ent.symm.trans start)
  have lock := (Fflush.pushedField h 140 32 (by decide) (by decide)).trans h.unlocked
  have locked : memLoad (memStore (memStore (memStore c.mem (Value.get 64 c.args[4] - 8) (Value.get 64 c.args[12]))
      (Value.get 64 c.args[4] - 16) (Value.get 64 c.args[5])) (Value.get 64 c.args[4] - 24) (Value.get 64 c.args[3]))
      (Value.get 64 c.args[7] + 140) 32 = -1 := lock
  have first : ∃ w, (ReadCheckpoint.Fseek.Public.block 0 Fn.fseek.b0 c.args c.mem outer).blockStep image =
      .next (ReadCheckpoint.Fseek.Public.block 1 Fn.fseek.b1 w (Fflush.pushed c) outer) ∧
      ReadCheckpoint.Fseek.Public.Front c w ∧ word w 7 = word c.args 7 := by
    rw [Thread.blockStep_enter ReadCheckpoint.Fseek.Public.lookup, Fn.fseek.b0_eval]
    dsimp only
    simp only [image_code, writable_memStore_iff, readable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)), ite_eq_left (h.room.write 2 (by decide)),
      ite_eq_left (h.room.write 3 (by decide)), ite_eq_left (h.file.readAt 140 4 (by decide) (by decide))]
    rw [locked]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local, Thread.enter_of_func ReadCheckpoint.Fseek.Public.lookup, Fn.fseek.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨v, go0, r, _⟩ := first
  have e := Fflush.ExitFrame.pushed h ret
  have sp : Value.get 64 v[4] = c.rsp - 40 := r.sp
  have a3 : Value.get 64 v[4] + 16 = slot c (3 : Fflush.Slot) := by rw [sp]; unfold slot; dsimp; bv_omega
  have a2 : Value.get 64 v[4] + 24 = slot c (2 : Fflush.Slot) := by rw [sp]; unfold slot; dsimp; bv_omega
  have a1 : Value.get 64 v[4] + 32 = slot c (1 : Fflush.Slot) := by rw [sp]; unfold slot; dsimp; bv_omega
  have a0 : Value.get 64 v[4] + 40 = c.rsp := by rw [sp]; bv_omega
  have second : ∃ inner, (ReadCheckpoint.Fseek.Public.block 1 Fn.fseek.b1 v (Fflush.pushed c) outer).blockStep image =
      .ofOption (Thread.enterFn image "__fseeko_unlocked" inner (Fflush.pushed c) outer) := by
    rw [Thread.blockStep_enter ReadCheckpoint.Fseek.Public.lookup, Fn.fseek.b1_eval, a3, a2, a1, a0]
    simp only [e.read 3 (by decide), e.read 2 (by decide), e.read 1 (by decide), ↓reduceIte, Thread.transfer_jump_fn]
    exact ⟨_, rfl⟩
  obtain ⟨inner, go1⟩ := second
  obtain ⟨u, entU⟩ : ∃ u, Thread.enterFn image "__fseeko_unlocked" inner (Fflush.pushed c) outer = some u := by
    rw [Thread.enterFn_of_func ReadCheckpoint.Fseek.lookup]; exact ⟨_, rfl⟩
  rw [entU] at go1
  have safeU : InSafeBlock outer u := by
    rw [Thread.enterFn_of_func ReadCheckpoint.Fseek.lookup] at entU
    cases entU
    exact ⟨safeBlock_fseekUnlocked, .root⟩
  apply unlockedPrefix_of_blockStep ReadCheckpoint.Fseek.Public.lookup go0 (by decide) (by decide)
    (fseekLoc 0 rfl) (.inr rfl)
  apply unlockedPrefix_of_blockStep ReadCheckpoint.Fseek.Public.lookup go1 (by decide) (by decide)
    (fseekLoc 1 rfl) (.inr rfl)
  exact .done safeU

/-- Unlocked prologue of `ftell`: `b0 → b1 → __ftello_unlocked.b0`. -/
theorem ftellPrefix {c : Call} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (h : Fflush.Entry c) (ret : c.Returnable)
    (ent : Thread.enterFn image "ftell" c.args c.mem outer = some t) :
    UnlockedPrefix outer t := by
  have start : Thread.enterFn image "ftell" c.args c.mem outer =
      some (Ftell.Public.block 0 Fn.ftell.b0 c.args c.mem outer) := by
    rw [Thread.enterFn_of_func Ftell.Public.lookup]; rfl
  cases Option.some.inj (ent.symm.trans start)
  have lock := (Fflush.pushedField h 140 32 (by decide) (by decide)).trans h.unlocked
  have locked : memLoad (memStore (memStore (memStore c.mem (Value.get 64 c.args[4] - 8) (Value.get 64 c.args[12]))
      (Value.get 64 c.args[4] - 16) (Value.get 64 c.args[5])) (Value.get 64 c.args[4] - 24) (Value.get 64 c.args[3]))
      (Value.get 64 c.args[7] + 140) 32 = -1 := lock
  have first : ∃ w, (Ftell.Public.block 0 Fn.ftell.b0 c.args c.mem outer).blockStep image =
      .next (Ftell.Public.block 1 Fn.ftell.b1 w (Fflush.pushed c) outer) ∧
      Fflush.Kept c w := by
    rw [Thread.blockStep_enter Ftell.Public.lookup, Fn.ftell.b0_eval]
    dsimp only
    simp only [image_code, writable_memStore_iff, readable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)), ite_eq_left (h.room.write 2 (by decide)),
      ite_eq_left (h.room.write 3 (by decide)), ite_eq_left (h.file.readAt 140 4 (by decide) (by decide))]
    rw [locked]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local, Thread.enter_of_func Ftell.Public.lookup, Fn.ftell.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨v, go0, r⟩ := first
  have e := Fflush.ExitFrame.pushed h ret
  have a3 : Value.get 64 v[4] = slot c (3 : Fflush.Slot) := r.sp
  have a2 : Value.get 64 v[4] + 8 = slot c (2 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a1 : Value.get 64 v[4] + 16 = slot c (1 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have second : ∃ inner, (Ftell.Public.block 1 Fn.ftell.b1 v (Fflush.pushed c) outer).blockStep image =
      .ofOption (Thread.enterFn image "__ftello_unlocked" inner (Fflush.pushed c) outer) := by
    rw [Thread.blockStep_enter Ftell.Public.lookup, Fn.ftell.b1_eval, a2, a1]
    simp only [a3, e.read 3 (by decide), e.read 2 (by decide), e.read 1 (by decide), ↓reduceIte, Thread.transfer_jump_fn]
    exact ⟨_, rfl⟩
  obtain ⟨inner, go1⟩ := second
  obtain ⟨u, entU⟩ : ∃ u, Thread.enterFn image "__ftello_unlocked" inner (Fflush.pushed c) outer = some u := by
    rw [Thread.enterFn_of_func Ftell.lookup]; exact ⟨_, rfl⟩
  rw [entU] at go1
  have safeU : InSafeBlock outer u := by
    rw [Thread.enterFn_of_func Ftell.lookup] at entU
    cases entU
    exact ⟨safeBlock_ftellUnlocked, .root⟩
  apply unlockedPrefix_of_blockStep Ftell.Public.lookup go0 (by decide) (by decide)
    (ftellLoc 0 rfl) (.inr rfl)
  apply unlockedPrefix_of_blockStep Ftell.Public.lookup go1 (by decide) (by decide)
    (ftellLoc 1 rfl) (.inr rfl)
  exact .done safeU

/-- Unlocked prologue of `fclose`:
    `fclose.b0 → fclose.b1 → fflush (b0, b1, b2, b5, b7, b8, b9) → fclose.b2`. -/
theorem fclosePrefix {c : Call} {t : Thread KernelData} {outer : List (Frame KernelData)}
    (h : Fclose.StartRoom c)
    (ent : Thread.enterFn image "fclose" c.args c.mem outer = some t) :
    UnlockedPrefix outer t := by
  have start : Thread.enterFn image "fclose" c.args c.mem outer =
      some (Fclose.block 0 Fn.fclose.b0 c.args c.mem outer) := by
    rw [Thread.enterFn_of_func Fclose.lookup]; rfl
  cases Option.some.inj (ent.symm.trans start)
  have hE := h.entry
  have lock := (Fflush.pushedField hE 140 32 (by decide) (by decide)).trans hE.unlocked
  change memLoad (Fclose.pushed c) (Fclose.fp c + 140) 32 = -1 at lock
  have rd : Readable (Fclose.pushed c) (Fclose.fp c + 140) 4 :=
    (Fflush.pushFrame c).readable (hE.file.readAt 140 4 (by decide) (by decide))
  have step0 : ∃ v, (Fclose.block 0 Fn.fclose.b0 c.args c.mem outer).blockStep image =
      .next (Fclose.block 1 Fn.fclose.b1 v (Fclose.pushed c) outer) ∧
      Fclose.Live c v ∧ word v 7 = Fclose.fp c := by
    rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b0_eval]
    dsimp only
    simp only [image_code, writable_memStore_iff]
    erw [ite_eq_left (hE.room.write 1 (by decide)), ite_eq_left (hE.room.write 2 (by decide)),
      ite_eq_left (hE.room.write 3 (by decide)), ite_eq_left rd, lock]
    exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨v1, goF0, r1, di1⟩ := step0
  have addr : Value.get 64 v1[4] - 8 = Fclose.childSlot c := by
    change word v1 4 - 8 = _; rw [r1.sp]; unfold Fclose.childSlot Fflush.childSlot slot; dsimp; bv_omega
  have wr := (Fflush.pushFrame c).writable (hE.room.write 4 (by decide))
  let st := Fclose.frame 2 Fclose.flushPC :: outer
  have hstNe : st ≠ outer := by
    intro eq
    have := congrArg List.length eq
    simp [st] at this
  have step1 : ∃ inner : Call,
      (Fclose.block 1 Fn.fclose.b1 v1 (Fclose.pushed c) outer).blockStep image =
        .ofOption (Thread.enterFn image "fflush" inner.args inner.mem st) ∧
      Fclose.Child c inner (Fclose.pushed c) Fclose.flushPC := by
    rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b1_eval, addr, image_code, ite_eq_left wr]
    exact ⟨⟨_, Fclose.called c (Fclose.pushed c) Fclose.flushPC⟩, rfl,
      ⟨rfl, rfl, di1, r1.bx, r1.r13, r1.r14, r1.r15, r1.ctrl⟩⟩
  obtain ⟨inner, goF1, child⟩ := step1
  rw [Thread.enterFn_of_func Fflush.lookup] at goF1
  have hEmpty := h.flush inner child
  have hIE := hEmpty.entry
  have view := (Fflush.pushFrame inner).space
  have fl0 : ∃ w1, (Fflush.block 0 Fn.fflush.b0 inner.args inner.mem st).blockStep image =
      .next (Fflush.block 1 Fn.fflush.b1 w1 (Fflush.pushed inner) st) ∧
      Fflush.Kept inner w1 ∧ word w1 7 = Fflush.fp inner := by
    rw [Thread.blockStep_enter Fflush.lookup, Fn.fflush.b0_eval]
    dsimp only
    simp only [image_code, writable_memStore_iff]
    erw [ite_eq_left (hIE.room.write 1 (by decide)), ite_eq_left (hIE.room.write 2 (by decide)),
      ite_eq_left (hIE.room.write 3 (by decide))]
    have ne : Value.get 64 inner.args[7] ≠ 0 := hIE.nonnull
    simp only [BitVec.and_self, X86Proofs.Refine.testFlags_ZF, beq_iff_eq, ne, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func Fflush.lookup, Fn.fflush.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨w1, goL0, k1, ptr1⟩ := fl0
  have lockVal := (Fflush.pushedField hIE 140 32 (by decide) (by decide)).trans hIE.unlocked
  have lockRd := (Fflush.pushFrame inner).readable (hIE.file.readAt 140 4 (by decide) (by decide))
  have fl1 : ∃ w2, (Fflush.block 1 Fn.fflush.b1 w1 (Fflush.pushed inner) st).blockStep image =
      .next (Fflush.block 2 Fn.fflush.b2 w2 (Fflush.pushed inner) st) ∧ Fflush.Registers inner w2 := by
    change Value.get 64 w1[7] = Fflush.fp inner at ptr1
    change memLoad (Fflush.pushed inner) (Fflush.fp inner + 140) 32 = -1 at lockVal
    change Readable (Fflush.pushed inner) (Fflush.fp inner + 140) 4 at lockRd
    rw [Thread.blockStep_enter Fflush.lookup, Fn.fflush.b1_eval, ptr1, ite_eq_left lockRd, lockVal]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local, Thread.enter_of_func Fflush.lookup, Fn.fflush.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨⟨k1.sp, k1.r13, k1.r14, k1.r15, k1.ctrl⟩, rfl, rfl⟩⟩
  obtain ⟨w2, goL1, r2⟩ := fl1
  have filePush := WriteRequest.fileAccessOfSpace hIE.file view
  obtain ⟨w5, goL2, r5⟩ := Fflush.writeTest r2 filePush st
  have noWrite : Fflush.drained (Fflush.pushed inner) (Fflush.fp inner) := by
    unfold Fflush.drained
    rw [Fflush.pushedField hIE 40 64 (by decide) (by decide),
      Fflush.pushedField hIE 56 64 (by decide) (by decide)]
    exact hEmpty.write
  rw [ite_eq_left noWrite] at goL2
  obtain ⟨w7, goL5, r7, _, _⟩ := Fflush.readTest r5 filePush st
  have noRead : Fflush.consumed (Fflush.pushed inner) (Fflush.fp inner) := by
    unfold Fflush.consumed
    rw [Fflush.pushedField hIE 8 64 (by decide) (by decide),
      Fflush.pushedField hIE 16 64 (by decide) (by decide)]
    exact hEmpty.read
  rw [ite_eq_left noRead] at goL5
  have fl7 : ∃ w8, (Fflush.block 7 Fn.fflush.b7 w7 (Fflush.pushed inner) st).blockStep image =
      .next (Fflush.block 8 Fn.fflush.b8 w8 (Fflush.emptyStore inner) st) ∧ Fflush.Kept inner w8 := by
    have ptr7 : Value.get 64 w7[3] = Fflush.fp inner := r7.pointer
    have bp7 : Value.get 64 w7[5] = 0 := r7.unlocked
    rw [Thread.blockStep_enter Fflush.lookup, Fn.fflush.b7_eval, ptr7]
    dsimp only
    simp only [image_code, writable_memStore_iff]
    erw [ite_eq_left (filePush.writeAt 56 8 (by decide) (by decide)),
      ite_eq_left (filePush.writeAt 32 16 (by decide) (by decide)),
      ite_eq_left (filePush.writeAt 8 16 (by decide) (by decide))]
    simp only [bp7, BitVec.and_self, X86Proofs.Refine.testFlags_ZF]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local, Thread.enter_of_func Fflush.lookup, Fn.fflush.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨r7.sp, r7.r13, r7.r14, r7.r15, r7.ctrl⟩⟩
  obtain ⟨w8, goL7, k8⟩ := fl7
  have fl8 : ∃ w9, (Fflush.block 8 Fn.fflush.b8 w8 (Fflush.emptyStore inner) st).blockStep image =
      .next (Fflush.block 9 Fn.fflush.b9 w9 (Fflush.emptyStore inner) st) ∧ Fflush.Kept inner w9 := by
    rw [Thread.blockStep_enter Fflush.lookup, Fn.fflush.b8_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func Fflush.lookup, Fn.fflush.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨k8.sp, k8.r13, k8.r14, k8.r15, k8.ctrl⟩⟩
  obtain ⟨w9, goL8, k9⟩ := fl8
  have ef : Fflush.ExitFrame inner (Fflush.emptyStore inner) :=
    (Fflush.ExitFrame.pushed hIE hEmpty.ret).clear hIE view
  have a3 : Value.get 64 w9[4] = slot inner (3 : Fflush.Slot) := k9.sp
  have a2 : Value.get 64 w9[4] + 8 = slot inner (2 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a1 : Value.get 64 w9[4] + 16 = slot inner (1 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a0 : Value.get 64 w9[4] + 24 = slot inner (0 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have retWord : memLoad (Fflush.emptyStore inner) (slot inner (0 : Fflush.Slot)) 64 = inner.ret := by
    simpa [readSaved, Fflush.spills, slot, Call.ret] using ef.saved 0 (by decide)
  have guardEq : inner.ret = Fclose.flushPC := child.guard wr
  have fl9 : ∃ o : Fflush.Out,
      (Fflush.block 9 Fn.fflush.b9 w9 (Fflush.emptyStore inner) st).blockStep image =
        .next (Fclose.block 2 Fn.fclose.b2 o.values (Fflush.emptyStore inner) outer) := by
    rw [Thread.blockStep_enter Fflush.lookup, Fn.fflush.b9_eval, a2, a1, a0]
    simp only [a3, ef.read 3 (by decide), ef.read 2 (by decide), ef.read 1 (by decide), ef.read 0 (by decide),
      retWord, ef.low, and_self, ↓reduceIte, Thread.transfer_returned]
    have acc : Frame.accepts (some ⟨64, Fclose.flushPC⟩) (some ⟨64, inner.ret⟩) = true := by
      rw [guardEq]; decide
    rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func Fclose.lookup]
    exact ⟨_, rfl⟩
  obtain ⟨o, goL9⟩ := fl9
  apply unlockedPrefix_of_blockStep Fclose.lookup goF0 (by decide) (by decide) (fcloseLoc 0 rfl) (.inr rfl)
  apply unlockedPrefix_of_blockStep Fclose.lookup goF1 (by decide) (by decide) (fcloseLoc 1 rfl) (.inr rfl)
  apply unlockedPrefix_of_blockStep Fflush.lookup goL0 (by decide) (by decide) (fflushLoc 0 rfl) (.inl hstNe)
  apply unlockedPrefix_of_blockStep Fflush.lookup goL1 (by decide) (by decide) (fflushLoc 1 rfl) (.inl hstNe)
  apply unlockedPrefix_of_blockStep Fflush.lookup goL2 (by decide) (by decide) (fflushLoc 2 rfl) (.inl hstNe)
  apply unlockedPrefix_of_blockStep Fflush.lookup goL5 (by decide) (by decide) (fflushLoc 5 rfl) (.inl hstNe)
  apply unlockedPrefix_of_blockStep Fflush.lookup goL7 (by decide) (by decide) (fflushLoc 7 rfl) (.inl hstNe)
  apply unlockedPrefix_of_blockStep Fflush.lookup goL8 (by decide) (by decide) (fflushLoc 8 rfl) (.inl hstNe)
  apply unlockedPrefix_of_blockStep Fflush.lookup goL9 (by decide) (by decide) (fflushLoc 9 rfl) (.inl hstNe)
  exact .done ⟨safeBlock_fcloseB2, .root⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile

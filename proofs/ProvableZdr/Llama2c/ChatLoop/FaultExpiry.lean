import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Basic.LowPages

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Mallocng Llama2c.BuildTokenizer

private theorem finish_expired {n : Nat} {body : Body KernelData n}
    (loc : ExpiryLocal Img.code body) (v : Values Value n) (k : KernelData)
    (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    body.eval (dialect Img.code) v (expiredKernel k file st dl tm) =
      match body.eval (dialect Img.code) v k with
      | .jump l => .jump { l with store := expiredKernel l.store file st dl tm }
      | .call l c => .call { l with store := expiredKernel l.store file st dl tm } c
      | .returned o => .returned { o with store := expiredKernel o.store file st dl tm }
      | .stuck => .stuck := by
  induction body generalizing k with
  | terminate tr =>
    cases tr <;> simp only [Block.eval, Terminator.eval] <;> first | rfl | (split <;> rfl)
  | letOp op args next ih =>
    obtain ⟨hcomm, _, htail⟩ := loc
    simp only [Block.eval, dialect]
    rw [hcomm]
    cases OpOn.eval Img.code op (v.select args) k with
    | none => rfl
    | some z =>
      rcases z with ⟨val, k'⟩
      exact ih htail _ _


/-- A `Block.advance` failure (`none`) commutes with `expiredKernel` under cursor locality. -/
private theorem advance_expired_none {n : Nat} {body : Body KernelData n}
    (loc : ExpiryLocal Img.code body) (steps : Nat) (v : Values Value n) (k : KernelData)
    (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState)
    (hnone : body.advance (dialect Img.code) steps v k = none) :
    body.advance (dialect Img.code) steps v (expiredKernel k file st dl tm) = none := by
  induction steps generalizing n body v k with
  | zero => simp [Block.advance] at hnone
  | succ s ih =>
    cases body with
    | terminate tr => simp [Block.advance] at hnone
    | letOp op args next =>
      obtain ⟨hcomm, _, htail⟩ := loc
      simp only [Block.advance, dialect] at hnone ⊢
      rw [hcomm]
      cases hev : OpOn.eval Img.code op (v.select args) k with
      | none => rfl
      | some z =>
        rcases z with ⟨val, k'⟩
        rw [hev] at hnone
        exact ih htail _ _ hnone

private theorem enter_withStore_none {f : Sym} {b : Nat} {a : Values Value Reg.count}
    {m m' : KernelData} {s : List (Frame KernelData)}
    (h : Thread.enter Img.image f b a m s = none) :
    Thread.enter Img.image f b a m' s = none := by
  simp only [Thread.enter] at h ⊢
  cases hG : Img.image.func f with
  | none => rfl
  | some G =>
    simp only [hG] at h ⊢
    cases hb : G.blocks b with
    | none => rfl
    | some _ => simp [hb] at h

private theorem enterFn_withStore_none {f : Sym} {a : Values Value Reg.count}
    {m m' : KernelData} {s : List (Frame KernelData)}
    (h : Thread.enterFn Img.image f a m s = none) :
    Thread.enterFn Img.image f a m' s = none := by
  simp only [Thread.enterFn] at h ⊢
  cases hG : Img.image.func f with
  | none => rfl
  | some G =>
    simp only [hG] at h ⊢
    exact enter_withStore_none h

private theorem enterAt_withStore_none {pc : BitVec 64} {a : Values Value Reg.count}
    {m m' : KernelData} {s : List (Frame KernelData)}
    (h : Thread.enterAt Img.image pc a m s = none) :
    Thread.enterAt Img.image pc a m' s = none := by
  simp only [Thread.enterAt] at h ⊢
  cases hL : Img.image.fnAt pc with
  | none => rfl
  | some g =>
    simp only [hL] at h ⊢
    exact enterFn_withStore_none h

/-- A `.stuck` thread step commutes with `expiredKernel` using only cursor locality. -/
private theorem stepStuckExpiredOfLocal {u : Thread KernelData}
    (loc : ExpiryLocal Img.code u.cursor.body)
    (hstep : u.step Img.image = .stuck)
    (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    (u.withStore (expiredKernel u.cursor.store file st dl tm)).step Img.image = .stuck := by
  cases hF : Img.image.func u.fn with
  | none =>
    simp [Thread.step, Thread.withStore, hF]
  | some F =>
    by_cases inside : u.index + 1 < (F.counts u.label).length
    · rw [Thread.step_inside hF inside] at hstep
      have hinside' : (u.withStore (expiredKernel u.cursor.store file st dl tm)).index + 1 <
          (F.counts (u.withStore (expiredKernel u.cursor.store file st dl tm)).label).length := inside
      rw [Thread.step_inside (t := u.withStore (expiredKernel u.cursor.store file st dl tm)) hF hinside']
      cases hadv : u.cursor.advance (dialect Img.image.code)
          ((F.counts u.label)[u.index]'(Nat.lt_of_succ_lt inside)) with
      | some cur => rw [hadv] at hstep; cases hstep
      | none =>
        have hadv' : Cursor.advance (dialect Img.image.code)
            (u.withStore (expiredKernel u.cursor.store file st dl tm)).cursor
            ((F.counts (u.withStore (expiredKernel u.cursor.store file st dl tm)).label)[
              (u.withStore (expiredKernel u.cursor.store file st dl tm)).index]'(Nat.lt_of_succ_lt hinside')) = none :=
          advance_expired_none loc _ u.cursor.scope u.cursor.store file st dl tm hadv
        rw [hadv']
    · rw [Thread.step_last hF inside] at hstep
      rw [Thread.step_last (t := u.withStore _) hF inside]
      have hfin : (u.withStore (expiredKernel u.cursor.store file st dl tm)).cursor.finish
            (dialect Img.image.code) =
          match u.cursor.finish (dialect Img.image.code) with
          | .jump l => .jump { l with store := expiredKernel l.store file st dl tm }
          | .call l c => .call { l with store := expiredKernel l.store file st dl tm } c
          | .returned o => .returned { o with store := expiredKernel o.store file st dl tm }
          | .stuck => .stuck :=
        finish_expired loc u.cursor.scope u.cursor.store file st dl tm
      rw [hfin]
      cases hev : u.cursor.finish (dialect Img.image.code) with
      | stuck => rfl
      | returned o =>
        rw [hev, Thread.transfer_returned] at hstep
        rw [Thread.transfer_returned]
        cases hs : u.stack with
        | nil => rw [hs, Thread.ret] at hstep; cases hstep
        | cons fr rest =>
          cases fr with
          | call g k guard =>
            simp only [Thread.withStore, hs, Thread.ret_call] at hstep ⊢
            split at hstep
            · rename_i hguard
              simp only [hguard, ↓reduceIte]
              cases he : Thread.enter Img.image g k o.values o.store rest with
              | some _ => simp [he, Thread.Outcome.ofOption] at hstep
              | none => simp [enter_withStore_none he, Thread.Outcome.ofOption]
            · rename_i hguard
              simp [hguard]
          | signal _ => simp [Thread.withStore, hs, Thread.ret]
          | restorer =>
            simp only [Thread.withStore, hs, Thread.ret] at hstep ⊢
            cases htag : o.tag with
            | none => rfl
            | some tag =>
              simp only [htag] at hstep ⊢
              cases he : Thread.enterAt Img.image (tag.get 64) o.values o.store rest with
              | some _ => simp [he, Thread.Outcome.ofOption] at hstep
              | none => simp [enterAt_withStore_none he, Thread.Outcome.ofOption]
      | jump loc' =>
        rw [hev] at hstep
        rcases loc' with ⟨tgt, a, m'⟩
        cases tgt with
        | «local» b' =>
          simp only [Thread.transfer, Thread.withStore] at hstep ⊢
          cases he : Thread.enter Img.image u.fn b' a m' u.stack with
          | some _ => simp [he, Thread.Outcome.ofOption] at hstep
          | none => simp [enter_withStore_none he, Thread.Outcome.ofOption]
        | fn g =>
          simp only [Thread.transfer, Thread.withStore] at hstep ⊢
          cases he : Thread.enterFn Img.image g a m' u.stack with
          | some _ => simp [he, Thread.Outcome.ofOption] at hstep
          | none => simp [enterFn_withStore_none he, Thread.Outcome.ofOption]
        | dyn =>
          simp only [Thread.transfer, Thread.withStore] at hstep ⊢
          cases he : Thread.enterAt Img.image (dynAddr a) (dynArgs a) m' u.stack with
          | some _ => simp [he, Thread.Outcome.ofOption] at hstep
          | none => simp [enterAt_withStore_none he, Thread.Outcome.ofOption]
        | sys | trap => simp [Thread.transfer]
        | sigreturn =>
          simp only [Thread.transfer, Thread.withStore] at hstep ⊢
          cases hs : Frame.innermostSignal u.stack with
          | none => rfl
          | some _ => simp [hs] at hstep
      | call loc' fr =>
        rw [hev] at hstep
        rcases loc' with ⟨tgt, a, m'⟩
        rcases fr with ⟨contTgt, kept, arity, guard⟩
        cases contTgt with
        | «local» b' =>
          cases tgt with
          | «local» b'' =>
            simp only [Thread.transfer, Thread.withStore] at hstep ⊢
            cases he : Thread.enter Img.image u.fn b'' a m' (.call u.fn b' guard :: u.stack) with
            | some _ => simp [he, Thread.Outcome.ofOption] at hstep
            | none => simp [enter_withStore_none he, Thread.Outcome.ofOption]
          | fn g =>
            simp only [Thread.transfer, Thread.withStore] at hstep ⊢
            cases he : Thread.enterFn Img.image g a m' (.call u.fn b' guard :: u.stack) with
            | some _ => simp [he, Thread.Outcome.ofOption] at hstep
            | none => simp [enterFn_withStore_none he, Thread.Outcome.ofOption]
          | dyn =>
            simp only [Thread.transfer, Thread.withStore] at hstep ⊢
            cases he : Thread.enterAt Img.image (dynAddr a) (dynArgs a) m' (.call u.fn b' guard :: u.stack) with
            | some _ => simp [he, Thread.Outcome.ofOption] at hstep
            | none => simp [enterAt_withStore_none he, Thread.Outcome.ofOption]
          | sys | trap => simp [Thread.transfer] at hstep
          | sigreturn => simp [Thread.transfer]
        | fn _ | dyn | sys | trap | sigreturn =>
          cases tgt <;> simp [Thread.transfer]

/-- Rebuild the release certificate at the expired store, with the two
    represented operands for the scaled-index quantize stores. -/
theorem chatFaultExpired {l : Launch} {u : Thread KernelData} {rs}
    (loc : ExpiryLocal Img.code u.cursor.body) (cur : u.cursor.store.current = some l.tid)
    (low : LaunchState.LowPages (Memory.space u.cursor.store))
    (fault : ChatFault l Img.instrs.knows l.tid u rs)
    (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    ChatFault l Img.instrs.knows l.tid (u.withStore (expiredKernel u.cursor.store file st dl tm)) rs := by
  let v := u.withStore (expiredKernel u.cursor.store file st dl tm)
  obtain ⟨_, ⟨f⟩, sites, history⟩ := fault
  have shift {pc reg} (h : Encode.FaultAt pc reg u) : Encode.FaultAt pc reg v :=
    ⟨h.pcAt, h.base, stepStuckExpiredOfLocal loc h.stuck file st dl tm, h.page⟩
  have alone := f.alone.expired file st dl tm
  have lo : VectorNull.LowPages (Memory.space v.cursor.store) := ⟨low.header,low.nonStack⟩
  rcases sites with (sorted | bos | scratch) | ⟨site, atSite, idx⟩
  · have h := shift sorted
    exact ChatFault.ofEncode rfl ⟨NullStore.certificate .sorted h.pcAt h.base h.stuck h.page cur alone f.uncommitted f.fatal lo⟩ (.inl h) history
  · have h := shift bos
    exact ChatFault.ofEncode rfl ⟨NullStore.certificate .bos h.pcAt h.base h.stuck h.page cur alone f.uncommitted f.fatal lo⟩ (.inr (.inl h)) history
  · have h := shift scratch
    exact ChatFault.ofEncode rfl ⟨NullStore.certificate .scratch h.pcAt h.base h.stuck h.page cur alone f.uncommitted f.fatal lo⟩ (.inr (.inr h)) history
  · have h := shift atSite
    exact ChatFault.ofQuantize rfl ⟨site.certificate h idx cur alone f.uncommitted f.fatal lo⟩ ⟨site,h,idx⟩ history

end ProvableZdr.Llama2c.ChatLoop

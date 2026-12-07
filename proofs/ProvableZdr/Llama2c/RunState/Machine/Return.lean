import ProvableZdr.Llama2c.Musl.Stdio.CallReturn
import ProvableZdr.Llama2c.RunState.Finish
import ProvableZdr.Llama2c.Free.Timers
import ProvableZdr.Mallocng.AllocMeta.Frame

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open LinuxUserProofs.VM Musl.Stdio Mallocng Img.Fn.malloc_run_state

structure Returned (p : Plan) (out : Out) (rs : Replies) : Prop where
  abi : p.outer.Returns out
  df : out.values[22].get 1 = 0
  safe : SafeLog rs
  timers : Free.ReturnTimers out.store p.tid
  frame : ∃ k, TimersExpired k out.store ∧ p.frame {out with store := k} rs
  object : ∃ g H, g.map Grant.field = Field.all ∧ rs = observations g ∧
    HeapInv p.env out.store H ∧ HeapSys out.store ∧ H.allocs = allocated p.initial.allocs g ∧
    Installed out.store (word p.outer.args 7) (pointers g) ∧ Checked (pointers g)

private theorem appendTimers {a b c : KernelData} (first : TimersExpired a b)
    (rest : TimersExpired b c) : TimersExpired a c := by
  induction first with
  | refl => exact rest
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih rest)

theorem installedAfter {m n obj ptr} (slots : Installed m obj ptr)
    (hist : TimersExpired m n) : Installed n obj ptr := by
  induction hist with
  | refl => exact slots
  | expire _ _ _ _ _ ih =>
    apply ih
    exact ⟨Mallocng.readable_expired slots.readable,fun f =>
      (memLoad_expiredKernel ..).trans (slots.slot f)⟩

theorem heapAfterExpiries {a b : KernelData} {E H} (hist : TimersExpired a b)
    (inv : HeapInv E a H) (sys : HeapSys a) : HeapInv E b H ∧ HeapSys b := by
  induction hist with
  | refl => exact ⟨inv,sys⟩
  | expire tm found target armed _ ih => exact ih inv.expired (sys.expiredKernel tm found target armed)

theorem Returned.afterExpiries {p out rs k} (post : Returned p out rs) (hist : TimersExpired out.store k) :
    Returned p {out with store := k} rs := by
  obtain ⟨g,H,order,log,inv,sys,allocs,installed,checked⟩ := post.object
  have preserved := heapAfterExpiries hist inv sys
  obtain ⟨m,old,frame⟩ := post.frame
  exact ⟨post.abi,post.df,post.safe,fun s later => post.timers s (appendTimers hist later),
    ⟨m,appendTimers old hist,frame⟩,g,H,order,log,preserved.1,preserved.2,allocs,
    installedAfter installed hist,checked⟩

/-- Use the actual store at the native RET, including expiries after the final null test. -/
theorem returning {K : Knows} {L : Lifting Img.image K} {p : Plan} {frames : Frames} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {v m g H} (footer : Footer p.outer v m) (direction : v[22].get 1 = 0) (safe : SafeLog (observations g))
    (timers : Free.ReturnTimers m p.tid) (order : g.map Grant.field = Field.all)
    (inv : HeapInv p.env m H) (sys : HeapSys m) (allocs : H.allocs = allocated p.initial.allocs g)
    (slots : Installed m (word p.outer.args 7) (pointers g)) (checked : Checked (pointers g))
    (frame : ∀ o, p.outer.Returns o → o.store = m → p.frame o (observations g))
    (finish : ∀ t o, ReturnThread Img.image frames o t → Returned p o (observations g) → Q acc t) :
    CallsSegment L p.tid obs Q 8 acc (block 21 (b21 π) v m frames) := by
  obtain ⟨out,path,abi,store,flags⟩ := epilogue footer
  have post : Returned p out (observations g) :=
    ⟨abi,flags ▸ direction,safe,store ▸ timers,⟨out.store,.refl _,frame out abi store⟩,
      g,H,order,rfl,store ▸ inv,store ▸ sys,allocs,store ▸ slots,checked⟩
  apply CallReturn.segmentReturning path rfl frames (fun loc => loc "malloc_run_state" _ 21 _ lookup rfl)
  intro t k expired ret
  exact finish t _ ret (post.afterExpiries expired)

end ProvableZdr.Llama2c.RunState.Machine

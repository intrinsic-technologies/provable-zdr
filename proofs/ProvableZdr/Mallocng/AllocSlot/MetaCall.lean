import ProvableZdr.Mallocng.AllocSlot.Epilogue
import ProvableZdr.Mallocng.AllocMeta.Entry
import ProvableZdr.Llama2c.Img.Evals188
import ProvableZdr.Llama2c.Img.Evals192
import ProvableZdr.Llama2c.Img.Evals193

/-! The `alloc_group` call to `__malloc_alloc_meta`. After block 131 pushes its return
address, `am_satisfies` supplies the return to block 132 through every syscall reply. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call KeptBytes AllInjective NumDisjoint savedControls ExecWithin)
open ProvableZdr.Llama2c.StackWords

noncomputable def saveRequest (v : Regs) (m : KernelData) : KernelData :=
  memStore m (word v 4 + 16) (word v 7)

noncomputable def metaCallMem (v : Regs) (m : KernelData) : KernelData :=
  memStore (saveRequest v m) (word v 4 - 8) (0x4075e7 : BitVec 64)

private theorem classes_rip :
    place_alloc_slot.pc Fn.alloc_slot.code 590 + 7 +
      BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 17) = sizeClassesAddr := by
  decide +kernel

/-- The three register assignments before entering the callee. The class word load
sees the preceding save of the request. -/
structure MetaCallRegs (v : Regs) (m : KernelData) (u : Regs) : Prop where
  rsp : word u 4 = word v 4 - 8
  table : word u 8 = sizeClassesAddr
  units : word u 13 = (memLoad (saveRequest v m) (sizeClassesAddr + (word v 14 <<< 1)) 16).setWidth 64
  kept : ∀ i (hi : i < Reg.count), i ≠ 4 → i ≠ 8 → i ≠ 13 → u[i] = v[i]

theorem b131_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (ws : Writable image.code m (word v 4 + 16) 8) (wr : Writable image.code m (word v 4 - 8) 8)
    (rd : Readable m (sizeClassesAddr + (word v 14 <<< 1)) 2) :
    ∃ u, (blk 131 Fn.alloc_slot.b131 v m s).blockStep image =
        .ofOption (Thread.enterFn image "__malloc_alloc_meta" u (metaCallMem v m)
          (.call "alloc_slot" 132 (some ⟨64, 0x4075e7⟩) :: s)) ∧ MetaCallRegs v m u := by
  have pc : place_alloc_slot.pc Fn.alloc_slot.code 594 = 0x4075e7 := by decide +kernel
  have ws' : Writable image.code m (Value.get 64 v[4] + 16) 8 := ws
  have wr' := wr.memStore (word v 4 + 16) (word v 7)
  have rd' := rd.memStore (word v 4 + 16) (word v 7)
  simp only [word] at wr' rd'
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b131_eval]
  simp only [classes_rip, ws', wr', rd', pc, ↓reduceIte]
  refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
  alloc_slot_regs

/-- Block 132 spills two copies of the returned meta pointer with `movaps`, including
on the null path. RBP keeps the pointer and R13 receives the slot stride in bytes. -/
theorem b132_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (word v 4) 16) (align : (word v 4).toNat % 16 = 0) :
    let xmm := movdSpec 64 128 (word v 0)
    let m' := memStore m (word v 4) (punpcklSpec 64 xmm xmm)
    ∃ u, (blk 132 Fn.alloc_slot.b132 v m s).blockStep image =
        .next (if word v 0 = 0 then blk 108 Fn.alloc_slot.b108 u m' s else blk 133 Fn.alloc_slot.b133 u m' s) ∧
      word u 5 = word v 0 ∧ word u 13 = ((word v 13).setWidth 32 <<< 4).signExtend 64 ∧
      ∀ i (hi : i < Reg.count), i ≠ 5 → i ≠ 13 → i ≠ 19 → i ≠ 24 → u[i] = v[i] := by
  dsimp only
  have ready : Writable image.code m (Value.get 64 v[4]) 16 ∧ (Value.get 64 v[4]).toNat % 16 = 0 :=
    ⟨w, align⟩
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b132_eval]
  simp only [ready, true_and, ↓reduceIte, X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  by_cases h : word v 0 = 0
  · have zero : (Value.get 64 v[0] == 0) = true := beq_iff_eq.mpr h
    simp only [zero, ↓reduceIte, ite_eq_left h]
    refine ⟨?_, ?step, ?rbp, ?stride, ?kept⟩
    case step => alloc_slot_jump
    case rbp => rfl
    case stride => rfl
    case kept => alloc_slot_regs
  · have nonzero : (Value.get 64 v[0] == 0) = false := by simpa [word] using h
    simp only [nonzero, Bool.false_eq_true, ↓reduceIte, ite_eq_right h]
    refine ⟨?_, ?step, ?rbp, ?stride, ?kept⟩
    case step => alloc_slot_jump
    case rbp => rfl
    case stride => rfl
    case kept => alloc_slot_regs

/-- Invoke `am_satisfies` at the actual call site. The caller supplies the entry
invariant and a continuation at block 132 for each verified allocator post. -/
theorem allocMeta_segment {K : Knows} {L : Lifting image K} {α : Type}
    {tid : Tid} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {budget : Nat} {acc : List α} (c : HeapCall) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (task : CallsTaskEntry m tid)
    (ws : Writable image.code m (word v 4 + 16) 8) (wr : Writable image.code m (word v 4 - 8) 8)
    (rd : Readable m (sizeClassesAddr + (word v 14 <<< 1)) 2)
    (pre : ∀ u, MetaCallRegs v m u → AmPre { c with call := ⟨u, metaCallMem v m⟩ } u (metaCallMem v m))
    (resume : ∀ u, MetaCallRegs v m u → ∀ o rs H', (∀ r ∈ rs, HeapReply (metaCallMem v m).current r) →
      AmPost { c with call := ⟨u, metaCallMem v m⟩ } o H' →
      CallsSegment L tid obs Q budget (acc ++ callsObserved obs rs) (blk 132 Fn.alloc_slot.b132 o.values o.store s)) :
    CallsSegment L tid obs Q (8 + (1 + callsBudget image "__malloc_alloc_meta" amSpec 0 + 1 + budget))
      acc (blk 131 Fn.alloc_slot.b131 v m s) := by
  obtain ⟨u, call, regs⟩ := b131_call v m s ws wr rd
  have entered : Thread.enterFn image "__malloc_alloc_meta" u (metaCallMem v m)
      (.call "alloc_slot" 132 (some ⟨64, 0x4075e7⟩) :: s) = some
        (AM.blk 0 Fn.__malloc_alloc_meta.b0 u (metaCallMem v m)
          (.call "alloc_slot" 132 (some ⟨64, 0x4075e7⟩) :: s)) := by
    rw [Thread.enterFn_of_func AM.func_am]; rfl
  obtain ⟨n, t, path, hn, step, fnEq, stk, _⟩ := steps_to_last
    (t := blk 131 Fn.alloc_slot.b131 v m s) func_alloc_slot (by rw [call, entered]; simp)
  have hn8 : n ≤ 8 := by
    have : max 1 (((Fn.alloc_slot.ir place_alloc_slot).counts 131).length - 0) ≤ 8 := by decide
    exact Nat.le_trans (Nat.le_of_lt hn) this
  have local131 : ExpiryLocalImage image → ExpiryLocal image.code (Fn.alloc_slot.b131 place_alloc_slot) :=
    fun loc => loc "alloc_slot" _ 131 _ func_alloc_slot rfl
  refine (CallsInvariant.steps (b := 1 + callsBudget image "__malloc_alloc_meta" amSpec 0 + 1 + budget)
    local131 path ?_).mono (by omega)
  obtain ⟨b₁, save⟩ := (KeptBytes.store m (word v 4 + 16) (word v 7)).eq
  obtain ⟨b₂, push⟩ := (KeptBytes.store (saveRequest v m) (word v 4 - 8) (0x4075e7 : BitVec 64)).eq
  have task' : CallsTaskEntry (metaCallMem v m) tid := by
    apply task.of_tasks
    · rw [metaCallMem, push]
      change (saveRequest v m).current = m.current
      rw [saveRequest, save]
    · rw [metaCallMem, push]
      change (saveRequest v m).tasks = m.tasks
      rw [saveRequest, save]
  apply SatisfiesCalls.call_cont AM.am_satisfies (c := { c with call := ⟨u, metaCallMem v m⟩ })
    (Nat.zero_le _) (pre u regs) task'.current task'.alone
    (fun hi => (stepsN_expiredKernel hi (local131 hi) path 0 {} ⟨.monotonic, 0⟩ default).2.1)
    (by rw [step, call, fnEq, stk])
  · intro o rs post
    obtain ⟨shapes, H', am⟩ := post
    have tag := am.returns.1
    change o.tag = some ⟨64, memLoad (metaCallMem v m) (word u 4) 64⟩ at tag
    rw [regs.rsp, metaCallMem, memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
      (wr.memStore _ _)] at tag
    rw [fnEq, stk]
    exact ⟨_, ret_call_next image "alloc_slot" 132 _ s o _ (Fn.alloc_slot.b132 place_alloc_slot)
      (by rw [tag]; simp [Frame.accepts]) func_alloc_slot rfl, resume u regs o rs H' shapes am⟩
  · intro _ _ _ impossible
    exact impossible.elim

theorem b108_failure (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 108 Fn.alloc_slot.b108 v m s).blockStep image = .next (blk 33 Fn.alloc_slot.b33 w m s) ∧
      word w 0 = 0xffffffff ∧ ∀ i (hi : i < Reg.count), i ≠ 0 → w[i] = v[i] := by
  rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b108_eval]
  refine ⟨?_, ?step, ?result, ?kept⟩
  case step => alloc_slot_jump
  case result => rfl
  case kept => alloc_slot_regs

/-- A null `alloc_meta` result still executes the aligned store. It writes 16 zero bytes
at the frame base, then restores the saved words and returns -1 in EAX. The input heap
is the callee's post-heap, so it may include changes from failed system calls. -/
theorem meta_failure_return {E H} (c : Call) (v : Regs) (m : KernelData)
    (zero : word v 0 = 0) (inv : HeapInv E m H) (inj : AllInjective m)
    (sp : word v 4 = c.rsp - 88) (depth : 88 ≤ c.rsp.toNat) (align : c.rsp.toNat % 16 = 8)
    (write : Writable image.code m (word v 4) 16)
    (away : ∀ f ∈ H.fields, NumDisjoint f.range (word v 4, 16))
    (frame : SavedWords c m) (ret : c.Returnable) (ctrl : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin image 32 (blk 132 Fn.alloc_slot.b132 v m []) o ∧ c.Returns o ∧
      word o.values 0 = 0xffffffff ∧ o.values[22] = v[22] ∧
      o.store = memStore m (word v 4) (0 : BitVec 128) ∧ HeapInv E o.store H := by
  have aligned : (word v 4).toNat % 16 = 0 := sp ▸ (metaFrame_aligned c.rsp depth).2 align
  have spillZero : punpcklSpec 64 (movdSpec 64 128 (0 : BitVec 64)) (movdSpec 64 128 (0 : BitVec 64)) = 0 := by decide
  let mm := memStore m (word v 4) (0 : BitVec 128)
  obtain ⟨a, spilled, _, _, ka⟩ := b132_step v m [] write aligned
  rw [zero, ite_eq_left rfl, spillZero] at spilled
  have kept : KeptBytes m mm [(word v 4, 16)] := KeptBytes.store _ _ (0 : BitVec 128)
  have base : (word v 4).toNat = c.rsp.toNat - 88 := by rw [sp]; exact ProvableZdr.Llama2c.rsp_sub_toNat depth
  have saved' : SavedWords c mm := frame.kept kept (by
    intro i x hx
    obtain rfl := List.mem_singleton.mp hx
    have idx := i.isLt
    have off : (slot c i).toNat = c.rsp.toNat - 8 * i.val := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
    apply inj.apart (frame.rd i).1 write.1
    unfold NumDisjoint
    simp only [off, base]
    omega)
  have mem' : HeapMem E mm H := inv.2.1.frame inj kept (by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨write.1, away⟩)
  have inv' : HeapInv E mm H := ⟨inv.1, mem', inv.2.2.of_kept kept⟩
  obtain ⟨b, fail, val, kb⟩ := b108_failure a mm []
  have live (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h5 : i ≠ 5) (h13 : i ≠ 13) (h19 : i ≠ 19)
      (h24 : i ≠ 24) : b[i] = v[i] := (kb i hi h0).trans (ka i hi h5 h13 h19 h24)
  have rsp : word b 4 = word v 4 := congrArg (Value.get 64)
    (live 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have ctl : savedControls b = savedControls v := by
    unfold savedControls
    rw [live 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      live 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  obtain ⟨o, done_, returns, store, result, df⟩ := slot_return c b mm saved' (rsp.trans sp) ret (ctl.trans ctrl)
  refine ⟨o, ?_, returns, result.trans val, df.trans (live 22 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)), store, store ▸ inv'⟩
  exact (ExecWithin.next func_alloc_slot spilled (ExecWithin.next func_alloc_slot fail done_)).mono
    (by dsimp only [blk]; decide)

end ProvableZdr.Mallocng.AllocSlot

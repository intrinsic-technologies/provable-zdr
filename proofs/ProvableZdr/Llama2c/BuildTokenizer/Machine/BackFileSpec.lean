import ProvableZdr.Mallocng.ScratchDepth.FreeContract
import ProvableZdr.Mallocng.ScratchDepth.FileSite
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Llama2c.Img.Evals152

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call Range KeptBytes ExecWithin StepsLe)
open ProvableZdr.Llama2c.Musl.Mman.Unmap

/-- Maximum stack depth below `free`'s entry RSP for any 1,264-byte `FILE`
    allocation: 48 bytes to the child plus the class-21 main-proof window of 1,440 bytes. -/
def fileFreeScratch : Nat := 1488

theorem file_stack_inside {c : HeapCall} {offset n : Nat}
    (room : fileFreeScratch ≤ c.call.rsp.toNat) (cap : offset ≤ fileFreeScratch) (width : n ≤ offset) :
    Within (c.call.rsp - BitVec.ofNat 64 offset, n) (scratchBase c fileFreeScratch, fileFreeScratch) := by
  have a := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans cap room)
  have b := ProvableZdr.Llama2c.rsp_sub_toNat room
  simp only [Within, scratchBase, a, b]
  omega

theorem file_save_inside {c : HeapCall} {v m w} (pre : HeapPre c v m freeScratch none)
    (mem : w ∈ saveWrites c.call.rsp) :
    Within w (scratchBase c fileFreeScratch, fileFreeScratch) := by
  have room : fileFreeScratch ≤ c.call.rsp.toNat :=
    Nat.le_trans (by decide : fileFreeScratch ≤ freeScratch) pre.stack.1
  simp only [saveWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    exact file_stack_inside room (by decide) (by decide)

/-- Any nested group holding a 1,264-byte user allocation has size class ≥ 21. -/
theorem file_alloc_class {g : Meta} {s : Slot} (geom : SlotGeom g s)
    (live : s.occ = .user 1264) (nested : g.maplen = 0) : 21 ≤ g.sc := by
  have h1 : g.stride * s.idx ≤ 16 * s.offset := geom.inSlot.1
  have h2 : 16 * s.offset + 1264 + 4 ≤ g.stride * (s.idx + 1) := (geom.user 1264 live).1
  have hmul : g.stride * (s.idx + 1) = g.stride * s.idx + g.stride := by
    rw [Nat.mul_add, Nat.mul_one]
  have hstride : g.stride = 16 * sizeClass g.sc := by
    simp [Meta.stride, nested]
  have h80 : 80 ≤ sizeClass g.sc := by omega
  apply Nat.le_of_not_lt
  intro hlt
  have small : ∀ i : Fin 21, sizeClass i.val < 80 := by decide
  have hlt80 : sizeClass g.sc < 80 := small ⟨g.sc, hlt⟩
  omega


/-- Bound on the existing allocator contract, including the child CALL. -/
theorem file_child_depth {g : Meta} {s : Slot} (geom : SlotGeom g s)
    (live : s.occ = .user 1264) : 48 + ntfScratch g ≤ fileFreeScratch := by
  by_cases nested : g.maplen = 0
  · have := file_alloc_class geom live nested
    simp only [ntfScratch, nested, ite_true, fileFreeScratch]
    omega
  · simp [ntfScratch, nested, fileFreeScratch]

theorem file_depth_class21 {g : Meta} (nested : g.maplen = 0) (cls : g.sc = 21) :
    48 + ntfScratch g = fileFreeScratch := by
  simp [ntfScratch, nested, cls, fileFreeScratch]

/-- The child of fclose enters at rsp - 32. Its entire FILE window fits
    inside the 2,208-byte window of tokFcloseTimerReady. -/
theorem file_window_fits : 32 + fileFreeScratch ≤ 2208 := by decide

/-- A refined write set for the actual recursive run. HeapWF.metaOk makes
    class 63 a mapped leaf, and groupOk strictly increases class at each CALL.
    This describes writes, independently of the larger main-proof precondition. -/
def ntfWriteDepth (g : Meta) : Nat :=
  if g.maplen = 0 then 32 * (48 - g.sc) + 64 else 64

theorem ntfWriteDepth_parent {E H} {g parent : Meta} (wf : HeapWF E H) (member : g ∈ H.metas)
    (nested : g.maplen = 0) (larger : g.sc < parent.sc) :
    32 + ntfWriteDepth parent ≤ ntfWriteDepth g := by
  have valid := wf.metaOk g member
  have small : g.sc < 48 := valid.2.1.resolve_right fun cls => (valid.2.2.2.2 cls).2 nested
  simp only [ntfWriteDepth, nested, ite_true]
  split <;> omega

/-- Relative to main's base, the closer prompt byte is 1,097 below free entry.
    It lies strictly below the range of writes described by FileNtfFrame. -/
theorem file_prompt_below_writes {g : Meta} {s : Slot} (geom : SlotGeom g s)
    (live : s.occ = .user 1264) : 48 + ntfWriteDepth g < 1217 - 120 := by
  by_cases nested : g.maplen = 0
  · have := file_alloc_class geom live nested
    simp only [ntfWriteDepth, nested, ite_true]
    omega
  · simp [ntfWriteDepth, nested]

def fileNtfWrites (c : NtfCtx) : List Range :=
  let depth := ntfWriteDepth c.g
  (c.call.rsp - BitVec.ofNat 64 depth, depth + 8) :: c.H.footprint

def FileNtfFrame : Prop :=
  ∀ (c : NtfCtx) {t o}, NtfPre c c.call.args c.call.mem →
    Thread.enterFn image "nontrivial_free" c.call.args c.call.mem [] = some t →
    ExecWithin image (Ntf.ntfBound (64 - c.g.sc)) t o →
    KeptBytes c.call.mem o.store (fileNtfWrites c)

/-- Off-heap byte preservation outside the 1,488-byte stack frame and the two
    fixed non-stack ranges. The prompt byte B - 1217 is free.rsp - 1097 at
    this call. Its preservation needs the actual recursive write set. -/
def FileFreeBytes (c : HeapCall) (m : KernelData) : Prop :=
  ∀ x : BitVec 64, x.toNat < Memory.userLimit → OffHeap c.H c.H x.toNat →
    (OutsideAll (ownWrites c fileFreeScratch) x.toNat ∨
      (x = c.call.rsp - 1097 ∧ OutsideAll [(ctxAddr, ctxSize), (errnoAddr c.tp, 4)] x.toNat)) →
    memByte m x = memByte c.call.mem x

/-- Public `free` contract for NULL or any 1,264-byte `FILE` allocation,
    delivering `FileFreeBytes` (1,488-byte frame) and `RetiredPages` with no
    `MappedOwner` requirement. -/
def fileFreePagesSpec (Rule : KernelState × Decision → Prop) : CallsSpec where
  Ctx := HeapCall
  pre c args m := HeapPre c args m freeScratch none ∧
    (word args 7 = 0 ∨ (word args 7, 1264) ∈ c.H.allocs) ∧ HeapRuleAt c.call.mem.current Rule
  post c o rs := (freeSpec Rule).post c o rs ∧ FileFreeBytes c o.store ∧ RetiredPages c.call.mem o.store

theorem fileFreePages_scratch_le {c o rs Rule} (post : (fileFreePagesSpec Rule).post c o rs) :
    ∃ H, HeapPost c o H fileFreeScratch none ∧
      H.allocs = c.H.allocs.filter (·.1 != word c.call.args 7) ∧ BytesKept c.call.mem o.store H.allocs := by
  obtain ⟨⟨_, H, body, rest⟩, bytes, _⟩ := post
  refine ⟨H, { body with frame := ⟨body.frame.mappings, ?_, body.frame.files, body.frame.kernel⟩ }, rest⟩
  intro x low off out
  exact bytes x low (fun r hr => off r (List.mem_append_left _ ((List.mem_append.mp hr).elim id id))) (.inl out)

theorem fileFreePages_expiry (Rule : KernelState × Decision → Prop) (c : HeapCall)
    (rs : List (KernelState × Decision)) (o : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (fileFreePagesSpec Rule).post c { o with store := k } rs) := by
  rintro k file opened state deadline time hf ht hd ⟨post, bytes, pages⟩
  exact ⟨post_expiry Rule c rs o k file opened state deadline time hf ht hd post, bytes, pages⟩


end ProvableZdr.Mallocng.Free

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call)

/-- Remaining allocator obligation on the frozen heap model. -/
def FilePageBudget (rule : KernelState × Decision → Prop) : Prop :=
  ∀ limit, CallsBudgetAt image "__libc_free" (Free.fileFreePagesSpec rule) limit (65275 + Free.mappedBudget)

set_option maxRecDepth 8192 in
/-- Concrete `CallsBudgetAt` bound (`1 + (65275 + Free.mappedBudget)`) for the
    exported `free` symbol under `Free.fileFreePagesSpec`. -/
theorem free_file_pages_budget_of_libc (Rule : KernelState × Decision → Prop) (budget : FilePageBudget Rule) (limit : Nat) :
    CallsBudgetAt image "free" (Free.fileFreePagesSpec Rule) limit (1 + (65275 + Free.mappedBudget)) := by
  have run := budget limit
  intro c args m small pre stack
  obtain ⟨ha, hm⟩ := pre.1.holds
  subst args; subst m
  have lookup : image.func "free" = some (Fn.free.ir place_free) :=
    Image.ofList_func (code := code) namesNodup (e := ⟨Fn.free.fn, place_free⟩)
      (i := entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "free")) rfl
  let t : Thread KernelData := ⟨"free", 0, 0, ⟨c.call.args, Fn.free.b0 place_free, c.call.mem⟩, stack⟩
  have start : Thread.enterFn image "free" c.call.args c.call.mem stack = some t := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have front : ∃ w, t.blockStep image = .ofOption (Thread.enterFn image "__libc_free" w c.call.mem stack) ∧
      let d := { c with call := ⟨w, c.call.mem⟩ }
      (Free.fileFreePagesSpec Rule).pre d w c.call.mem ∧
      ∀ o rs, (Free.fileFreePagesSpec Rule).post d o rs → (Free.fileFreePagesSpec Rule).post c o rs := by
    refine ⟨?_, ?jump, ?_⟩
    case jump => rw [Thread.blockStep_enter lookup, Fn.free.b0_eval, Thread.transfer_jump_fn]
    dsimp only
    have hp := pre.1
    refine ⟨⟨?_, pre.2⟩, fun o rs post => ?_⟩
    · exact ⟨⟨rfl, rfl⟩, hp.ret, hp.inj, hp.inv, hp.errno, hp.fs, hp.df, hp.stack, hp.keepApartAtLeastOne,
        hp.keepMappedAtLeastOne, hp.scratchApart, hp.sys, hp.auxv, hp.rspAlign, hp.tlsApart, hp.code, hp.room⟩
    · obtain ⟨⟨trace, H, body, rest⟩, bytes, pages⟩ := post
      exact ⟨⟨trace, H, ⟨body.returns, body.inv, body.inj, body.errno, body.keep,
        ⟨body.frame.mappings, body.frame.bytes, body.frame.files, body.frame.kernel⟩, body.sys,
        body.dataBase, body.keepAfterAtLeastOne, body.df, body.charge, body.cold⟩, rest⟩, bytes, pages⟩
  obtain ⟨w, jump, hp, adapt⟩ := front
  obtain ⟨u, enter, seg⟩ := run { c with call := ⟨w, c.call.mem⟩ } w c.call.mem small hp stack
  rw [enter] at jump
  refine ⟨t, start, fun K L tid cur alone α obs acc => ?_⟩
  apply CallsInvariant.steps (fun loc => loc.enterFn start)
    (show StepsN image 1 t u from StepsN.of_blockStep (F := Fn.free.ir place_free) lookup jump)
  apply ProvableZdr.Llama2c.Calls.mapEnd (seg K L tid cur alone α obs acc)
  intro observed thread finish
  rcases finish with ⟨F, o, rs, fn, pc, frames, ret, post, accum⟩ | ⟨_, rs, stop, _⟩
  · exact .inl ⟨F, o, rs, fn, pc, frames, ret, adapt o rs post, accum⟩
  · exact stop.elim

/-- The exported `free` symbol inherits the unconditional 1,488-byte `FILE` free
    contract (`fileFreePagesSpec`). -/
theorem free_file_pages_of_libc (Rule : KernelState × Decision → Prop) (budget : FilePageBudget Rule) :
    SatisfiesCalls image "free" (Free.fileFreePagesSpec Rule) :=
  fun limit => ⟨1 + (65275 + Free.mappedBudget), free_file_pages_budget_of_libc Rule budget limit⟩

namespace ScratchDepth.Interior

open LinuxUser

/-- Ranked physical-RET restart certificate for `free_file_pages` (consumed by
    `AllocatorScope` / `TableScope`). -/
theorem free_file_pages_rankedReturn_of_libc (rule : KernelState × Decision → Prop) (budget : FilePageBudget rule) :
    AdmittedReturn "free" (Free.fileFreePagesSpec rule)
      (fun l entry start stack => RankedReturn l entry start stack (Free.fileFreePagesSpec rule)) :=
  rankedReturn_of_contract (free_file_pages_of_libc rule budget) (by decide)
    (fun _ _ _ h => ⟨h.1.sys.ready.quiet, h.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current, rule, fun _ _ p => p.1.1, fun _ _ _ p seen => ⟨⟨seen, p.1.2⟩, p.2⟩⟩)
    (fun _ _ _ _ h => h.elim) (fun c o rs => Free.fileFreePages_expiry rule c rs o)

end ScratchDepth.Interior
end ProvableZdr.Mallocng

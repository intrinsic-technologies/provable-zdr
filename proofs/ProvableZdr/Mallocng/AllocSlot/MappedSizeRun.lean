import ProvableZdr.Mallocng.AllocSlot.BounceCounts
import ProvableZdr.Mallocng.AllocSlot.SequenceRollover
import ProvableZdr.Mallocng.AllocSlot.GroupCountChoice
import ProvableZdr.Mallocng.AllocSlot.NestedGroup

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word AllInjective)

private theorem seq54 : (Fn.alloc_slot.ir place_alloc_slot).blocks 54 = some (Fn.alloc_slot.b54 place_alloc_slot) := rfl
private theorem seq78 : (Fn.alloc_slot.ir place_alloc_slot).blocks 78 = some (Fn.alloc_slot.b78 place_alloc_slot) := rfl

private theorem sequenceTest {E H entry m} (v : Regs) (s : List (Frame KernelData))
    (state : CounterState E H entry m) (code : E.code = image.code) :
    ∃ w z, StepsLe image 288 (blk 53 Fn.alloc_slot.b53 v m s) (blk 54 Fn.alloc_slot.b54 w z s) ∧
      CounterRegs v w ∧ CounterState E H entry z := by
  have out := Fn.alloc_slot.b53_eval image.code m place_alloc_slot v
  split at out
  · obtain ⟨a, first, keep⟩ : ∃ a, (blk 53 Fn.alloc_slot.b53 v m s).blockStep image =
        .next (blk 78 Fn.alloc_slot.b78 a m s) ∧ CounterRegs v a := by
      rw [Thread.blockStep_enter func_alloc_slot, out]
      exact ⟨_, mapLocal seq78 _ _ _ _, rfl, rfl⟩
    obtain ⟨w, z, path, _, kw, mem⟩ := sequence_rollover a s state code
    exact ⟨w,z,(StepsLe.blockAt (n:=8) func_alloc_slot first (by decide)).trans path,keep.trans kw,mem⟩
  · obtain ⟨w, first, keep⟩ : ∃ w, (blk 53 Fn.alloc_slot.b53 v m s).blockStep image =
        .next (blk 54 Fn.alloc_slot.b54 w m s) ∧ CounterRegs v w := by
      rw [Thread.blockStep_enter func_alloc_slot, out]
      exact ⟨_, mapLocal seq54 _ _ _ _, rfl, rfl⟩
    exact ⟨w,m,(StepsLe.blockAt (n:=8) func_alloc_slot first (by decide)).mono (by decide),keep,state⟩

theorem MapPlanKeeps.sizeClass {v w} (keep : MapPlanKeeps v w) : word w 12 = word v 12 :=
  congrArg (fun xs => Value.get 64 (List.getD xs 3 v[12])) keep

/-- From the first bounce test to the anonymous mapping call. The count
and byte length in the actual call registers include the singleton path. -/
theorem mapped_size_run {E H m} (v : Regs) (s : List (Frame KernelData)) (sc usage n : Nat)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code = image.code)
    (cls : sc < 48) (small : n < 131052) (rbx : word v 3 = BitVec.ofNat 64 (groupCount sc usage))
    (r12 : word v 12 = BitVec.ofNat 64 sc) (r15 : word v 15 = ctxAddr)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) (req : word v 7 = BitVec.ofNat 64 n) :
    ∃ w z planned, StepsLe image 532 (blk 44 Fn.alloc_slot.b44 v m s) (blk 65 Fn.alloc_slot.b65 w z s) ∧
      MapPlanKeeps v w ∧ CounterState E H m z ∧
      (planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5) ∧ ChosenMapPages sc planned n w := by
  obtain ⟨a, m', bounce, ka, sa⟩ := group_bounce_path v s sc (.start inv inj) code cls r12 r15
  obtain ⟨b, m'', seq, kb, sb⟩ := sequenceTest a s sa code
  have keep := ka.trans kb
  obtain ⟨_, _, _, w, planned, choice, finish, counts, fit⟩ :=
    mapped_count_choice b m'' s sc usage n sb.inv sb.inj code cls small (keep.1.trans rbx)
      (keep.2.sizeClass.trans r12) (keep.context.trans r15) (keep.2.stride.trans stride) (keep.2.request.trans req)
  exact ⟨w, writeSequence b m'', planned, (bounce.trans seq).trans choice, keep.2.trans finish,
    sb.put (k:=0x390) (by decide) (by decide) _, counts, fit⟩

/-- The callee-saved registers, direction flag and thread-control values used
by the allocator continuation. -/
def mapCalleeRegs (v : Regs) : List Value :=
  [v[4], v[5], v[12], v[13], v[14], v[15], v[22], v[39], v[53]]

theorem MapPlanKeeps.callee {v w} (keep : MapPlanKeeps v w) : mapCalleeRegs w = mapCalleeRegs v :=
  congrArg (fun xs => xs.eraseIdx 2) keep

/-- The mapped-group branch after obtaining an issued meta slot, through
all count, bounce and sequence branches up to the actual mmap call site. -/
theorem mapped_group_to_call {E H m} (v : Regs) (s : List (Frame KernelData)) (sc n : Nat)
    (inv : HeapInv E m H) (inj : AllInjective m) (code : E.code = image.code)
    (cls : sc < 48) (small : n < 131052) (ctx : word v 15 = ctxAddr)
    (r12 : word v 12 = BitVec.ofNat 64 sc) (index : word v 14 = BitVec.ofNat 64 sc)
    (stride : word v 13 = BitVec.ofNat 64 (16 * sizeClass sc)) (request : Readable m (word v 4 + 16) 8)
    (arg : memLoad m (word v 4 + 16) 64 = BitVec.ofNat 64 n)
    (mapped : 2048 < 16 * (sizeClass sc * groupCount sc (memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64).toNat) + 16) :
    let usage := (memLoad m (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) 64).toNat
    ∃ w z planned, StepsLe image 1252 (blk 133 Fn.alloc_slot.b133 v m s) (blk 65 Fn.alloc_slot.b65 w z s) ∧
      mapCalleeRegs w = mapCalleeRegs v ∧ word w 7 = BitVec.ofNat 64 n ∧ CounterState E H m z ∧
      (planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5) ∧ ChosenMapPages sc planned n w := by
  intro usage
  obtain ⟨a, select, _, req, count, _, _, keep⟩ :=
    mapped_group_path v s sc cls inv.2.1 ctx r12 index stride request mapped
  have proj (i : Nat) (hi : i < Reg.count) (ok : i ∈ [4,5,12,13,14,15,22,39,53]) : a[i] = v[i] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply keep <;> decide
  have callee : mapCalleeRegs a = mapCalleeRegs v := by
    unfold mapCalleeRegs
    rw [proj 4 (by decide) (by decide), proj 5 (by decide) (by decide), proj 12 (by decide) (by decide), proj 13 (by decide) (by decide), proj 14 (by decide) (by decide), proj 15 (by decide) (by decide), proj 22 (by decide) (by decide), proj 39 (by decide) (by decide), proj 53 (by decide) (by decide)]
  obtain ⟨w,z,planned,sizing,k,mem,counts,fit⟩ := mapped_size_run a s sc usage n inv inj code cls small count
    ((congrArg (Value.get 64) (proj 12 (by decide) (by decide))).trans r12)
    ((congrArg (Value.get 64) (proj 15 (by decide) (by decide))).trans ctx)
    ((congrArg (Value.get 64) (proj 13 (by decide) (by decide))).trans stride) (req.trans arg)
  exact ⟨w,z,planned,select.trans sizing,k.callee.trans callee,k.request.trans (req.trans arg),mem,counts,fit⟩

end ProvableZdr.Mallocng.AllocSlot

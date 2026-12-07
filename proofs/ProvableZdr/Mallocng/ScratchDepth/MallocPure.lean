import ProvableZdr.Mallocng.Malloc.OrdinaryClass
import ProvableZdr.Mallocng.Malloc.OversizePost

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word ExecWithin)
open Malloc

/-- The oversize rejection and the available-head allocation return without a kernel call. -/
def pureEligible (H : HeapState) (n : Nat) : Prop :=
  requestMax < n ∨ n < 131052 ∧ ∃ g ∈ H.metas,
    g.sc = AllocSlot.parentClass ((n+3)/16) ∧ H.active g.sc = g.addr ∧ g.avail ≠ 0

def PureMallocEntry (c : HeapCall) : Prop := pureEligible c.H (word c.call.args 7).toNat

def pureMallocSpec (Rule : KernelState × Decision → Prop) : CallsSpec where
  Ctx := HeapCall
  pre c args m := HeapPre c args m ∧ PureMallocEntry c ∧ HeapRuleAt c.call.mem.current Rule
  post c o rs := (mallocSpecAt 80 Rule).post c o rs

theorem malloc_expiry_at_depth (depth : Nat) (Rule : KernelState × Decision → Prop) (c : HeapCall)
    (rs : List (KernelState × Decision)) (o : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (mallocSpecAt depth Rule).post c {o with store:=k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨trace,H,h,bytes,result⟩
  refine ⟨trace,H,⟨h.returns,h.inv.expired,AllInjective.expired h.inj,h.errno.expired,h.keep,
    ⟨h.frame.mappings,h.frame.bytes,h.frame.files,h.frame.kernel.expiredKernel time hf ht hd⟩,
    h.sys.expiredKernel time hf ht hd,h.dataBase,fun a ha => ⟨(h.keepAfterAtLeastOne a ha).1,
      readable_expired (h.keepAfterAtLeastOne a ha).2⟩,h.df,h.charge,h.cold⟩,bytes,?_⟩
  rcases result with failure | ⟨nz,allocs,rd,wr⟩
  · exact .inl failure
  · exact .inr ⟨nz,allocs,readable_expired rd,writable_expired wr⟩

/-- The every-answer contract for either pure branch starts at the actual
implementation entry. Its stack footprint includes the deepest call at RSP−80. -/
theorem malloc_pure_scratch_le (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "__libc_malloc_impl" (pureMallocSpec Rule) := by
  intro limit
  refine ⟨468,?_⟩
  intro c args m _ pre stack
  obtain ⟨rfl,rfl⟩ := pre.1.holds
  have start (s : List (Frame KernelData)) :
      Thread.enterFn image "__libc_malloc_impl" c.call.args c.call.mem s =
        some (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem s) := by
    rw [Thread.enterFn_of_func func_malloc]; rfl
  have done_ : ∃ o, ExecWithin image 468 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) o ∧
      (pureMallocSpec Rule).post c o [] := by
    rcases pre.2.1 with large | ⟨small,g,member,cls,head,available⟩
    · obtain ⟨o,run,post⟩ := oversize_post_at_depth (Rule := Rule) (depth := 80) (by decide) (by decide) pre.1 large
      exact ⟨o,run.mono (by decide),post⟩
    · exact ordinary_nonempty_post_at_depth (Rule := Rule) (by decide) (by decide) pre.1 small member cls head available
  obtain ⟨o,run,post⟩ := done_
  refine ⟨_,start stack,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid entry α obs acc
  have result := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := pureMallocSpec Rule) (rs := []) (s := stack) (acc := acc)
    (L := L) (tid := tid) (obs := obs) run rfl (fun hi => hi.enterFn (start [])) post (malloc_expiry_at_depth 80 Rule c [])
  simp only [callsObserved,List.flatMap_nil,List.append_nil] at result
  exact result.mono (Nat.le_refl _)

/-- For a checked malloc post at depth ≤720 both caller sentinel bytes are
preserved, provided they lie outside the entry and return heap, context and errno. -/
theorem malloc_return_sentinels {c o H depth} (post : HeapPost c o H depth) (fits : depth ≤ 720)
    {B : BitVec 64} {offset : Nat} (site : offset = 216 ∨ offset = 264)
    (rsp : c.call.rsp = B - BitVec.ofNat 64 offset) (room : 1729 ≤ B.toNat) (low : B.toNat < Memory.userLimit)
    (external : ∀ j ∈ [1729,1217], let x := (B - BitVec.ofNat 64 j).toNat
      OffHeap c.H H x ∧ OutsideAll [(ctxAddr,ctxSize),(errnoAddr c.tp,4)] x) :
    memByte o.store (B-1729) = memByte c.call.mem (B-1729) ∧
    memByte o.store (B-1217) = memByte c.call.mem (B-1217) := by
  have keep (j : Nat) (hj : j ∈ [1729,1217]) (le : j ≤ B.toNat) (gap : offset+depth<j) :
      memByte o.store (B - BitVec.ofNat 64 j) = memByte c.call.mem (B - BitVec.ofNat 64 j) := by
    have below := sentinel_below rsp le gap
    obtain ⟨off,out⟩ := external j hj
    apply post.frame.bytes _ (by rw [ProvableZdr.Llama2c.rsp_sub_toNat le]; omega) off
    intro w hw
    simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact out _ (by simp)
    · exact out _ (by simp)
    · exact fun hit => (Nat.not_le_of_gt below) hit.1
  exact ⟨keep 1729 (by simp) room (by omega),keep 1217 (by simp) (by omega) (by omega)⟩

end ProvableZdr.Mallocng.ScratchDepth

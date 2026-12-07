import ProvableZdr.Mallocng.Free.Entry
import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Mallocng.View

/-! The public free postcondition under timer expiry and the complete null-pointer call. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs)

/-- The readable in-band header cannot precede address zero in user memory. -/
theorem alloc_nonzero {E H m} (inv : HeapInv E m H) {a : ProvableZdr.Llama2c.Range}
    (live : a ∈ H.allocs) : a.1 ≠ 0 := by
  obtain ⟨s, member, hs⟩ := List.mem_filterMap.mp live
  cases occ : s.occ with
  | group _ => simp [occ] at hs
  | user n =>
    simp only [occ, Option.some.injEq] at hs
    subst a
    obtain ⟨g, _, _, view⟩ := inv.slotView member
    have low := view.hdr4.1.1
    intro zero
    change s.ptr = 0 at zero
    rw [zero] at low
    exact (by decide : ¬ ((0 : BitVec 64) - 4).toNat + 1 ≤ Memory.userLimit) low

theorem post_expiry (Rule : KernelState × Decision → Prop) (c : HeapCall)
    (rs : List (KernelState × Decision)) (o : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => (freeSpec Rule).post c {o with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨trace, H, h, allocs, kept⟩
  refine ⟨trace, H, ⟨h.returns, h.inv.expired, AllInjective.expired h.inj, h.errno.expired,
    h.keep, ⟨h.frame.mappings, h.frame.bytes, h.frame.files, h.frame.kernel.expiredKernel time hf ht hd⟩,
    h.sys.expiredKernel time hf ht hd, h.dataBase, ?_, h.df, h.charge,h.cold⟩, allocs, kept⟩
  intro a ha
  exact ⟨(h.keepAfterAtLeastOne a ha).1, readable_expired (h.keepAfterAtLeastOne a ha).2⟩

/-- The null branch satisfies every clause of `freeSpec` with the entry heap. -/
theorem null_post {c : HeapCall} {Rule : KernelState × Decision → Prop}
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (nil : word c.call.args 7 = 0)
    {o : CFG.Output Value KernelData Reg.count} (returns : c.call.Returns o)
    (store : o.store = c.call.mem) (df : o.values[22] = c.call.args[22]) :
    (freeSpec Rule).post c o [] := by
  have trace : HeapTrace c.call.mem.current Rule [] :=
    by constructor <;> simp
  refine ⟨trace, c.H, ⟨returns, store ▸ pre.inv, store ▸ pre.inj, store ▸ pre.errno,
    ?_, ?_, store ▸ pre.sys, rfl, ?_, df ▸ pre.df,rfl,ColdReturn.refl _⟩, ?_, ?_⟩
  · rw [store]; exact fun _ _ _ _ => rfl
  · rw [store]
    exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, ⟨rfl, fun _ _ _ _ => rfl⟩,
      KernelKept.refl_of_space (pre.sys.space.imp fun _ h => h.1)⟩
  · exact fun a ha => ⟨(pre.keepApartAtLeastOne a ha).1, store ▸ pre.keepMappedAtLeastOne a ha⟩
  · rw [nil]; exact (List.filter_eq_self.2 fun a ha => by simpa using alloc_nonzero pre.inv ha).symm
  · rw [store]; exact fun _ _ _ _ => rfl

/-- The full calls game for the null branch, including timer expiries and arbitrary caller frames. -/
theorem null_segment {Rule : KernelState × Decision → Prop} {c : HeapCall}
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {s : List (Frame KernelData)}
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (nil : word c.call.args 7 = 0) :
    CallsSegment L tid obs (CallsEnd image (freeSpec Rule) c s tid obs acc) 3 acc
      (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem s) := by
  obtain ⟨o, run, returns, store, df⟩ := null_run c.call nil pre.ret
  have ent := enter0 c.call.args c.call.mem []
  have seg := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := freeSpec Rule) (rs := []) (s := s)
    (acc := acc) (L := L) (tid := tid) (obs := obs) run rfl
    (fun loc => loc.enterFn ent) (null_post pre nil returns store df) (post_expiry Rule c [])
  simp only [callsObserved, List.flatMap_nil, List.append_nil] at seg
  exact seg

end ProvableZdr.Mallocng.Free

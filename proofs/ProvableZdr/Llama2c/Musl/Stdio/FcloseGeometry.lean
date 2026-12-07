import ProvableZdr.Llama2c.Musl.Stdio.FcloseFields
import ProvableZdr.Llama2c.Musl.Stdio.FcloseSurvivors
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Geometry (a : Context) : Prop where
  heap : Mallocng.HeapInv a.E a.caller.mem a.H
  codeEq : a.E.code=code
  instructions : ∀ x∈a.E.code, FileHeap.Foreign a.E x.1 1

structure FreeView (a : Context) (k : KernelData) (H : Mallocng.HeapState) : Prop where
  heap : Mallocng.HeapInv a.E k H
  inj : AllInjective k
  owns : ∀ p n, FileHeap.owns H k p n ↔ FileHeap.owns a.H a.caller.mem p n ∧ p≠fp a.caller
  read : ∀ p n, FileHeap.Foreign a.E p n → Readable a.caller.mem p n → Readable k p n
  write : ∀ p n, FileHeap.Foreign a.E p n → Writable code a.caller.mem p n → Writable code k p n

/-- The completed close and free in this exact syscall history share the
indexed allocator poststate used by the public invariant. -/
def FreeAt (a : Context) (tid : Tid) (o : Out) (rs : Events) (H' : Mallocng.HeapState) : Prop :=
  ∃ mid records heapCalls v inner result, rs=records++heapCalls ∧ ClosedAt a tid mid records ∧
    HookArgs .file a.caller (a.beforeFree mid) v inner ∧ Mallocng.HeapPost (a.heap inner) result H' Mallocng.freeScratch none ∧ o.store=result.store ∧
    Mallocng.BytesKept inner.mem o.store H'.allocs ∧ ∀ e∈heapCalls, FileHeap.rule tid e

/-- Unlink and flush preserve the address space up to the allocator entry.
The returned heap owns exactly the surviving allocations. Foreign code and
static data retain their original permissions across the allocator call. -/
theorem Outcome.geometry {a tid o rs} (out : Outcome a tid o rs) (g : Geometry a) : ∃ H', FreeAt a tid o rs H' ∧ FreeView a o.store H' := by
  obtain ⟨_,_,_,mid,records,heapCalls,v,inner,result,H',history,closed,hook,heap,store,_,bytes,owns,rules⟩ := out
  obtain ⟨f,cb,flush,close,_,post⟩ := closed.calls
  have view := (releaseRangesFrame hook).space.trans ((Close.Post.readFrame post).1.trans (flushFrame flush close).space)
  refine ⟨H',⟨mid,records,heapCalls,v,inner,result,history,closed,hook,heap,store,bytes,rules⟩,store ▸ heap.inv,store ▸ heap.inj,owns,?_,?_⟩
  · intro p n fixed rd
    have atFree : Readable inner.mem p n := ⟨rd.1,Accessible.of_space' view rd.2⟩
    rw [store]; exact FileHeap.foreignReadable g.heap heap fixed atFree
  · intro p n fixed wr
    have atFree : Writable code inner.mem p n := ⟨wr.1,Accessible.of_space' view wr.2.1,fun x hx => Apart.of_space' view (wr.2.2 x hx)⟩
    rw [store,←g.codeEq]; exact FileHeap.foreignWritable g.heap heap fixed (g.codeEq ▸ atFree) g.instructions

theorem FreeView.heapAccess {a k H p} (v : FreeView a k H) (g : Geometry a) (own : FileHeap.owns H k p allocationBytes) :
    Readable k p fileBytes ∧ Writable code k p fileBytes ∧ Readable k (p+240) 1024 ∧ Writable code k (p+240) 1024 := by
  obtain ⟨rd,wr⟩ := FileHeap.allocationAccess v.heap own
  rw [g.codeEq] at wr
  have addr : (p+240).toNat=p.toNat+240 := toNat_add_ofNat rd.1 (show 240<allocationBytes by decide)
  have head : p.toNat+fileBytes≤p.toNat+allocationBytes := Nat.add_le_add_left (by decide) _
  exact ⟨rd.sub (Nat.le_refl _) head,wr.sub (Nat.le_refl _) head,
    rd.sub (by omega) (by rw [addr]; unfold allocationBytes fileBytes ungetBytes bufferBytes; omega),
    wr.sub (by omega) (by rw [addr]; unfold allocationBytes fileBytes ungetBytes bufferBytes; omega)⟩

theorem FreeView.apartForeign {a k H p n q len} (v : FreeView a k H) (own : FileHeap.owns H k p n)
    (fixed : FileHeap.Foreign a.E q len) (low : q.toNat+len≤Memory.userLimit) : Apart k p n q len := by
  obtain ⟨r,hr,_,lo,hi⟩ := FileHeap.allocationRegion v.heap own
  obtain ⟨f,mem,bottom,top⟩ := fixed
  have sep := v.heap.1.regionsForeign r hr f mem
  have bound := v.heap.1.regionsLow r hr
  apply v.inj.apart (by omega) low
  change r.base.toNat+r.len≤f.1.toNat ∨ f.1.toNat+f.2≤r.base.toNat at sep
  change p.toNat+n≤q.toNat ∨ q.toNat+len≤p.toNat; omega

end ProvableZdr.Llama2c.Musl.Stdio.Fclose

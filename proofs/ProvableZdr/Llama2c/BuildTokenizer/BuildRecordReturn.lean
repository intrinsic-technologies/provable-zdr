import ProvableZdr.Llama2c.BuildTokenizer.BuildAfterRecordRead
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordGuard
import ProvableZdr.Llama2c.BuildTokenizer.FileHeapFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
open Llama2c.ReadCheckpoint (RegularFileRoom)
open Basic.Frame (freadWrites Survives Mapped)

structure EnteredItem (e : OpenEnv) (pages : ReadFileVector.Pages) (H : HeapState) (caller c : Call)
    (keep : List Range) (pos left : Nat) : Prop extends GuardedRead e pages H caller c keep pos left where
  room : RegularFileRoom c 1112 .tokenizer
  destination : HeapSafe H e.tp (Fread.dst c,(Fread.size c).toNat)
  item : File.Item c e.streams.tok pos left pages Spec.Llama2c.tokBytes.toList e.initial

theorem GuardedRead.safeAllocation {e pages H caller c keep pos left a n x}
    (g : GuardedRead e pages H caller c keep pos left) (own : (a,n)∈H.allocs) (sub : Within x (a,n)) :
    HeapSafe H e.tp x := by
  have foreign : FileHeap.Foreign e.env e.tp 8 := by
    rw [g.layout.tpEq]; exact ⟨_,g.layout.dataSeg,by decide,by decide⟩
  exact allocSafe g.heap.inv own sub (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub
    (alloc_foreign g.heap.inv own foreign).symm) (Nat.le_trans sub.2 (FileHeap.allocationAccess g.heap.inv own).1.1)

theorem EnteredItem.safeWrites {e pages H caller c keep pos left}
    (g : EnteredItem e pages H caller c keep pos left) (w : Range) (hw : w∈freadWrites c) :
    HeapSafe H (word c.args 53) w := by
  rw [g.fs]
  simp only [freadWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · apply g.heap.windowSafe
    refine ⟨1312,by decide,by change 256≤1312+56; decide,?_⟩
    rw [g.sp]; change (caller.rsp-1056)-256=caller.rsp-1312; bv_omega
  · exact g.safeAllocation (g.file.streams.heapFiles ⟨Fread.fp c,.tokenizer⟩ List.mem_cons_self).2.1
      ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact g.destination
  · have err : Musl.errnoSlotOf c.args c.mem=errnoAddr e.tp := by
      change Musl.errnoSlot c.mem (word c.args 53)=errnoAddr e.tp
      unfold Musl.errnoSlot errnoAddr; rw [g.fs,g.heap.errno.2.1]
    rw [err]
    have off := g.heap.errnoOff
    exact ⟨off.low,fun _ hf => fieldApart g.heap.inv.1.layout off hf,by rw [g.layout.tpEq]; unfold NumDisjoint; decide⟩

/-- The completed item reestablishes the caller's complete allocator context
    and FILE cursor. The frame describes every other mapped byte which can
    be used by the next machine cutpoint. -/
theorem EnteredItem.afterFull {e pages H caller c keep pos left o log}
    (g : EnteredItem e pages H caller c keep pos left) (post : Fread.regularSpec.post c o log)
    (yes : word o.values 0=1) :
    HeapHere e.env H e.tp keep o.store caller.rsp 32712 56 ∧
    (∃ next, RecordFile e pages H o.store (Fread.fp c) (pos+(Fread.size c).toNat) next) ∧
    Survives c.mem o.store (freadWrites c) := by
  have read := g.heap.errno.1
  have fsRead : Readable c.mem (word c.args 53) 8 := g.fs ▸ read
  have apart := fun w hw => g.window.injective.apart fsRead.1 (g.safeWrites w hw).1 (g.safeWrites w hw).2.2
  have low := g.window.low
  obtain ⟨frame,view⟩ := Basic.Frame.fread_frame g.item.ready post (by omega) g.room.allocated.1 g.room.destWrite.1 apart
  have rd {a n} (r : Readable c.mem a n) : Readable o.store a n := ⟨r.1,Accessible.of_space' view r.2⟩
  have wr {a n} (w : Writable e.env.code c.mem a n) : Writable e.env.code o.store a n :=
    ⟨w.1,Accessible.of_space' view w.2.1,fun x hx => Apart.of_space' view (w.2.2 x hx)⟩
  have fsKept : memLoad o.store e.tp 64=memLoad c.mem e.tp 64 := by
    apply frame.load (Mapped.of_readable read)
    intro w hw; exact g.fs ▸ apart w hw
  have own := (g.file.streams.heapFiles ⟨Fread.fp c,.tokenizer⟩ List.mem_cons_self).2.1
  obtain ⟨file,sys,_⟩ := g.file.afterFread g.item post yes
  exact ⟨⟨g.heap.window.of_space view,g.item.fullHeap g.room g.heap.inv g.safeWrites fsRead post yes,sys,
    ⟨rd read,fsKept.trans g.heap.errno.2.1,rd g.heap.errno.2.2.1,wr g.heap.errno.2.2.2⟩,
    g.heap.tpOut,g.heap.stackOff,g.heap.tpOff,g.heap.errnoOff,fun z => (initOfAlloc g.heap.inv own z).elim,
    g.heap.keepOff,fun k hk => rd (g.heap.keepMapped k hk)⟩,file,frame⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build

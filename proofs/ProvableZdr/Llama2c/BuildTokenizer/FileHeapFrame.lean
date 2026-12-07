import ProvableZdr.Llama2c.BuildTokenizer.FileReadRoom
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Fread

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls
open Llama2c.ReadCheckpoint (RegularFileRoom)
open Basic.Frame (Mapped Survives freadWrites)

private theorem heapAfter {E H m k W} (inv : HeapInv E m H) (inj : AllInjective m)
    (before : HeapSys m) (fs : k.fileSystem=m.fileSystem) (view : Memory.space k=Memory.space m)
    (frame : Survives m k W)
    (safe : ∀ w∈W, w.1.toNat+w.2≤Memory.userLimit ∧ ∀ f∈H.fields, NumDisjoint f.range w) : HeapInv E k H := by
  have rd {p n} (a : Readable m p n) : Readable k p n := ⟨a.1,Accessible.of_space' view a.2⟩
  have wr {p n} (a : Writable E.code m p n) : Writable E.code k p n :=
    ⟨a.1,Accessible.of_space' view a.2.1,fun x hx => Apart.of_space' view (a.2.2 x hx)⟩
  have mem := inv.2.1
  have data := inv.2.2
  refine ⟨inv.1,⟨?_,fun r hr yes => ⟨rd (mem.rw r hr yes).1,wr (mem.rw r hr yes).2⟩,
    rd mem.ctxRW.1,wr mem.ctxRW.2⟩,?_,?_,?_,?_,?_⟩
  · intro f hf
    have field := mem.fields f hf
    have width : 8*f.width/8=f.width := by omega
    refine ⟨rd field.1,(frame.load (n:=8*f.width) (by rw [width]; exact Mapped.of_readable field.1) ?_).trans field.2⟩
    rw [width]
    exact fun w hw => inj.apart field.1.1 (safe w hw).1 ((safe w hw).2 f hf)
  · rw [view]; exact data.budget
  · intro r hr x low high p off found
    rw [fs]; exact data.noFile r hr x low high p off (view ▸ found)
  · intro r hr x low high; rw [view]; exact data.regionsAnon r hr x low high
  · intro x hx
    obtain ⟨pos,covered⟩ := data.foreignMapped x hx
    exact ⟨pos,fun i hi => view ▸ covered i hi⟩
  · intro sp actual
    obtain ⟨old,initial,_⟩ := before.space
    have selected : sp=old := by simpa [Memory.space,actual,initial] using view
    exact selected ▸ data.brk old initial

/-- A complete item leaves the same allocator state, including the physical
    metadata, anonymous heap regions, foreign mappings and program break. -/
theorem Item.fullHeap {E H c id pos left pages bytes initial above o log}
    (item : Item c id pos left pages bytes initial) (room : RegularFileRoom c above .tokenizer)
    (inv : HeapInv E c.mem H)
    (safe : ∀ w∈freadWrites c, HeapSafe H (word c.args 53) w)
    (tpRead : Readable c.mem (word c.args 53) 8)
    (post : Fread.regularSpec.post c o log) (yes : word o.values 0=1) : HeapInv E o.store H := by
  have inj := room.window.injective
  have fs := fun w hw => inj.apart tpRead.1 (safe w hw).1 (safe w hw).2.2
  have low := room.window.low
  obtain ⟨frame,view⟩ := Basic.Frame.fread_frame item.ready post (by omega) room.allocated.1 room.destWrite.1 fs
  have progress := (result item.room item.ready item.source item.file item.cursor post).1 yes
  exact heapAfter inv inj item.source.sys (progress.tree.trans item.source.tree.symm) view frame
    (fun w hw => ⟨(safe w hw).1,(safe w hw).2.1⟩)

end ProvableZdr.Llama2c.BuildTokenizer.File

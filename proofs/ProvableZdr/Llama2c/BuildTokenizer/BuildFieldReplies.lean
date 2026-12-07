import ProvableZdr.Llama2c.BuildTokenizer.BuildFieldState
import ProvableZdr.Llama2c.BuildTokenizer.BuildPieceState

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
open Llama2c.ReadCheckpoint (StdioLayout)
open Basic.Frame (Mapped)
set_option maxRecDepth 6000

theorem FieldState.afterScore {e pages H caller keep t fp i left v m w o log x}
    (a : FieldState e pages H caller keep t fp i (filePos i) left v m)
    (layout : StdioLayout e.env e.tp caller.rsp 32712 56) (issued : ReadArgs .score v w m)
    (g : EnteredItem e pages H caller (readCtx .score v w m) keep (filePos i) left)
    (post : Fread.regularSpec.post (readCtx .score v w m) o log) (yes : word o.values 0=1)
    (test : RegistersKeptBut [19] o.values x) :
    (∃ next, FieldState e pages H caller keep t fp i (filePos i+4) next x o.store) ∧
      memLoad o.store (t.score i) 32=scoreAt i ∧ SafeLog log := by
  have progress := (File.result g.item.room g.item.ready g.item.source g.item.file g.item.cursor post).1 yes
  have dst : Fread.dst (readCtx .score v w m)=t.score i := by
    change word w 7=_; rw [issued.dst]; change memLoad m (word v 5+8) 64+word v 3=_
    rw [a.scoreField,a.regs.offset]; rfl
  exact ⟨a.afterRead (.inl rfl) layout issued g post yes test,dst ▸ progress.score a.inside issued.size,readReplies post⟩

/-- The second successful field read reaches the real piece allocator with
    its 32-bit length and the score left by the preceding read. -/
theorem FieldState.afterLength {e pages H caller keep t fp i left v m w o log x}
    (a : FieldState e pages H caller keep t fp i (filePos i+4) left v m)
    (score : memLoad m (t.score i) 32=scoreAt i) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (issued : ReadArgs .length v w m)
    (g : EnteredItem e pages H caller (readCtx .length v w m) keep (filePos i+4) left)
    (post : Fread.regularSpec.post (readCtx .length v w m) o log) (yes : word o.values 0=1)
    (test : RegistersKeptBut [19] o.values x) :
    (∃ next, PieceState e pages caller keep t fp i next H x o.store) ∧ SafeLog log := by
  let d := readCtx .length v w m
  have progress := (File.result g.item.room g.item.ready g.item.source g.item.file g.item.cursor post).1 yes
  obtain ⟨next,state⟩ := a.afterRead (.inr rfl) layout issued g post yes test
  have len := progress.length a.inside issued.size
  have where_ : Fread.dst d=word x 4+12 := issued.dst.trans (by
    change word v 4+12=word x 4+12; rw [a.regs.stack,state.regs.stack])
  have fr : KeptBytes m d.mem [(slot v,8)] := KeptBytes.store _ _ Field.length.pc
  have payload := mainAllocationsStack layout a.heap.inv a.heap.window fr a.regs.guardIn
  have inside := a.inside
  have saved : memLoad d.mem (t.score i) 32=scoreAt i :=
    (FileHeap.fieldKept (off:=4*i) (bits:=32) payload a.scores (by change 4*i+4≤128000; omega)).trans score
  have frame := (g.afterFull post yes).2.2
  have rd := (FileHeap.allocationAccess g.heap.inv a.scores).1
  have addr : (t.score i).toNat=t.scores.toNat+4*i := toNat_add_ofNat rd.1 (by omega : 4*i<128000)
  have sub : Within (t.score i,4) (t.scores,128000) := by unfold Within; dsimp only; rw [addr]; omega
  have away := g.apartAllocation a.scores sub (fun eq => (by decide : 128000≠allocationBytes) (congrArg Prod.snd eq))
    (NumDisjoint.within sub (a.lengthTarget issued g) (alloc_foreign g.heap.inv a.scores g.layout.stackForeign))
  have read : Readable d.mem (t.score i) 4 := rd.sub (by omega) (by omega)
  have kept := frame.load (n:=32) (Mapped.of_readable read) away
  exact ⟨⟨next,state.inside,state.regs,state.heap,state.file,(by unfold recordLen; rw [←where_]; exact len),state.vocabField,state.scoreField,
    state.scores,kept.trans saved,state.records⟩,readReplies post⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build

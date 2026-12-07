import ProvableZdr.Llama2c.BuildTokenizer.BuildPieceInput
import ProvableZdr.Llama2c.BuildTokenizer.BuildFieldReplies

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng Calls.Tokenizer
open Llama2c.ReadCheckpoint (StdioLayout)
open Basic.Frame (Mapped Survives)
set_option maxRecDepth 6000

structure AfterPiece (e : OpenEnv) (pages : ReadFileVector.Pages) (H : HeapState) (caller : Call)
    (keep : List Range) (t : Tables) (fp : Ptr) (i left : Nat) (v : Regs) (m : KernelData) : Prop where
  regs : RecordRegs caller i fp e.tp v
  heap : HeapHere e.env H e.tp keep m caller.rsp 32712 56
  file : RecordFile e pages H m fp (filePos (i+1)) left
  piece : PieceRead t H v m i
  scores : memLoad m (word v 5+8) 64=t.scores

/-- A full read returns at block 19 with the actual newly allocated piece,
    its frozen bytes, its score, and all earlier tokens. -/
theorem PieceReturned.afterRead {e pages caller keep t fp i left old before H v m rs w o log x}
    (h : PieceReturned e pages caller keep t fp i left old before H v m rs)
    (layout : StdioLayout e.env e.tp caller.rsp 32712 56) (cell : word v 14≠0) (nonnull : word v 0≠0)
    (issued : ReadArgs .piece v w m)
    (g : EnteredItem e pages H caller (readCtx .piece v w m) keep (filePos i+8) left)
    (post : Fread.regularSpec.post (readCtx .piece v w m) o log) (yes : word o.values 0=1)
    (test : RegistersKeptBut [19] o.values x) : (∃ next, AfterPiece e pages H caller keep t fp i next x o.store) ∧ SafeLog log := by
  let d := readCtx .piece v w m
  have a := h.input layout cell nonnull issued g
  have inside := h.state.inside
  obtain ⟨_,cap,len,_⟩ := recordBytes inside
  have own : (Fread.dst d,(piece i).length+1)∈H.allocs := a.owned
  have sub : Within (Fread.dst d,(Fread.size d).toNat) (Fread.dst d,(piece i).length+1) := by
    refine ⟨Nat.le_refl _,?_⟩; change (Fread.dst d).toNat+(Fread.size d).toNat≤(Fread.dst d).toNat+((piece i).length+1); rw [a.size,len]; omega
  have target : RecordTarget d t H i := .piece own sub (by omega) a.fresh
  have progress := (File.result g.item.room g.item.ready g.item.source g.item.file g.item.cursor post).1 yes
  obtain ⟨heap,⟨next,file⟩,frame⟩ := g.afterFull post yes
  have r := h.state.regs.afterRead (f:=.piece) (by intro eq; cases eq) issued post test
  have apart := g.prefixApart a.prior inside target
  have prior := a.prior.acrossWrites g.heap.inv frame apart
  have earlier {j} (hj : j<i) : t.ptr o.store j=t.ptr d.mem j :=
    frame.load (Mapped.of_readable (a.prior.operand g.heap.inv hj).ptr) (apart.pointer j hj)
  have separate {p n y} (base : (p,n)∈H.allocs) (within_ : Within y (p,n)) (big : 1264<n) :
      ∀ w∈Basic.Frame.freadWrites d, Apart d.mem y.1 y.2 w.1 w.2 := by
    have ne {q k} (small : k≤1264) : (p,n)≠(q,k) := fun eq => by
      have bad : n=k := congrArg Prod.snd eq; omega
    apply g.apartAllocation base within_ (ne (by decide : allocationBytes≤1264))
    exact NumDisjoint.within within_ sub (apartMembers (Calloc.allocs_disjoint g.heap.inv) base own (ne (by omega)))
  have vr := (FileHeap.allocationAccess g.heap.inv a.prior.vocab).1
  have st := (FileHeap.allocationAccess g.heap.inv a.prior.scores).1
  have cc := cellWithin g.heap.inv a.prior.vocab inside
  have sc := scoreWithin g.heap.inv a.prior.scores inside
  have cr : Readable d.mem (t.cell i) 8 := vr.sub cc.1 cc.2
  have sr : Readable d.mem (t.score i) 4 := st.sub sc.1 sc.2
  have cellEq : t.ptr o.store i=Fread.dst d :=
    (frame.load (n:=64) (Mapped.of_readable cr) (separate a.prior.vocab (cellWithin g.heap.inv a.prior.vocab inside) (by decide))).trans a.pointer
  have scoreEq := (frame.load (n:=32) (Mapped.of_readable sr) (separate a.prior.scores
    (scoreWithin g.heap.inv a.prior.scores inside) (by decide))).trans a.score
  have saved {k bits : Nat} (depth : k≤1048) (fit : bits/8≤k+56) :=
    g.stackLoad (k:=k) (bits:=bits) frame depth fit
      (NumDisjoint.within (HeapHere.within g.heap.window ⟨k,by omega,fit,rfl⟩) sub (alloc_foreign g.heap.inv own layout.stackForeign).symm)
  have fpEq : Fread.fp d=fp := issued.file.trans h.state.regs.file
  have pos : filePos i+8+(Fread.size d).toNat=filePos (i+1) := by rw [a.size,fileNext]
  refine ⟨⟨next,r,heap,fpEq ▸ pos ▸ file,?_,?_⟩,readReplies post⟩
  · refine ⟨inside,prior,r.offset,r.limit,r.lengthAddr ▸ heap.window.readAt (k:=1036) (by decide) (by decide),
      ?_,r.object ▸ heap.window.readAt (k:=600) (by decide) (by decide),?_,cellEq ▸ own,?_,scoreEq,?_⟩
    · unfold recordLen; rw [r.lengthAddr]; exact (saved (k:=1036) (bits:=32) (by decide) (by decide)).trans a.length
    · rw [r.object]; exact (saved (k:=600) (bits:=64) (by decide) (by decide)).trans a.vocab
    · intro j hj; rw [earlier hj,cellEq]; exact a.fresh j hj
    · rw [cellEq]; exact progress.pieceBytes inside a.size
  · have addr : word x 5+8=caller.rsp-592 := by rw [r.object]; bv_omega
    rw [addr]; exact (saved (k:=592) (bits:=64) (by decide) (by decide)).trans a.scores

end ProvableZdr.Llama2c.BuildTokenizer.Build

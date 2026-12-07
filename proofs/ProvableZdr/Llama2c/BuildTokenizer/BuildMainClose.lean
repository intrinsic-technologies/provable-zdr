import ProvableZdr.Llama2c.BuildTokenizer.BuildMainFileStack
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainOpenHeap
import ProvableZdr.Llama2c.BuildTokenizer.FileFields
import ProvableZdr.Llama2c.BuildTokenizer.BuildReply
import ProvableZdr.Llama2c.ReadCheckpoint.CloseSite

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout closeKeep openStaticKeep)
set_option maxRecDepth 4000

/-- At the end of record 31,999 the fd offset has reached the frozen file
    size. The FILE has no unread suffix for fclose to seek backwards over. -/
theorem consumedAtEnd {m fp id left} (h : File.Cursor m fp id Spec.Llama2c.tokBytes.toList (filePos 32000) left) :
    left=0 ∧ Fflush.consumed m fp := by
  have n := h.limit
  have len (bs : Prelude.Bytes.Chunked) : bs.toList.length=bs.size := by
    simp [Prelude.Bytes.Chunked.toList,Prelude.Bytes.Chunked.toListFrom]
  rw [fileEnd,len,show Spec.Llama2c.tokBytes.size=Spec.Llama2c.tokLen by decide +kernel] at n
  have zero : left=0 := by omega
  refine ⟨zero,BitVec.eq_of_toNat_eq ?_⟩
  simpa only [zero,Nat.add_zero] using h.range.symm

private theorem closeKeptRange {d : Call} {R : Ptr} (sp : d.rsp=R-1056) {x}
    (member : x∈closeKeep d.rsp 1112) : x∈openStaticKeep ∨ InWindow R 32712 56 (keepRange x) := by
  rcases List.mem_append.mp member with earlier | words
  · rcases List.mem_append.mp earlier with fixed | top
    · exact .inl (List.mem_append_left _ (List.mem_append_left _ fixed))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at top
    rcases top with rfl | rfl
    · exact .inl (by decide)
    · exact .inr ⟨1056,by decide,by change 1112≤1056+56; decide,sp⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp words
  have bound := List.mem_range.mp hi
  right; refine ⟨1056+8*i,by omega,by dsimp only; omega,?_⟩
  rw [sp,BitVec.ofNat_add]; bv_omega

def mainCloseEnv (e : OpenEnv) (caller : Call) : CloseEnv :=
  ⟨e.streams,e.env,e.heap,e.tp,closeKeep (caller.rsp-1056) 1112,e.phase,2208,1112⟩

/-- The physical final iteration at block 20, before its hardware CALL. -/
structure MainClose (e : OpenEnv) (caller : Call) (v : Regs) (m : KernelData) (keep : List Range) : Prop where
  layout : StdioLayout e.env e.tp caller.rsp 32712 56
  heap : HeapHere e.env e.heap e.tp keep m caller.rsp 32712 56
  static : ∀ x∈openStaticKeep, x∈keep
  files : StdioInv e.streams (FileHeap.owns e.heap) [⟨word v 12,.tokenizer⟩] e.phase m
  cursor : ∃ left, File.Cursor m (word v 12) e.streams.tok Spec.Llama2c.tokBytes.toList (filePos 32000) left
  stack : word v 4=caller.rsp-1048
  align : caller.rsp.toNat%16=8
  fs : word v 53=e.tp
  df : v[22].get 1=0
  timer : NoArmedTimer m

theorem MainClose.layoutRoom {e caller v m keep w} (h : MainClose e caller v m keep) (args : CloseArgs v w) :
    StdioLayout e.env e.tp (closeCtx v w m).rsp 2208 1112 ∧ CloseRoom (mainCloseEnv e caller) (closeCtx v w m) := by
  let d := closeCtx v w m
  have guard : slot v=caller.rsp-1056 := by unfold slot; rw [h.stack]; bv_omega
  have sp : d.rsp=caller.rsp-1056 := args.stack.trans guard
  have frame := KeptBytes.store m (slot v) (0x4044db#64)
  have within_ (x : Range) (mem : x∈[(slot v,8)]) : InWindow caller.rsp 32712 56 x := by
    obtain rfl := List.mem_singleton.mp mem; exact ⟨1056,by decide,by change 8≤1056+56; decide,guard⟩
  have original := h.heap.window
  have next := h.heap.kept frame within_
  have away := mainStreamsStack h.layout h.heap.inv original h.files within_
  have streams : StdioInv e.streams (FileHeap.owns e.heap) [⟨Fclose.fp d,.tokenizer⟩] e.phase d.mem := by
    change StdioInv _ _ [⟨word w 7,.tokenizer⟩] _ _
    rw [args.file]; exact h.files.afterStack frame away
  have own := (h.files.heapFiles ⟨word v 12,.tokenizer⟩ List.mem_cons_self).2.1
  obtain ⟨layout,here⟩ := mainNestedHeap (d:=d) sp h.layout next (by decide : 1056+2208≤32712)
    (fun x hx => (closeKeptRange sp (x:=x) hx).imp (h.static x) id) own
  have wr : Writable Img.code m (slot v) 8 := guard ▸ original.writeAt (k:=1056) (by decide) (by decide)
  have ret : d.Returnable := by
    have ret : d.ret=0x4044db := by
      change memLoad (memStore m (slot v) (0x4044db#64)) (word w 4) 64=_; rw [args.stack]
      exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ wr
    exact ⟨sp ▸ (frame.readable (original.readAt (k:=1056) (by decide) (by decide))),ret ▸ (by decide)⟩
  obtain ⟨_,cursor⟩ := h.cursor
  have fileApart := away.streams (word v 12) (.inr (.inr (.inr ⟨_,List.mem_cons_self,rfl⟩))) (slot v,8) List.mem_cons_self
  have orig : FileRep m (word v 12) .tokenizer := (h.files.heapFiles ⟨word v 12,.tokenizer⟩ List.mem_cons_self).2.2.1
  have read : Fflush.consumed d.mem (Fclose.fp d) := by
    change field d.mem (word w 7) 8 64=field d.mem (word w 7) 16 64
    rw [args.file]
    have stable (off : Nat) (fit : off+8≤Musl.Stdio.fileBytes) : field d.mem (word v 12) off 64=field m (word v 12) off 64 := by
      have a := fileAccessOf orig original.injective
      apply frame.load (a.readAt off 8 fit (by decide)).1
      intro x hx; obtain rfl := List.mem_singleton.mp hx
      have offNat : (word v 12+BitVec.ofNat 64 off).toNat=(word v 12).toNat+off := toNat_add_ofNat orig.readable.1 (show off<Musl.Stdio.fileBytes by omega)
      exact (fileApart.symm.sub orig.readable.1 (by rw [offNat]; omega) (by rw [offNat]; omega)).symm
    rw [stable 8 (by decide),stable 16 (by decide)]; exact (consumedAtEnd cursor).2
  have a : d.rsp.toNat%16=8 := by
    rw [sp,show (caller.rsp-1056).toNat=caller.rsp.toNat-1056 from original.at_ (k:=1056) (by decide)]; have := h.align; have := original.low; omega
  obtain ⟨_,saved⟩ := frame.eq
  have nt : NoArmedTimer d.mem := by change NoArmedTimer (memStore m (slot v) (0x4044db#64)); rw [saved]; exact h.timer
  have result := Llama2c.ReadCheckpoint.regularCloseCaller (kind:=.tokenizer) (.inr rfl) rfl layout here streams
    (by decide) ret read a ((congrArg (Value.get 64) (args.kept.get 53 (by decide) (by decide))).trans h.fs)
    ((congrArg (Value.get 1) (args.kept.get 22 (by decide) (by decide))).trans h.df) nt
  refine ⟨layout,?_,streams⟩
  change FcloseCaller ⟨d,.tokenizer,e.streams.tok,e.env,e.heap,e.tp,closeKeep (caller.rsp-1056) 1112,0,0,Fclose.fp d⟩ 2208 1112
  rw [←sp]; exact result

theorem MainClose.room {e caller v m keep w} (h : MainClose e caller v m keep) (args : CloseArgs v w) :
    CloseRoom (mainCloseEnv e caller) (closeCtx v w m) := (h.layoutRoom args).2

end ProvableZdr.Llama2c.BuildTokenizer.Build

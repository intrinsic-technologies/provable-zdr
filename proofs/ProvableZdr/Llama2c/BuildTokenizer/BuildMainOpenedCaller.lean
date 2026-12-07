import ProvableZdr.Llama2c.BuildTokenizer.BuildMainFirstRead
import ProvableZdr.Llama2c.ReadCheckpoint.OpenCallerFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng BytePieces
open Llama2c.ReadCheckpoint (StdioLayout openKeep openStaticKeep)
set_option maxRecDepth 6000

def recordKeep (caller : Call) : List Range := (caller.rsp-1056,1112)::openStaticKeep

theorem recordKeepStatic {caller x} (hx : x∈openStaticKeep) : x∈recordKeep caller := List.mem_cons_of_mem _ hx

/-- Reconstruct the complete allocator input for record reads and piece
    allocations at the actual fopen return. The kept ranges include the
    outer stack from its guard through the launch boundary. -/
theorem BeforeMainOpen.openedCaller {e pages caller c keep v m w o rs x prior}
    (h : BeforeMainOpen e caller c keep v m) (facts : MainFiles e pages e.heap (word v 3) m)
    (history : SafeLog prior) (arg : OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (nz : word o.values 0≠0)
    (test : RegistersKeptBut [19] o.values x) :
    ∃ H, RecordFile e pages H o.store (word x 0) 0 0 ∧
      HeapHere e.env H e.tp (recordKeep caller) o.store caller.rsp 32712 56 ∧
      H.allocs=(word x 0,allocationBytes)::e.heap.allocs ∧
      Llama2c.ReadCheckpoint.OpenAllocation e.env o.store (word x 0) ∧
      ((∃ r, Budget.CallCharge (some allocationBytes) r e.heap H) ∧ H.dataBase=e.heap.dataBase) := by
  let d := openCtx v w m
  have site := h.layoutAt arg
  have sp : d.rsp=caller.rsp-1056 := by change word w 4=_; rw [arg.stack]; unfold slot; rw [h.regs.stack]; bv_omega
  have same : word x 0=word o.values 0 := congrArg (Value.get 64) (test.get 0 (by decide) (by decide))
  obtain ⟨H,observed,file,alloc,errno,inv,allocs,charge⟩ := h.openedObserved facts arg reply nz
  have win := (h.opened history arg reply nz test).window
  have tp : FileHeap.Foreign e.env e.tp 8 := by rw [h.layout.tpEq]; exact ⟨_,h.layout.dataSeg,by decide,by decide⟩
  have err : FileHeap.Foreign e.env (errnoAddr e.tp) 4 := by rw [h.layout.tpEq]; exact ⟨_,h.layout.dataSeg,by decide,by decide⟩
  have member (z : Range) (hz : z∈recordKeep caller) : z∈openKeep d e.above := by
    apply List.mem_append_left
    apply List.mem_append_left
    rcases List.mem_cons.mp hz with rfl|st
    · apply List.mem_append_right
      rw [sp,h.above]; exact List.mem_cons_self
    · exact List.mem_append_left _ st
  have oldOff (z : Range) (hz : z∈recordKeep caller) :
      NumDisjoint z (ctxAddr,ctxSize) ∧ NumDisjoint z (errnoAddr e.tp,4) := by
    rcases List.mem_cons.mp hz with rfl|st
    · have loc : InWindow caller.rsp 32712 56 (caller.rsp-1056,1112) := ⟨1056,by decide,by change 1112≤1056+56; decide,rfl⟩
      have off := HeapHere.offWindow h.heap.stackOff h.heap.window loc
      refine ⟨off.ctx.symm,?_⟩
      have lo := h.heap.window.low
      have l := h.heap.window.at_ (k:=1056) (by decide)
      have base := h.layout.stackBase
      rw [h.layout.tpEq]; right; change 0x4180ac+4≤(caller.rsp-BitVec.ofNat 64 1056).toNat; omega
    · exact (h.heap.keepOff _ (h.static z st)).2
  have own := (file.streams.heapFiles ⟨word o.values 0,.tokenizer⟩ List.mem_cons_self).2.1
  refine ⟨H,same ▸ file,⟨win,inv,alloc.sys,errno,h.heap.tpOut,Llama2c.ReadCheckpoint.foreignOff h.heap.stackOff inv h.layout.stackForeign,
    Llama2c.ReadCheckpoint.foreignOff h.heap.tpOff inv tp,Llama2c.ReadCheckpoint.foreignOff h.heap.errnoOff inv err,
    fun z => (initOfAlloc inv own z).elim,?_,?_⟩,same ▸ allocs,same ▸ alloc,charge⟩
  · intro z hz
    exact ⟨(Llama2c.ReadCheckpoint.fopenKeepAfterAtLeastOne observed nz (member z hz)).1,oldOff z hz⟩
  · intro z hz; exact (Llama2c.ReadCheckpoint.fopenKeepAfterAtLeastOne observed nz (member z hz)).2

/-- All tracked caller offsets above the open guard survive the complete
    positive fopen, including its intermediate open and malloc replies. -/
theorem BeforeMainOpen.fopenLoad {e caller c keep v m w o rs off bits}
    (h : BeforeMainOpen e caller c keep v m) (arg : OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (nz : word o.values 0≠0)
    (above : 8≤off) (pos : 0<bits/8) (fits : off+bits/8≤1112) :
    let ptr := (caller.rsp-1056)+BitVec.ofNat 64 off
    memLoad o.store ptr bits=memLoad (openedMem v m) ptr bits := by
  let d := openCtx v w m
  have site := h.layoutAt arg
  have sp : d.rsp=caller.rsp-1056 := by change word w 4=_; rw [arg.stack]; unfold slot; rw [h.regs.stack]; bv_omega
  obtain ⟨H,observed,_⟩ := reply.2
  have endWin : Window o.store d.rsp 1120 e.above := by
    exact Llama2c.ReadCheckpoint.openedWindow observed nz site.heap (Nat.le_refl _) site.top
      h.layout.codeEq h.layout.instructions site.heap.window site.geometry.stackForeign
  have keepWord : (d.rsp,e.above)∈openKeep d e.above := List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ List.mem_cons_self))
  have eq := Llama2c.ReadCheckpoint.fopenCallerLoad (bits:=bits) (off:=off) observed nz rfl site.geometry site.heap.window endWin keepWord above pos (h.above ▸ fits)
  change memLoad o.store ((caller.rsp-1056)+BitVec.ofNat 64 off) bits=memLoad d.mem ((caller.rsp-1056)+BitVec.ofNat 64 off) bits
  change memLoad o.store (d.rsp+BitVec.ofNat 64 off) bits=memLoad d.mem (d.rsp+BitVec.ofNat 64 off) bits at eq
  rwa [sp] at eq

end ProvableZdr.Llama2c.BuildTokenizer.Build

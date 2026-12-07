import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFcloseEntry

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Mallocng

abbrev closeContextAt {l} (p : FileMalloc l) (c : Call) :=
  checkpointFileContext c l.ports.model p.a.E p.J p.a.tp 488

/-- The upper stack survives the close syscall, the wrapper's two spills
    and timers delivered before and after its reply. -/
private theorem callbackMemory {l p c} (entry : CloseEntry (l:=l) p c)
    {f cb : Call} (flush : Fclose.Child c f (Fclose.pushed c) Fclose.flushPC)
    (close : Fclose.Child c cb (Fflush.emptyStore f) Fclose.closePC)
    {mid rs} (post : Close.timerSpec.post ((closeContextAt p c).cb cb) mid rs) :
    Memory.space mid.store = Memory.space cb.mem ∧ mid.store.fileSystem = cb.mem.fileSystem ∧
      ∀ (addr : Ptr) bits, addr.toNat+bits/8 ≤ Memory.userLimit → Apart cb.mem addr (bits/8) (cb.rsp-16) 8 →
        memLoad mid.store addr bits = memLoad cb.mem addr bits := by
  let front := Fclose.flushFrame flush close
  let first := Close.spillFrame cb
  have r := (entry.heap.sys.of_kept (front.trans first)).ready
  obtain ⟨m,same,_,_,store⟩ := TimerReader.closeSame post r
  have last : KeptBytes m mid.store [(cb.rsp-16,8)] := store ▸ KeptBytes.store m _ _
  have view := same.mspace.trans first.space
  have files {k k' : KernelData} {xs} (f : KeptBytes k k' xs) : k'.fileSystem = k.fileSystem := by
    obtain ⟨_,eq⟩ := f.eq; rw [eq]
  refine ⟨last.space.trans view,(files last).trans (same.files.trans (files first)),?_⟩
  intro addr bits low apart
  exact (last.load low (fun x hx => List.mem_singleton.mp hx ▸ Apart.of_space' view apart)).trans
    ((same.load _ _).trans (first.load low (fun x hx => List.mem_singleton.mp hx ▸ apart)))

structure ReleaseAt {l} (p : FileMalloc l) (c : Call) (inner : Call) (result : Fdopen.Out) (H : HeapState)
    (out : Fdopen.Out) : Prop where
  free : HeapPost ((closeContextAt p c).heap inner) result H freeScratch none
  time : TimersExpired result.store out.store
  view : Memory.space inner.mem = Memory.space c.mem
  files : inner.mem.fileSystem = c.mem.fileSystem
  fields : ∀ ptr len off bits, (ptr,len) ∈ (closeContextAt p c).keep → off+bits/8 ≤ len →
    (ptr+BitVec.ofNat 64 off).toNat+bits/8 ≤ Memory.userLimit →
    Fclose.Retained (closeContextAt p c) (ptr+BitVec.ofNat 64 off) (bits/8) →
    field out.store ptr off bits = field c.mem ptr off bits

set_option maxRecDepth 16000 in
theorem CloseEntry.released {l p c} (entry : CloseEntry (l:=l) p c) {out rs}
    (returned : (Fclose.Timer.spec l.tid).post (closeContextAt p c) out rs) :
    ∃ inner result H, ReleaseAt p c inner result H out := by
  obtain ⟨_,_,_,mid,records,_,w,inner,result,H,_,closed,hook,heap,time,_,_,_,_⟩ := returned
  obtain ⟨f,cb,flush,close,_,post⟩ := closed.calls
  let front := Fclose.flushFrame flush close
  let release_ := Fclose.releaseRangesFrame hook
  obtain ⟨view,files,load⟩ := callbackMemory entry flush close post
  have fileEq {a b : KernelData} {ws} (frame : KeptBytes a b ws) : b.fileSystem = a.fileSystem := by
    obtain ⟨_,eq⟩ := frame.eq; rw [eq]
  refine ⟨inner,result,H,heap,time,release_.space.trans (view.trans front.space),
    (fileEq release_).trans (files.trans (fileEq front)),?_⟩
  intro ptr len off bits kept fits low safe
  have late := Musl.memLoad_of_memory time.memory.1 time.memory.2.1 (ptr+BitVec.ofNat 64 off) bits
  apply late.trans ((FileHeap.fieldKept heap.keep kept fits).trans ?_)
  apply (release_.load low (fun r hr => Apart.of_space' (view.trans front.space) (safe.release r hr))).trans
  apply (load _ _ low (Apart.of_space' front.space (safe.close f cb flush close))).trans
  exact front.load low (safe.flush f flush)

private theorem CloseEntry.outerRetained {l p c} (e : CloseEntry (l:=l) p c) {off bits}
    (lo : 8 ≤ off) (pos : off < 488) (hi : off+bits/8 ≤ 488) :
    Fclose.Retained (closeContextAt p c) (c.rsp+BitVec.ofNat 64 off) (bits/8) := by
  have win := e.heap.window
  have narrow := win.shrink (by decide : 2208 ≤ 2208) (by decide : 8 ≤ 488)
  have limits : ∀ x ∈ listGlobals, dataBase ≤ x.1.toNat ∧ x.1.toNat+x.2 ≤ dataBase+dataLen := by decide +kernel
  have outside {a n} (h : Outside c.rsp 2208 488 a n) : Outside c.rsp 2208 8 a n :=
    ⟨h.1,h.2.imp_right (by change _ → _; omega)⟩
  have f : FcloseFrame c .checkpoint 2208 8 := ⟨narrow,by decide,by decide,e.file,
    outside (e.layout.fileOut e.heap.inv e.owned e.file win),e.ret,e.consumed,.inl rfl⟩
  obtain ⟨words,hd,prev,next⟩ := e.list
  have list : FcloseList c 2208 8 := ⟨prev,next,words.head.1,words.head.2,hd,words.need.1,words.need.2,
    words.lock.1,words.lock.2,fun x hx => outside (e.layout.dataOut (limits x hx).2),
    fun x hx => StdioLayout.fileApart e.heap.inv e.owned (dataForeign e.layout.data (limits x hx).1 (limits x hx).2)⟩
  have addr := toNat_add_ofNat win.high (i:=off) pos
  have low := win.low
  have high := win.high
  have sub : Within (c.rsp+BitVec.ofNat 64 off,bits/8) (windowRange c.rsp 2208 488) := by
    unfold Within; dsimp only; rw [addr,win.base]; omega
  apply retainedOf f list rfl rfl rfl
  · exact ⟨by rw [addr]; omega,.inr (by change c.rsp.toNat+8 ≤ _; rw [addr]; omega)⟩
  · exact NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ (StdioLayout.fileApart e.heap.inv e.owned e.layout.stackForeign)
  · right; change ListAdd.head.toNat+8 ≤ _; rw [addr]
    exact Nat.le_trans (by decide : ListAdd.head.toNat+8 ≤ 0x419000) (Nat.le_trans e.layout.stackBase (by omega))

/-- In particular, offset 480 retains the model length and offset 136 retains
    the saved tokenizer pointer after the native free returns. -/
theorem CloseEntry.outerField {l p c} (e : CloseEntry (l:=l) p c) {out rs}
    (post : (Fclose.Timer.spec l.tid).post (closeContextAt p c) out rs) {off bits}
    (lo : 8 ≤ off) (pos : off < 488) (hi : off+bits/8 ≤ 488) :
    field out.store c.rsp off bits = field c.mem c.rsp off bits := by
  obtain ⟨_,_,_,run⟩ := e.released post
  have addr := toNat_add_ofNat e.heap.window.high pos
  exact run.fields _ 488 _ _ (by unfold closeContextAt checkpointFileContext closeKeep; simp) hi
    (by rw [addr]; have := e.heap.window.high; omega) (e.outerRetained lo pos hi)

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader

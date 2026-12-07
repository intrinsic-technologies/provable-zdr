import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Fread
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointItem
import ProvableZdr.Llama2c.Calls.FcloseHeap

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- Kernel file-offset changes and stores to the read destination preserve
the initialized allocator when every heap field and the TP word are framed. -/
theorem heapSurvives {E H tp keep m m' rsp below above writes}
    (h : HeapHere E H tp keep m rsp below above) (init : H.ctx.initDone≠0)
    (fr : Basic.Frame.Survives m m' writes) (safe : ∀ r∈writes, HeapSafe H tp r)
    (view : Memory.space m'=Memory.space m) (files : m'.fileSystem=m.fileSystem) (sys : HeapSys m') :
    HeapHere E H tp keep m' rsp below above := by
  have rd {p n} (r : Readable m p n) : Readable m' p n := Musl.Stdio.Exit.readableOfSpace view r
  have wr {p n} (r : Writable E.code m p n) : Writable E.code m' p n :=
    ⟨r.1,Accessible.of_space' view r.2.1,fun a ha => Apart.of_space' view (r.2.2 a ha)⟩
  have load {p n} (r : Readable m p (n/8)) (apart : ∀ x∈writes, NumDisjoint (p,n/8) x) :
      memLoad m' p n=memLoad m p n :=
    fr.load (Basic.Frame.Mapped.of_readable r) (fun x hx => h.window.injective.apart r.1 (safe x hx).1 (apart x hx))
  have data := h.inv.2.2
  have same : m'.currentSpace?=m.currentSpace? := by
    obtain ⟨sp,e,_⟩ := h.sys.space
    obtain ⟨sp',e',_⟩ := sys.space
    unfold Memory.space at view; rw [e,e'] at view
    rw [e,e']; exact congrArg some view
  have kept : HeapData E m' H := by
    refine ⟨view ▸ data.budget,?_,?_,?_,?_⟩
    · intro r hr x left right p off found; rw [view] at found; rw [files]; exact data.noFile r hr x left right p off found
    · intro r hr x left right; rw [view]; exact data.regionsAnon r hr x left right
    · intro x hx; exact ⟨(data.foreignMapped x hx).1,fun i hi => view ▸ (data.foreignMapped x hx).2 i hi⟩
    · intro sp selected; rw [same] at selected; exact data.brk sp selected
  have mem := h.inv.2.1
  refine ⟨h.window.of_space view,⟨h.inv.1,⟨?_,fun r hr rw_ => ⟨rd (mem.rw r hr rw_).1,wr (mem.rw r hr rw_).2⟩,
    ⟨rd mem.ctxRW.1,wr mem.ctxRW.2⟩⟩,kept⟩,sys,⟨rd h.errno.1,(load h.errno.1 (fun x hx => (safe x hx).2.2)).trans h.errno.2.1,
    rd h.errno.2.2.1,wr h.errno.2.2.2⟩,h.tpOut,h.stackOff,h.tpOff,h.errnoOff,fun eq => (init eq).elim,h.keepOff,
    fun p hp => rd (h.keepMapped p hp)⟩
  intro f hf
  have old := mem.fields f hf
  have width : 8*f.width/8=f.width := by omega
  refine ⟨rd old.1,(load (n:=8*f.width) (by rw [width]; exact old.1) ?_).trans old.2⟩
  rw [width]; exact fun x hx => (safe x hx).2.1 f hf

private theorem safePart {H tp x y} (ok : HeapSafe H tp y) (sub : Within x y) : HeapSafe H tp x :=
  ⟨Nat.le_trans sub.2 ok.1,fun f hf => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (ok.2.1 f hf),
    NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub ok.2.2⟩

/-- Every regular fread write to the stack, FILE, item or errno leaves
the allocator fields and the thread self-pointer intact. -/
theorem freadWritesSafe {c above initial id pages body expiry E H tp keep}
    (room : HeaderRoom c above) (state : RefillState c above initial id pages body c.mem expiry)
    (h : HeapHere E H tp keep c.mem c.rsp 2208 above)
    (fs : word c.args 53=tp) (own : (Fread.fp c,allocationBytes)∈H.allocs) :
    ∀ x∈Basic.Frame.freadWrites c, HeapSafe H tp x := by
  have self (x : Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have whole := h.windowSafe (show InWindow c.rsp 2208 above (windowRange c.rsp 2208 above) from
    ⟨2208,Nat.le_refl _,Nat.le_refl _,rfl⟩)
  have err : Musl.errnoSlotOf c.args c.mem=errnoAddr tp := by
    change memLoad c.mem (word c.args 53) 64+0x34=tp+0x34; rw [fs,h.errno.2.1]
  intro x hx
  simp only [Basic.Frame.freadWrites,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.windowSafe ⟨256,by decide,by dsimp; omega,rfl⟩
  · exact allocSafe h.inv own (self _) (fs ▸ state.tpFile) room.allocated.1
  · apply safePart whole
    unfold Within; dsimp only; rw [h.window.base]
    have := room.destLow; have := room.destHigh; have := h.window.low; omega
  · rw [err]
    exact ⟨h.errnoOff.low,fun f hf => fieldApart h.inv.1.layout h.errnoOff hf,by
      have t := state.tpErrno
      change NumDisjoint (word c.args 53,8) (Musl.errnoSlotOf c.args c.mem,4) at t
      rwa [err,fs] at t⟩

/-- The bytes outside fread's stack, FILE, destination and errno survive every return. -/
theorem CheckpointItem.frameAtReturn {c above initial id pages body pos E H tp keep o rs}
    (it : CheckpointItem c above initial id pages body pos)
    (h : HeapHere E H tp keep c.mem c.rsp 2208 above)
    (fs : word c.args 53=tp) (own : (Fread.fp c,allocationBytes)∈H.allocs)
    (post : Fread.regularSpec.post c o rs) :
    Basic.Frame.Survives c.mem o.store (Basic.Frame.freadWrites c) := by
  have safe := freadWritesSafe it.room it.state h fs own
  exact Basic.Frame.fread_survives it.ready post (Nat.le_trans (by decide : 256≤2208) h.window.low)
    it.room.allocated.1 it.room.destWrite.1 (fun x hx => fs ▸ h.window.injective.apart h.errno.1.1 (safe x hx).1 (safe x hx).2.2)

theorem CheckpointItem.heapAtReturn {c above initial id pages body pos E H tp keep o rs}
    (it : CheckpointItem c above initial id pages body pos)
    (h : HeapHere E H tp keep c.mem c.rsp 2208 above)
    (fs : word c.args 53=tp) (own : (Fread.fp c,allocationBytes)∈H.allocs)
    (post : Fread.regularSpec.post c o rs) :
    HeapHere E H tp keep o.store c.rsp 2208 above := by
  have live := it.returnedState post
  have safe := freadWritesSafe it.room it.state h fs own
  exact heapSurvives h (initOfAlloc h.inv own) (it.frameAtReturn h fs own post) safe live.view (live.tree.trans it.state.tree.symm) live.sys

theorem CheckpointItem.heapAfter {c above initial id pages body pos E H tp keep o rs}
    (it : CheckpointItem c above initial id pages body pos)
    (h : HeapHere E H tp keep c.mem c.rsp 2208 above)
    (fs : word c.args 53=tp) (own : (Fread.fp c,allocationBytes)∈H.allocs)
    (post : Fread.regularSpec.post c o rs) (_ok : word o.values 0=1) :
    HeapHere E H tp keep o.store c.rsp 2208 above := it.heapAtReturn h fs own post

end ProvableZdr.Llama2c.ReadCheckpoint

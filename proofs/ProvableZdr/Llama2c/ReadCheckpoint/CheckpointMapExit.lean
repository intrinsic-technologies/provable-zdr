import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointMapReady
import ProvableZdr.Llama2c.ReadCheckpoint.MappedResult

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Mallocng Musl.Mman

/-- What the mapper's b20/b21 instructions read and write on mmap return.
    The saved argv pointer at mainBase+16 survives both reader stores. -/
structure MapperReturn (caller : Call) (o : Fdopen.Out) : Prop where
  sp : slot o.values = caller.rsp
  save : Writable code o.store (word o.values 14) 8
  classifier : Readable o.store (word o.values 4+19) 1
  weights : Readable o.store (word o.values 4+8) 8
  push : Writable code o.store (slot o.values) 8
  path : memLoad (memStore (memStore o.store (word o.values 14) (word o.values 0))
    (slot o.values) (0x4020d8 : Ptr)) (slot o.values+136) 64 = memLoad caller.mem (caller.rsp+136) 64

private theorem storedWordAfterTimers {k m : KernelData} (hist : TimersExpired k m) (dst value sp : Ptr) :
    memLoad (memStore (memStore m dst value) sp (0x4020d8 : Ptr)) (sp+136) 64 =
      memLoad (memStore (memStore k dst value) sp (0x4020d8 : Ptr)) (sp+136) 64 := by
  induction hist with
  | refl => rfl
  | expire tm hf ht hs rest ih => rw [ih,memStore_expiredKernel,memStore_expiredKernel,memLoad_expiredKernel]

theorem MapperReturn.timers {c o k} (ret : MapperReturn c o) (hist : TimersExpired o.store k) :
    MapperReturn c {o with store := k} := by
  have view := congrArg (·.getD {}) hist.memory.1
  exact ⟨ret.sp,Musl.Stdio.Exit.writableOfSpace view ret.save,Musl.Stdio.Exit.readableOfSpace view ret.classifier,
    Musl.Stdio.Exit.readableOfSpace view ret.weights,Musl.Stdio.Exit.writableOfSpace view ret.push,
    (storedWordAfterTimers hist _ _ _).trans ret.path⟩

set_option maxRecDepth 8192 in
theorem MapEntry.returned {l c a o rs} (h : MapEntry l c a)
    (post : Mmap.MmapFile.timerFileSpec.post a o rs) : MapperReturn c o := by
  have maps := (mmapResultWith h.ready post).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,abi,_,_,_,physical⟩ := post
  let sp := a.caller.rsp
  have rsp : word o.values 4 = sp+8 := abi.2.1
  have slotEq : slot o.values = sp := by unfold slot; rw [rsp]; bv_omega
  have data : word o.values 14 = sp+472 := abi.2.2.2.2.2.2.1.trans h.data
  let w := h.frame
  have cover (x) (hx : x ∈ code) : x.1.toNat+1 ≤ Memory.userLimit ∧
      Covers (fun n => (Memory.space a.caller.mem).mappingAt? n ≠ none) x.1 1 := by
    refine ⟨h.ready.entry.codeLow x hx,?_⟩
    intro i hi; obtain rfl : i=0 := by omega
    exact h.codeMapped x hx
  have wr (i n : Nat) (start : i < 488) (fits : i+n ≤ 488) :
      Writable code o.store (sp+BitVec.ofNat 64 i) n :=
    maps.writable cover (Basic.Frame.Mapped.of_writable (w.write start fits)).2 (w.write start fits)
  have rd (i n : Nat) (start : i < 488) (fits : i+n ≤ 488) :
      Readable o.store (sp+BitVec.ofNat 64 i) n :=
    maps.readable (Basic.Frame.Mapped.of_readable (w.read start fits)).2 (w.read start fits)
  have kept : memLoad o.store (sp+136) 64 = memLoad a.caller.mem (sp+136) 64 := by
    have p := w.read (i:=136) (n:=8) (by decide) (by decide)
    apply physical.toSurvives.load (Basic.Frame.Mapped.of_readable p)
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · apply w.window.injective.apart p.1 (w.window.readAt (k:=64) (n:=64) (by decide) (by decide)).1
      right; change (sp-64).toNat+64 ≤ (sp+136).toNat
      have low : (sp-64).toNat = sp.toNat-64 := w.window.at_ (k:=64) (by decide)
      have addr : (sp+136).toNat = sp.toNat+136 := w.addr (i:=136) (by decide)
      rw [low,addr]; have := w.window.low; omega
    · obtain rfl := List.mem_singleton.mp hr
      change Apart a.caller.mem _ 8 (Musl.errnoSlot a.caller.mem (word a.caller.args 53)) 4
      rw [h.fs]; exact (w.outside w.tls.errnoOut (i:=136) (n:=4) (m:=8) (by decide) (by decide)).symm
  refine ⟨slotEq.trans h.sp,data ▸ wr 472 8 (by decide) (by decide),?_,?_,?_,?_⟩
  · rw [rsp,BitVec.add_assoc]; exact rd 27 1 (by decide) (by decide)
  · rw [rsp,BitVec.add_assoc]; exact rd 16 8 (by decide) (by decide)
  · rw [slotEq]; simpa using wr 0 8 (by decide) (by decide)
  · rw [slotEq,data]
    have stash := (KeptBytes.store o.store (sp+472) (word o.values 0)).trans
      (KeptBytes.store _ sp (0x4020d8 : Ptr))
    apply Eq.trans (stash.load (rd 136 8 (by decide) (by decide)).1 ?_) (kept.trans h.path)
    intro r hr
    have off (j : Nat) (start : j < 488) (fit : j+8 ≤ 488) (sep : 136+8 ≤ j ∨ j+8 ≤ 136) :
        Apart o.store (sp+136) 8 (sp+BitVec.ofNat 64 j) 8 := by
      have rp := w.read (i:=136) (n:=8) (by decide) (by decide)
      have rq := w.read start fit
      exact maps.apart rp.1 rq.1 (Basic.Frame.Mapped.of_readable rp).2 (Basic.Frame.Mapped.of_readable rq).2
        (w.apart (i:=136) (j:=j) (by decide) start (by decide) fit sep)
    rcases List.mem_cons.mp hr with rfl|hr
    · exact off 472 (by decide) (by decide) (by decide)
    · obtain rfl := List.mem_singleton.mp hr; simpa using off 0 (by decide) (by decide) (by decide)

end ProvableZdr.Llama2c.ReadCheckpoint

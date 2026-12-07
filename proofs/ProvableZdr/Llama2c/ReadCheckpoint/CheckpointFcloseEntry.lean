import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointToldFile
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointToldList
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointToldStores
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCloseGeometry
import ProvableZdr.Llama2c.ReadCheckpoint.CloseAtBlock

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Mallocng

theorem FileOrigin.aligned {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages) :
    p.a.caller.rsp.toNat % 16 = 8 := by
  have align := (p.ready.heap p.args p.live p.df).rspAlign
  change (word p.args 4).toNat % 16 = 8 at align
  have num : word p.args 4 = p.a.caller.rsp - BitVec.ofNat 64 96 := by
    rw [p.live.stack,Window.slot_eq p.inner p.child.sp]
    change p.a.caller.rsp-48-48=p.a.caller.rsp-96; bv_omega
  rw [num,origin.window.window.at_ (by decide : 96 ≤ 2208)] at align
  have := origin.window.window.low; omega

structure CloseEntry {l} (p : FileMalloc l) (c : Call) : Prop where
  layout : StdioLayout p.a.E p.a.tp c.rsp 2208 488
  heap : HeapHere p.a.E p.J p.a.tp (closeKeep c.rsp 488) c.mem c.rsp 2208 488
  owned : (Fclose.fp c,allocationBytes) ∈ p.J.allocs
  file : FileRep c.mem (Fclose.fp c) .checkpoint
  descriptor : DescriptorIs c.mem 3 (.file l.ports.model)
  list : SingleFileList c.mem (Fclose.fp c)
  ret : c.Returnable
  consumed : Fflush.consumed c.mem (Fclose.fp c)
  aligned : c.rsp.toNat % 16 = 8
  fs : word c.args 53 = p.a.tp
  df : c.args[22].get 1 = 0

theorem CloseEntry.ready {l p c} (e : CloseEntry (l:=l) p c) :
    Fclose.Timer.Ready (checkpointFileContext c l.ports.model p.a.E p.J p.a.tp 488) :=
  TimerReader.closeGeometry e.layout e.heap e.owned e.file e.descriptor e.list.2 e.list.1.head
    e.list.1.need e.list.1.lock e.ret e.consumed e.aligned e.fs e.df

set_option maxRecDepth 20000 in
/-- Admit fclose at the reader's b16 CALL using the memory written by both
    instructions and the heap, size register, fd and FILE from the actual ftell. -/
theorem FileOrigin.atFclose {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    (start : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (keep : p.a.keep = openKeep p.a.caller 488) (dest : Destinations p.a.caller.args p.a.caller.rsp)
    {α : Type} {obs : KernelState → Decision → List α} {base log out}
    (seen : ToldAt p pages 488 obs base log out) {w} (args : FileArgs out.values w) :
    CloseEntry p (closeCall out w) := by
  let c := closeCall out w
  have heap := origin.toldHeap start keep seen
  obtain ⟨list,room⟩ := origin.toldList start keep seen
  obtain ⟨file,read,fd⟩ := seen.stream
  obtain ⟨placed,wr,top,upper⟩ := origin.toldStores dest seen
  have sp : c.rsp = slot out.values := args.2.1
  have fp : Fclose.fp c = word out.values 3 := args.1
  let win := room.window
  let frame := closeFrame out.values out.store
  have within_ (x : Range) (hx : x ∈ closeWrites out.values) : Within x (windowRange (slot out.values) 2208 488) := by
    rcases List.mem_cons.mp hx with rfl|hx
    · have eq : ((slot out.values)+480).toNat = (slot out.values).toNat+480 := toNat_add_ofNat upper.1 (i:=480) (by decide)
      unfold Within; dsimp only; rw [placed.size,win.base,eq]; have := win.low; omega
    · obtain rfl := List.mem_singleton.mp hx
      exact HeapHere.within win ⟨0,by decide,(by decide : 8 ≤ 0+488),by simp⟩
  have apart (x : Range) (hx : x ∈ closeWrites out.values) : Apart out.store x.1 x.2 (word out.values 3) Musl.Stdio.fileBytes := by
    have sub := within_ x hx
    apply win.injective.apart (Nat.le_trans sub.2 heap.here.stackOff.low) file.readable.1
    exact NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ room.stack.symm
  have fields (off bits : Nat) (nz : 0<bits/8) (bound : off+bits/8 ≤ Musl.Stdio.fileBytes) :
      field c.mem (word out.values 3) off bits = field out.store (word out.values 3) off bits := by
    apply frame.load (room.access.readAt off _ bound nz).1
    exact fun x hx => (room.access.apartFrame (apart x hx) off _ bound nz).symm
  have rep := file.ofFieldsWithFlags frame.space
    ((congrArg (fun v : BitVec 32 => v &&& ~~~(48 : BitVec 32)) (fields 0 32 (by decide) (by decide))).trans file.flags)
    (fun off bits bound => fields off bits bound.2.1 bound.2.2)
  have cur : DescriptorIs c.mem 3 (.file l.ports.model) := by
    obtain ⟨_,eq⟩ := frame.eq; change DescriptorIs (closeStore out.values out.store) _ _; rw [eq]
    obtain ⟨a,b,d,s,n,obj,tgt⟩ := fd; exact ⟨a,b,d,s,n,obj,tgt⟩
  have after_ := heap.here.keptSafe (initOfAlloc heap.here.inv heap.owned) frame (by
    intro x hx; have sub := within_ x hx
    have tp : NumDisjoint (p.a.tp,8) (windowRange (slot out.values) 2208 488) := by
      unfold NumDisjoint; dsimp only; rw [win.base]
      have := win.low; rcases heap.here.tpOut.2 with hi|lo <;> omega
    refine ⟨Nat.le_trans sub.2 heap.here.stackOff.low,fun f hf => ?_,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub tp⟩
    exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (fieldApart heap.here.inv.1.layout heap.here.stackOff hf))
  have ret : c.ret = 0x402083 := by
    change memLoad (memStore _ (slot out.values) (0x402083 : Ptr)) c.rsp 64 = _
    rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((writable_memStore_iff _).mpr top)
  refine ⟨(sp.trans heap.sp) ▸ origin.layout,?_,fp ▸ heap.owned,fp ▸ rep,cur,?_,⟨?_,ret ▸ by decide⟩,?_,
    (sp.trans heap.sp) ▸ origin.aligned,?_,?_⟩
  · rw [sp,←heap.sp] at *
    exact after_
  · rw [fp]; exact list.stores room frame (fun x hx => .inl (within_ x hx))
  · rw [sp]; exact frame.readable (by simpa using win.readAt (k:=0) (n:=8) (by decide) (by decide))
  · rw [fp]; exact (fields 8 64 (by decide) (by decide)).trans (read.trans (fields 16 64 (by decide) (by decide)).symm)
  · exact (congrArg (Value.get 64) (args.2.2.get 53 (by decide) (by decide))).trans heap.fs
  · exact (congrArg (Value.get 1) (args.2.2.get 22 (by decide) (by decide))).trans heap.df

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader

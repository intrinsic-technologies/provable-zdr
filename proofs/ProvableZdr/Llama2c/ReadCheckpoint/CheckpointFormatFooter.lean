import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatFlush
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Fwrite
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFrame

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Llama2c.Calls WriteRequest

/-- The stderr callback writes below the formatter's saved register slots.
    Its error arm can also update the thread's errno word. -/
theorem checkpointWriterCeiling {vf mid writer} (room : CheckpointFlush vf mid.store)
    (flush : Vfprintf.FlushAt vf mid writer)
    (errno : (Musl.errnoSlot (prepared writer) (word writer.args 53)).toNat+4≤writer.rsp.toNat) :
    ∀ r∈footprint writer, r.1.toNat+r.2≤writer.rsp.toNat+8 := by
  have lower := room.floor
  rw [←flush.sp] at lower
  have low : 144≤writer.rsp.toNat := by omega
  intro r member
  rcases List.mem_append.mp member with first|file
  · rcases List.mem_append.mp first with spill|error
    · obtain ⟨k,bound,width,addr⟩ := slotsIn (below:=112) (above:=8) writer rfl (by decide) (by decide) _ r spill
      rw [addr,rsp_sub_toNat (by omega)]; omega
    · have a : linkSlot writer=writer.rsp-112 := by unfold linkSlot; bv_omega
      have b : linkSlot writer-16=writer.rsp-128 := by rw [a]; bv_omega
      have c : linkSlot writer-32=writer.rsp-144 := by rw [a]; bv_omega
      simp only [errnoRanges,List.mem_cons,List.not_mem_nil,or_false] at error
      rcases error with rfl|rfl|rfl|rfl
      · dsimp only; rw [a]; change (writer.rsp-BitVec.ofNat 64 112).toNat+8≤_
        rw [rsp_sub_toNat (by omega)]; omega
      · dsimp only; rw [b]; change (writer.rsp-BitVec.ofNat 64 128).toNat+8≤_
        rw [rsp_sub_toNat (by omega)]; omega
      · dsimp only; rw [c]; change (writer.rsp-BitVec.ofNat 64 144).toNat+8≤_
        rw [rsp_sub_toNat (by omega)]; omega
      · dsimp only; omega
  · obtain rfl := List.mem_singleton.mp file
    change (WriteRequest.file writer).toNat+232≤_
    rw [show WriteRequest.file writer=stderr from flush.file.trans room.stderr]
    change 0x417020+232≤_; omega

/-- For either pipe answer, restoring the FILE and its error flag preserves
    each word above the writer's return address. -/
theorem checkpointMessageRestored {vf mid writer fd id tid before raw k m w o}
    (room : CheckpointFlush vf mid.store) (flush : Vfprintf.FlushAt vf mid writer)
    (scratch : Scratch writer)
    (errno : (Musl.errnoSlot (prepared writer) (word writer.args 53)).toNat+4≤writer.rsp.toNat)
    (post : PipeWrite.Post writer fd id tid before raw k m w o) :
    let restored := Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)
    Memory.space o.store=Memory.space mid.store ∧ Memory.space restored=Memory.space mid.store ∧
    ∀ (a : Ptr) (n : Nat), a.toNat+n/8≤Memory.userLimit → writer.rsp.toNat+8≤a.toNat →
      memLoad restored a n=memLoad mid.store a n := by
  have push : KeptBytes mid.store writer.mem [(Vfprintf.coreSlot vf,8)] := flush.memory ▸ KeptBytes.store _ _ _
  obtain ⟨space,loads⟩ := post.keeps scratch
  have view := space.trans push.space
  have file := WriteRequest.fileAccessOfSpace room.call.file view
  have undo := Vfprintf.undoFrame vf file
  let final := Vfprintf.unbuffer vf o.store
  have flag := KeptBytes.store final (Vfprintf.stream vf) (memLoad final (Vfprintf.stream vf) 32 ||| memLoad final (Vfprintf.errSlot vf) 32)
  dsimp only
  refine ⟨view,flag.space.trans (undo.space.trans view),?_⟩
  intro a n low high
  have linkLimit := room.stack.high
  rw [←flush.sp] at linkLimit
  have below := room.floor
  rw [←flush.sp] at below
  have endFile : (Vfprintf.stream vf).toNat+Musl.Stdio.fileBytes≤writer.rsp.toNat+8 := by
    rw [room.stderr]; change 0x417020+232≤_; omega
  have apart {m' : KernelData} (v : Memory.space m'=Memory.space mid.store)
      {q : Ptr} {b : Nat} (end_ : q.toNat+b≤writer.rsp.toNat+8) : Apart m' a (n/8) q b := by
    apply Apart.of_space' v
    exact room.stack.injective.apart low (by omega) (.inr (by dsimp only; omega))
  have exactLoad := loads a n low (fun r hr => apart push.space (checkpointWriterCeiling room flush errno r hr))
  have old := push.load (n:=n) low (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr; apply apart rfl; dsimp only; rw [flush.sp]; exact Nat.le_refl _)
  have reset := undo.load (n:=n) low (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr; exact apart view endFile)
  have sticky := flag.load (n:=n) low (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    apply apart (undo.space.trans view)
    change (Vfprintf.stream vf).toNat+4≤_
    change (Vfprintf.stream vf).toNat+232≤_ at endFile; omega)
  exact sticky.trans (reset.trans (exactLoad.trans old))

set_option maxRecDepth 6000 in
/-- The pre-writev frame suffices for both returns after any accepted pipe
    answer. The seven vfprintf slots and fprintf's return word are above
    every store made by the callback and the FILE restoration. -/
theorem checkpointMessageFooter {p vf : Call} {mid writer fd id tid before raw k m w o}
    (room : CheckpointFlush vf mid.store) (flush : Vfprintf.FlushAt vf mid writer)
    (past : Print.Arrived p true vf) (win : Window mid.store p.rsp 1200 8)
    (footer : Vfprintf.Footer vf mid.store) (guard : memLoad mid.store p.rsp 64=p.ret)
    (write : Writable code mid.store p.rsp 8) (scratch : Scratch writer)
    (errno : (Musl.errnoSlot (prepared writer) (word writer.args 53)).toNat+4≤writer.rsp.toNat)
    (post : PipeWrite.Post writer fd id tid before raw k m w o) :
    (FileAccess o.store (Vfprintf.stream vf) ∧ Readable o.store (Vfprintf.oldBuffer vf) 8 ∧
      Vfprintf.OutputFooter vf (Vfprintf.unbuffer vf o.store)) ∧
    (let retMem := Vfprintf.restored vf (Vfprintf.unbuffer vf o.store)
     Readable retMem p.rsp 8 ∧ memLoad retMem p.rsp 64=p.ret ∧ Writable code retMem p.rsp 8) := by
  obtain ⟨view,restored,loads⟩ := checkpointMessageRestored room flush scratch errno post
  have vfSp : vf.rsp=p.rsp-224 := past.child.stack
  have sp : writer.rsp=p.rsp-BitVec.ofNat 64 640 := by
    rw [flush.sp]; unfold Vfprintf.coreSlot Vfprintf.base; rw [vfSp]; bv_omega
  have spNat : writer.rsp.toNat=p.rsp.toNat-640 := sp ▸ win.at_ (k:=640) (by decide)
  have low := win.low
  have file := WriteRequest.fileAccessOfSpace room.call.file view
  have undo := (Vfprintf.undoFrame vf file).space
  have atUndo := win.of_space (undo.trans view)
  have err : Vfprintf.errSlot vf=p.rsp-BitVec.ofNat 64 620 := by
    unfold Vfprintf.errSlot Vfprintf.base; rw [vfSp]; bv_omega
  refine ⟨⟨file,⟨room.call.old.1,Accessible.of_space' view room.call.old.2⟩,
    ⟨WriteRequest.fileAccessOfSpace file undo,err ▸ atUndo.readAt (k:=620) (by decide) (by decide),?_⟩⟩,?_⟩
  · refine ⟨fun i hi => ⟨(footer.read i hi).1,Accessible.of_space' restored (footer.read i hi).2⟩,?_,footer.low⟩
    intro i hi
    have addr : StackWords.slot vf i=p.rsp-BitVec.ofNat 64 (224+8*i.val) := by
      unfold StackWords.slot; rw [vfSp,BitVec.sub_sub,BitVec.ofNat_add]; rfl
    have slotNat := win.at_ (k:=224+8*i.val) (by omega)
    apply (loads _ 64 (footer.read i hi).1 ?_).trans (footer.value i hi)
    rw [addr,slotNat]; omega
  · dsimp only
    have rd : Readable mid.store p.rsp 8 := by simpa using win.readAt (k:=0) (n:=8) (by decide) (by decide)
    exact ⟨⟨rd.1,Accessible.of_space' restored rd.2⟩,(loads _ 64 rd.1 (by omega)).trans guard,
      ⟨write.1,Accessible.of_space' restored write.2.1,fun a h => Apart.of_space' restored (write.2.2 a h)⟩⟩

end ProvableZdr.Llama2c.ReadCheckpoint

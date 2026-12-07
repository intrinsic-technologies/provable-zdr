import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenFacts
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringDryCopy

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Musl.Fmt Musl.Fmt.Print Llama2c.Calls Mallocng

/-- All stores in fprintf's integer varargs prologue end below the caller's return word. -/
private theorem fprintfGuard {p vf : Call} (entry : Print.Entry p) (past : Print.Arrived p true vf)
    (win : Window p.mem p.rsp 224 8) : memLoad vf.mem p.rsp 64=p.ret := by
  have bound (i : Print.Slot) (pos : 0<i.val) : (StackWords.slot p i).toNat+8≤p.rsp.toNat := by
    have hi := i.isLt
    have lo := win.low
    unfold StackWords.slot
    rw [win.at_ (k:=8*i.val) (by omega)]
    omega
  have frame := Print.frame p true
  rw [←past.child.memory] at frame
  apply frame.load entry.ret.1.1
  intro y hy
  have end_ : y.1.toNat+y.2≤p.rsp.toNat := by
    rcases List.mem_append.mp hy with spill|header
    · obtain ⟨q,actual,rfl⟩ := List.mem_map.mp spill
      apply bound q.1
      simp only [Print.registerSpills,ite_true,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at actual
      rcases actual with rfl|rfl|rfl|rfl <;> dsimp only <;> decide
    · simp only [Print.headerWrites,List.mem_cons,List.not_mem_nil,or_false] at header
      rcases header with rfl|rfl|rfl|rfl|rfl
      · have := bound 26 (by decide); change (Print.ap p).toNat+4≤_; unfold Print.ap; omega
      · exact bound 25 (by decide)
      · have b := bound 26 (by decide); change (Print.fpSlot p).toNat+4≤_
        rw [entry.fpAddr]; unfold Print.ap; omega
      · exact bound 24 (by decide)
      · exact bound 28 (by decide)
  apply win.injective.apart entry.ret.1.1 (by have := win.high; omega)
  exact .inr end_

/-- The outer fprintf return word and vfprintf's seven slots after all dry,
    temporary-buffer and formatting stores, immediately before the callback. -/
theorem openMessageSaved {caller p vf d core : Call} {o : Build.Out} {checked : Build.Out} {B : Ptr} {mid : KernelData}
    (entry : Print.Entry p) (past : Print.Arrived p true vf) (sp : p.rsp=caller.rsp-1056)
    (memory : Build.OpenCoreMemory caller vf core o B) (file : Vfprintf.stream vf=stderr)
    (dry : Vfprintf.CoreChild vf d 0) (dmem : d.mem=Vfprintf.dryMem vf) (done_ : DryResult d (coreBase d) checked)
    (mem : core.mem=Vfprintf.freshMem .temporary vf checked.store)
    (fin : ErrFinal (requireQuiet:=false) B 17 core mid) :
    Window mid p.rsp 2208 8 ∧ Vfprintf.Footer vf mid ∧ memLoad mid p.rsp 64=p.ret ∧ Writable code mid p.rsp 8 := by
  have post := fin.kept
  have fresh := Build.freshFoot vf checked.store
  rw [←mem] at fresh
  have drySpace := done_.2.2.2.space.trans (dmem ▸ (Vfprintf.dryFrame vf).space)
  have wrapper := Print.frame p true
  rw [←past.child.memory] at wrapper
  have r := memory.region.ofSpace (fresh.space.trans drySpace).symm
  have low := memory.region.low
  have bound := memory.window.low
  have high := memory.window.high
  have floor := memory.floor
  have b := memory.low
  have below : 0x417108 ≤ B.toNat := by omega
  have windowCore : Window core.mem p.rsp 2208 8 := sp ▸ (memory.window.lower (d:=1056) (by decide)).shrink (by decide) (by decide)
  have windowP := windowCore.of_space ((fresh.space.trans (drySpace.trans wrapper.space)).symm)
  have guard := fprintfGuard entry past (windowP.shrink (by decide) (by decide))
  have guardLow := entry.ret.1.1
  have ps : p.rsp.toNat=B.toNat+1032 := by
    rw [sp]; change (caller.rsp-BitVec.ofNat 64 1056).toNat=_
    rw [memory.window.at_ (k:=1056) (by decide)]; omega
  have wend : ∀ y ∈ errWall B, y.1.toNat+y.2≤B.toNat+592 := by
    intro y hy
    simp only [errWall,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · dsimp only; omega
    · change (B+440#64).toNat+4≤_; rw [toNat_add_ofNat low (show 440<1328 by decide)]; omega
    · change (B+512#64).toNat+80≤_; rw [toNat_add_ofNat low (show 512<1328 by decide)]; omega
    · change 0x417048+8≤_; omega
  have fend : ∀ y ∈ Build.freshWrites vf, y.1.toNat+y.2≤B.toNat+432 := by
    intro y hy; rcases Build.freshWritesNat memory.vsp low file y hy with h|h <;> omega
  have before := vfDryFooter r memory.vsp (by rw [past.child.guard entry]; decide) dry dmem done_
  have f := (before.kept fresh (by
    intro i hi y hy
    have addr := vfFooterAddr memory.vsp low i
    have lim := fend y hy
    apply (memory.window.injective.of_space fresh.space.symm).apart (before.read i hi).1 (by omega)
    exact .inr (by dsimp only; omega))).kept post (by
      intro i hi y hy
      have addr := vfFooterAddr memory.vsp low i
      have lim := wend y hy
      apply memory.window.injective.apart (by have := i.isLt; omega) (by omega)
      exact .inr (by dsimp only; omega))
  have wmid := windowCore.of_space post.space
  have mainDry := (vfDryCompleted r memory.vsp dry dmem done_).1
  have vfWord := mainDry.load (a:=p.rsp) (n:=64) guardLow (by
    intro y hy; obtain rfl := List.mem_singleton.mp hy
    apply (memory.window.injective.of_space (fresh.space.trans drySpace).symm).apart guardLow (by dsimp only at *; omega)
    exact .inr (by dsimp only; omega))
  have freshWord := fresh.load (a:=p.rsp) (n:=64) guardLow (by
    intro y hy; have lim := fend y hy
    apply (memory.window.injective.of_space fresh.space.symm).apart guardLow (by omega)
    exact .inr (by dsimp only; omega))
  have emitWord := post.load (a:=p.rsp) (n:=64) guardLow (by
    intro y hy; have lim := wend y hy; apply memory.window.injective.apart guardLow (by omega)
    exact .inr (by dsimp only; omega))
  refine ⟨wmid,f,emitWord.trans (freshWord.trans (vfWord.trans guard)),?_⟩
  rw [sp]
  exact post.writable (memory.window.writeAt (k:=1056) (by decide) (by decide))

/-- The callback receives printf_core's live temporary buffer in its first iovec. -/
theorem openMessageBuffer {vf inner core : Call} {mid : Build.Out} {B : Ptr}
    (sp : vf.rsp=B+808#64) (room : Build.OpenFlush vf mid.store) (flush : Vfprintf.FlushAt vf mid inner)
    (fin : ErrFinal (requireQuiet:=false) B 17 core mid.store) : WriteRequest.base inner=Vfprintf.scratchBuffer vf := by
  have far : Outside (Vfprintf.coreSlot vf) 112 8 (Vfprintf.stream vf) Musl.Stdio.fileBytes :=
    room.stderr ▸ ⟨by decide,.inl room.floor⟩
  have apart : Apart mid.store (Vfprintf.coreSlot vf) 8 (Vfprintf.stream vf) Musl.Stdio.fileBytes := by
    simpa using (room.stack.outApart far (x:=(Vfprintf.coreSlot vf-BitVec.ofNat 64 0,8))
      ⟨0,by decide,by change 8≤0+8; decide,rfl⟩).symm
  have fieldAt := flush.field room.call.file apart 56 64 (by decide) (by decide)
  have next : field mid.store (Vfprintf.stream vf) 56 64=errBuffer B := room.stderr ▸ fin.file.wbase
  have pointer : errBuffer B=Vfprintf.scratchBuffer vf := by
    unfold Vfprintf.scratchBuffer Vfprintf.base errBuffer
    rw [sp]; bv_omega
  exact (congrArg (fun f => field inner.mem f 56 64) flush.file).trans (fieldAt.trans (next.trans pointer))

end ProvableZdr.Llama2c.BuildTokenizer.Machine

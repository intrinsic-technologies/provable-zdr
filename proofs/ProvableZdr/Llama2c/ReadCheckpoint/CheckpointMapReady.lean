import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointMapWindow
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointMapCall
import ProvableZdr.Llama2c.ReadCheckpoint.RefillDestination

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Mallocng Composition Musl.Mman Mmap

/-- Live inputs at the raw reopen. RBX no longer owns a FILE after fclose.
    R13, R14 and R15 still name the transformer's size, mmap and FD fields. -/
structure ReopenStack (l : Launch) (c : Call) : Prop where
  frame : MapWindow c.mem c.rsp
  sys : HeapSys c.mem
  settings : c.mem.hostFacts.settings = l.initial.external.hostFacts.settings
  fresh : UnmappedFile (Memory.space c.mem) l.ports.model
  codeMapped : ∀ x ∈ Img.code, (Memory.space c.mem).mappingAt? x.1.toNat ≠ none
  fs : word c.args 53 = 0x418078
  size : word c.args 13 = c.rsp+480
  data : word c.args 14 = c.rsp+472
  fd : word c.args 15 = c.rsp+464
  length : memLoad c.mem (c.rsp+480) 64 = lengthWord

/-- The arguments and saved main-frame word at the actual mmap CALL. -/
structure MapEntry (l : Launch) (c : Call) (a : MmapFile.Activation) : Prop where
  ready : MmapFile.ReadyWith a True
  frame : MapWindow a.caller.mem a.caller.rsp
  file : a.src.file.file = l.ports.model
  fs : word a.caller.args 53 = 0x418078
  sp : a.caller.rsp = c.rsp
  data : word a.caller.args 14 = a.caller.rsp+472
  codeMapped : ∀ x ∈ Img.code, (Memory.space a.caller.mem).mappingAt? x.1.toNat ≠ none
  path : memLoad a.caller.mem (a.caller.rsp+136) 64 = memLoad c.mem (c.rsp+136) 64

private theorem sourceFile {k id} (src : Source k) (opened : Opened k id) : src.file.file = id := by
  obtain ⟨table,fd,sel,atFd,obj⟩ := opened
  obtain rfl := Option.some.inj (sel.symm.trans src.selected)
  have found := src.file.descriptorPresent
  rw [src.fd] at found
  obtain rfl := Option.some.inj (atFd.symm.trans found)
  have target := src.file.targetIsFile
  rw [Option.some.inj (src.file.openFilePresent.symm.trans obj)] at target
  exact OpenTarget.file.inj target.symm

theorem ReopenStack.fdWrite {l c o} (h : ReopenStack l c) (ret : RawReopenFrame c o l.ports.model) :
    Writable code o.store (word o.values 15) 4 := by
  rw [show word o.values 15 = c.rsp+464 from (congrArg (Value.get 64) (ret.saved 15 (by decide))).trans h.fd]
  exact (h.frame.reopened ret h.fs).write (i:=464) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem ReopenStack.mapReady {l c o w} (h : ReopenStack l c) (ret : RawReopenFrame c o l.ports.model)
    (tree : c.mem.fileSystem = l.initial.external.fileSystem)
    (ok : (word o.values 0).setWidth 32 ≠ 0xffffffff)
    (r8 : word w 8 = ((word o.values 0).setWidth 32).setWidth 64)
    (test : RegistersKeptBut [8,19] o.values w) :
    let mid := memStore o.store (word o.values 15) ((word o.values 0).setWidth 32)
    Readable mid (word w 13) 8 ∧ Writable code mid (slot w) 8 ∧
    ∀ args, MmapArgs w mid args → ∃ a : MmapFile.Activation,
      a.caller = ⟨args,memStore mid (slot w) (0x4020b6 : Ptr)⟩ ∧ MapEntry l c a := by
  let mid := memStore o.store (word o.values 15) ((word o.values 0).setWidth 32)
  obtain ⟨raw,opened⟩ := ret.fd.resolve_left (fun z => ok (z ▸ rfl))
  have before := h.frame.reopened ret h.fs
  have sp : slot w = c.rsp := by
    unfold slot; rw [show word w 4 = word o.values 4 from congrArg (Value.get 64) (test.get 4 (by decide) (by decide)),ret.rsp]; bv_omega
  have origin (i : Fin Reg.count) (saved : i ∈ Musl.calleeSaved) (skip : i.val ∉ [8,19]) :
      word w i.val i.isLt = word c.args i.val i.isLt :=
    congrArg (Value.get 64) ((test.get i.val i.isLt skip).trans (ret.saved i saved))
  have size : word w 13 = c.rsp+480 := (origin 13 (by decide) (by decide)).trans h.size
  have fd : word o.values 15 = c.rsp+464 := (congrArg (Value.get 64) (ret.saved 15 (by decide))).trans h.fd
  have frame : MapWindow mid c.rsp := by dsimp only [mid]; rw [fd]; exact before.store _ (i:=464) (by decide) (by decide)
  have wordAt (i : Nat) (hi : i+8 ≤ 488) : memLoad o.store (c.rsp+BitVec.ofNat 64 i) 64 =
      memLoad c.mem (c.rsp+BitVec.ofNat 64 i) 64 := by
    apply ret.wordAt _ (h.frame.read (by omega : i < 488) hi).1
    · apply h.frame.window.injective.apart (h.frame.read (by omega : i < 488) hi).1
        (h.frame.window.readAt (k:=128) (n:=128) (by decide) (by decide)).1
      right; change (c.rsp-(128 : Ptr)).toNat+128 ≤ (c.rsp+BitVec.ofNat 64 i).toNat
      have lo : (c.rsp-128).toNat = c.rsp.toNat-128 := h.frame.window.at_ (k:=128) (by decide)
      rw [lo,h.frame.addr (by omega : i < 488)]; have := h.frame.window.low; omega
    · change Apart c.mem _ 8 (Musl.errnoSlot c.mem (word c.args 53)) 4
      rw [h.fs]; exact (h.frame.outside h.frame.tls.errnoOut (by omega : i < 488) hi).symm
  have write := KeptBytes.store o.store (word o.values 15) ((word o.values 0).setWidth 32)
  have value : memLoad mid (word w 13) 64 = lengthWord := by
    rw [size]; apply Eq.trans (write.load (before.read (i:=480) (by decide) (by decide : 480+8≤488)).1 ?_) ((wordAt 480 (by decide)).trans h.length)
    intro r hr; obtain rfl := List.mem_singleton.mp hr; rw [fd]
    exact before.apart (i:=480) (j:=464) (n:=8) (m:=4) (by decide) (by decide) (by decide) (by decide) (by decide)
  have slotWr : Writable code mid (slot w) 8 := sp ▸ (by simpa using frame.write (i:=0) (n:=8) (by decide) (by decide))
  refine ⟨size ▸ frame.read (i:=480) (by decide) (by decide),slotWr,?_⟩
  intro args move
  let d : Call := ⟨args,memStore mid (slot w) (0x4020b6 : Ptr)⟩
  have retPC : d.ret = 0x4020b6 := by
    change memLoad (memStore mid _ _) (word args 4) 64 = _
    rw [move.2.2.2.2.2.2.1]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ slotWr
  have stack : d.rsp = c.rsp := move.2.2.2.2.2.2.1.trans sp
  have push := KeptBytes.store mid (slot w) (0x4020b6 : Ptr)
  have actual : MapWindow d.mem d.rsp := by
    rw [stack]; change MapWindow (memStore mid (slot w) _) _; rw [sp]
    simpa using frame.store (0x4020b6 : Ptr) (i:=0) (by decide) (by decide)
  have both := write.trans push
  obtain ⟨b,eq⟩ := both.eq
  change d.mem = {o.store with backing := b} at eq
  have seen : Opened d.mem l.ports.model := eq ▸ opened.backing b
  obtain ⟨src⟩ := checkpointMmapSource l (eq ▸ ret.fileSystem.trans tree) (eq ▸ ret.settings.trans h.settings) seen
  have file := sourceFile src seen
  let a : MmapFile.Activation := ⟨d,src⟩
  have sys := (ret.heap h.sys).of_kept both
  have savedReg (i : Fin Reg.count) (member : i ∈ Musl.calleeSaved) (tgt : i.val ∉ [1,2,4,6,7,9]) (skip : i.val ∉ [8,19]) :
      word args i.val i.isLt = word c.args i.val i.isLt :=
    (congrArg (Value.get 64) (move.2.2.2.2.2.2.2.get i.val i.isLt tgt)).trans (origin i member skip)
  have fs := (savedReg 53 (by decide) (by decide) (by decide)).trans h.fs
  obtain ⟨space,sel,valid⟩ := sys.space
  have view : Memory.space d.mem = Memory.space c.mem := both.space.trans ret.space
  refine ⟨a,rfl,⟨⟨actual.wrapper sys.ready fs ⟨(by simpa using actual.read (i:=0) (n:=8) (by decide) (by decide)),retPC ▸ (by decide)⟩ (by decide),
    ⟨space,sel⟩,fun p hit => Option.some.inj (hit.symm.trans sel) ▸ valid,?_,trivial,?_⟩,actual,file,fs,stack,?_,?_,?_⟩⟩
  · change mmapArgs args = fileArgs
    unfold mmapArgs
    rw [move.1,move.2.1,value,move.2.2.1,move.2.2.2.1,move.2.2.2.2.1,r8,raw,move.2.2.2.2.2.1]; rfl
  · change UnmappedFile (Memory.space d.mem) src.file.file; rw [file,view]; exact h.fresh
  · change word args 14 = d.rsp + 472
    rw [stack]; exact (savedReg 14 (by decide) (by decide) (by decide)).trans h.data
  · change ∀ x ∈ code, _; rw [view]; exact h.codeMapped
  · change memLoad d.mem (d.rsp+136) 64 = _
    rw [stack]; apply Eq.trans (both.load (before.read (i:=136) (by decide) (by decide : 136+8≤488)).1 ?_) (wordAt 136 (by decide))
    intro r hr; rcases List.mem_cons.mp hr with rfl|hr
    · rw [fd]; exact before.apart (i:=136) (j:=464) (n:=8) (m:=4) (by decide) (by decide) (by decide) (by decide) (by decide)
    · obtain rfl := List.mem_singleton.mp hr; rw [sp]
      simpa using before.apart (i:=136) (n:=8) (j:=0) (m:=8) (by decide) (by decide) (by decide) (by decide) (by decide)

end ProvableZdr.Llama2c.ReadCheckpoint

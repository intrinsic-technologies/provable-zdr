import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatCore
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempStartInv

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Vfprintf
set_option maxRecDepth 8192

/-- Physical state when the formatter returns to the temporary stderr
    buffer. The descriptor and spill geometry refer to that same return. -/
structure CheckpointFlush (c : Call) (m : KernelData) : Prop where
  call : Vfprintf.FlushEntry c m
  window : Vfprintf.TemporaryWindow c m
  stderr : stream c=Musl.Stdio.stderr
  fd : field m (stream c) 120 32=2
  stack : Window m (coreSlot c) 112 8
  floor : 0x417020+232≤(coreSlot c).toNat-112

/-- The callback's saved register slots, stderr descriptor and buffer bound
    all come from the same physical temporary flush. -/
theorem CheckpointFlush.writerInput {c mid inner} (h : CheckpointFlush c mid.store)
    (flush : Vfprintf.FlushAt c mid inner) :
    WriteRequest.Input inner 2 ∧ (WriteRequest.buffered inner).toNat≤80 := by
  have fr : KeptBytes mid.store inner.mem [(coreSlot c,8)] := flush.memory ▸ KeptBytes.store _ _ _
  have win : Window inner.mem inner.rsp 112 8 := flush.sp ▸ h.stack.of_space fr.space
  have file : WriteRequest.file inner=stream c := flush.file
  have data := WriteRequest.fileAccessOfSpace h.call.file fr.space
  have far : Outside (coreSlot c) 112 8 (stream c) fileBytes := by
    rw [h.stderr]; exact ⟨by decide,.inl h.floor⟩
  have slot : Apart mid.store (coreSlot c) 8 (stream c) fileBytes := by
    simpa using (h.stack.outApart far (x:=(coreSlot c-BitVec.ofNat 64 0,8))
      ⟨0,by decide,by change 8≤0+8; decide,rfl⟩).symm
  have input : WriteRequest.Input inner 2 := by
    refine ⟨win.room inner rfl rfl (by decide) (by decide),file ▸ data,?_,?_,.inr rfl⟩
    · intro i; rw [file]; exact (win.apartSlot inner rfl (by decide) (by decide) (flush.sp ▸ far) i).symm
    · rw [file]; exact (flush.field h.call.file slot 120 32 (by decide) (by decide)).trans h.fd
  have amount : (WriteRequest.buffered inner).toNat≤80 := by
    have hi := h.window.bounds
    unfold WriteRequest.buffered WriteRequest.pos WriteRequest.base
    rw [file,flush.field h.call.file slot 40 64 (by decide) (by decide),flush.field h.call.file slot 56 64 (by decide) (by decide)]
    rcases hi with ⟨b,p,_⟩|⟨lo,b,p,upper⟩
    · rw [p,b]; decide
    · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr b)]; omega
  exact ⟨input,amount⟩

/-- Writing the Print.diagnostic into the temporary buffer keeps the flush entry:
    only the frame scratch, gp_offset, buffer and FILE cursor changed. -/
theorem CheckpointFlush.afterEmit {requireQuiet : Bool} {vf core : Call} {B : Ptr} {L : Nat} {k : KernelData}
    (vsp : vf.rsp=B+808#64) (h : CheckpointFlush vf core.mem) (fin : ErrFinal (requireQuiet:=requireQuiet) B L core k) : CheckpointFlush vf k := by
  have kept := fin.kept
  have low := fin.file.low; have ab := fin.file.above; have small := fin.file.small
  have inj : AllInjective core.mem := fin.file.inj.of_space kept.space.symm
  have ul : Memory.userLimit=2^47 := rfl
  have bufN := fin.file.bufNat
  have f40 := stderr40
  have wallN : ∀ w∈errWall B, (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+392) ∨
      (B.toNat+440≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+444) ∨ (B.toNat+512≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+592) ∨
      (w.1.toNat=0x417048 ∧ w.2=8) := by
    intro w hw
    simp only [errWall,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> dsimp only
    · exact .inl ⟨Nat.le_refl _,by omega⟩
    · exact .inr (.inl ⟨by err_arith low,by err_arith low⟩)
    · exact .inr (.inr (.inl ⟨by omega,by omega⟩))
    · exact .inr (.inr (.inr ⟨f40,rfl⟩))
  have far {x : BitVec 64} {r : Nat} (lo : x.toNat+r/8≤Memory.userLimit)
      (gap : ∀ w∈errWall B, x.toNat+r/8≤w.1.toNat ∨ w.1.toNat+w.2≤x.toNat) : memLoad k x r=memLoad core.mem x r := by
    apply kept.load_disj inj lo
    intro w hw; refine ⟨?_,gap w hw⟩
    rcases wallN w hw with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> omega
  have file := h.stderr
  have fld (off bits : Nat) (hi : off+bits/8≤232) (nz : 0<bits/8) (gap : off+bits/8≤40 ∨ 48≤off) :
      field k (Vfprintf.stream vf) off bits=field core.mem (Vfprintf.stream vf) off bits := by
    rw [file]; unfold field; have a := stderrOff off (by omega)
    apply far (by omega)
    intro w hw; rcases wallN w hw with ⟨a',b⟩|⟨a',b⟩|⟨a',b⟩|⟨a',b⟩ <;> omega
  have old : (Vfprintf.oldBuffer vf).toNat=B.toNat+424 := by
    rw [show Vfprintf.oldBuffer vf=B+BitVec.ofNat 64 424 by unfold Vfprintf.oldBuffer Vfprintf.base; rw [vsp]; bv_omega]
    exact offLit low 424 (by decide)
  have sb : Vfprintf.scratchBuffer vf=errBuffer B := by unfold Vfprintf.scratchBuffer Vfprintf.base errBuffer; rw [vsp]; bv_omega
  refine ⟨⟨WriteRequest.fileAccessOfSpace h.call.file kept.space,kept.readable h.call.old,?_,
    (fld 72 64 (by decide) (by decide) (by decide)).trans h.call.target,kept.writable h.call.push⟩,
    ⟨(fld 88 64 (by decide) (by decide) (by decide)).trans h.window.buffer,
      (fld 96 64 (by decide) (by decide) (by decide)).trans h.window.size,?_,
      (fld 8 64 (by decide) (by decide) (by decide)).trans h.window.rpos,
      (fld 16 64 (by decide) (by decide) (by decide)).trans h.window.rend⟩,file,
    (fld 120 32 (by decide) (by decide) (by decide)).trans h.fd,h.stack.of_space kept.space,h.floor⟩
  · rw [far (by omega) (by intro w hw; rcases wallN w hw with ⟨a',b⟩|⟨a',b⟩|⟨a',b⟩|⟨a',b⟩ <;> omega)]
    exact h.call.nonnull
  · rw [file,fin.file.wbase,fin.file.wpos,fin.file.wend,sb]
    right
    have p := fin.file.posNat
    have e : (errBuffer B+80#64).toNat=B.toNat+592 := by
      rw [show errBuffer B+80#64=B+u64 592 by unfold errBuffer u64; bv_omega]; exact addNat low (by decide)
    rw [p,e,bufN]; omega

set_option maxRecDepth 7000 in
/-- Scratch slots in the formatter and stable stderr fields required to
project its temporary FILE onto the original permanent buffer. -/
theorem checkpointTempGeometry {vf : Call} {m B} (region : Region m B 808)
    (low : 0x419000≤B.toNat) (inj : AllInjective m)
    (sp : vf.rsp=B+808#64) (file : stream vf=stderr) :
    TempSlots vf m ∧
    (∀ r∈stableWords, ∀ w∈projectWrites vf, Apart m (stream vf+BitVec.ofNat 64 r.1) (r.2/8) w.1 w.2) ∧
    ∀ w∈installWrites vf, Apart m (stream vf) 4 w.1 w.2 := by
  have old : oldBuffer vf=B+424#64 := by unfold oldBuffer base; rw [sp]; bv_omega
  have error : errSlot vf=B+412#64 := by unfold errSlot base; rw [sp]; bv_omega
  have core : coreSlot vf=B+392#64 := by unfold coreSlot base; rw [sp]; bv_omega
  have n392 : (B+392#64).toNat=B.toNat+392 := toNat_add_ofNat region.low (by decide : 392<808)
  have n412 : (B+412#64).toNat=B.toNat+412 := toNat_add_ofNat region.low (by decide : 412<808)
  have n424 : (B+424#64).toNat=B.toNat+424 := toNat_add_ofNat region.low (by decide : 424<808)
  let fixed : List Range := [(stderr,4),(stderr+8,16),(stderr+32,16),(stderr+56,8),
    (stderr+88,8),(stderr+96,8),(stderr+136,4)]
  let stack : List Range := [(B+392#64,8),(B+412#64,4),(B+424#64,8)]
  have classify : ∀ w∈projectWrites vf, w∈fixed ∨ w∈stack := by
    intro w hw
    simp only [projectWrites,installWrites,tempTailWrites,Towrite.writes,Towrite.markedWrites,
      Towrite.windowWrites,file,old,error,core,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [fixed,stack]
  have fbound : ∀ w∈fixed, w.1.toNat+w.2≤0x417108 := by decide
  have stackBound : ∀ w∈stack, B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+432 := by
    intro w hw; simp only [stack,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> dsimp only <;> omega
  have limit := region.low
  have fromSlot (p : Ptr) (n : Nat) (lo : B.toNat≤p.toNat) (hi : p.toNat+n≤B.toNat+432)
      (w : Range) (hw : w∈fixed) : Apart m p n w.1 w.2 := by
    have f := fbound _ hw
    exact inj.apart (by omega) (Nat.le_trans f (by decide)) (.inr (by dsimp only; omega))
  have slotAfter (w : Range) (hw : w∈stack) (a : Ptr) (n : Nat) (end_ : a.toNat+n≤0x417108) : Apart m a n w.1 w.2 := by
    obtain ⟨s,e⟩ := stackBound _ hw
    exact inj.apart (Nat.le_trans end_ (by decide)) (by omega) (.inl (by dsimp only; omega))
  have slotErr : ∀ w∈[(stream vf+96,8),(stream vf+56,8),(oldBuffer vf,8)]++tempTailWrites vf,
      Apart m (errSlot vf) 4 w.1 w.2 := by
    simp only [tempTailWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,old,core,file,error,List.cons_append,List.nil_append]
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first
      | apply fromSlot <;> first | omega | (simp [fixed]; done)
      | apply inj.apart <;> simp only [NumDisjoint,n392,n412,n424] <;> omega
  refine ⟨⟨error ▸ region.readAt 412 4 (by decide) (by decide),old ▸ region.readAt 424 8 (by decide) (by decide),?_,?_,slotErr⟩,?_,?_⟩
  · rw [file,error]
    exact inj.apart (by decide) (by omega) (.inl (by change 0x417078+8≤(B+412#64).toNat; omega))
  · intro w hw
    rw [old]
    simp only [tempTailWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,core,file,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first
      | apply fromSlot <;> first | omega | (simp [fixed]; done)
      | apply inj.apart <;> simp only [NumDisjoint,n392,n424] <;> omega
  · intro r hr w hw
    rw [file]
    have width : ∀ z∈stableWords, (stderr+BitVec.ofNat 64 z.1).toNat+z.2/8≤0x417108 := by decide
    rcases classify w hw with fixed_|stack_
    · have sep : ∀ z∈stableWords, ∀ y∈fixed, (stderr+BitVec.ofNat 64 z.1).toNat+z.2/8≤y.1.toNat ∨
          y.1.toNat+y.2≤(stderr+BitVec.ofNat 64 z.1).toNat := by decide +kernel
      exact inj.apart (Nat.le_trans (width _ hr) (by decide)) (Nat.le_trans (fbound _ fixed_) (by decide)) (sep r hr w fixed_)
    · exact slotAfter w stack_ _ _ (width _ hr)
  · intro w hw
    rw [file]
    have classifyInstall : w∈fixed.tail ∨ w∈stack := by
      simp only [installWrites,tempTailWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,
        file,old,error,core,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      all_goals simp [fixed,stack]
    rcases classifyInstall with h|h
    · have proof : ∀ y∈fixed.tail, stderr.toNat+4≤y.1.toNat ∧ y.1.toNat+y.2≤Memory.userLimit := by decide
      exact inj.apart (by decide) (proof _ h).2 (.inl (proof _ h).1)
    · exact slotAfter w h _ _ (by decide)

/-- The 22 emitted bytes change the formatter stack, its buffer and
stderr's wpos. Undoing the temporary FILE restores the original representation. -/
theorem checkpointTempRender {vf core : Call} {B : Ptr} {m : KernelData}
    (h : CheckpointFlush vf core.mem) (fin : ErrFinal (requireQuiet:=false) B 22 core m)
    (sp : vf.rsp=B+808#64) (floor : 0x419000≤B.toNat)
    (rep : FileRep (unbuffer vf core.mem) (stream vf) .stderr)
    (buf : memLoad core.mem (oldBuffer vf) 64=FileKind.stderr.buffer (stream vf))
    (saved : memLoad core.mem (errSlot vf) 32=oldError vf vf.mem) :
    FileRep (unbuffer vf m) (stream vf) .stderr ∧
    memLoad m (oldBuffer vf) 64=FileKind.stderr.buffer (stream vf) ∧
    memLoad m (errSlot vf) 32=oldError vf vf.mem ∧
    ∀ a bits, a.toNat+bits/8≤0x419000 → NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes) →
      memLoad m a bits=memLoad core.mem a bits := by
  have room := h.afterEmit sp fin
  have limit := fin.file.low
  have n440 : (B+440#64).toNat=B.toNat+440 := toNat_add_ofNat limit (by decide : 440<592)
  have n512 := fin.file.bufNat
  have inj := fin.file.inj.of_space fin.kept.space.symm
  have wall (a : Ptr) (bits : Nat) (bound : a.toNat+bits/8≤Memory.userLimit)
      (stack : a.toNat+bits/8≤B.toNat ∨ (B.toNat+392≤a.toNat ∧ a.toNat+bits/8≤B.toNat+440))
      (field_ : a.toNat+bits/8≤0x417048 ∨ 0x417050≤a.toNat) : memLoad m a bits=memLoad core.mem a bits := by
    apply fin.kept.load_disj inj bound
    intro w hw
    simp only [errWall,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    all_goals simp only [NumDisjoint,n440,n512,stderr40] <;> omega
  have old : oldBuffer vf=B+424#64 := by unfold oldBuffer base; rw [sp]; bv_omega
  have err : errSlot vf=B+412#64 := by unfold errSlot base; rw [sp]; bv_omega
  have bo : (oldBuffer vf).toNat=B.toNat+424 := old ▸ toNat_add_ofNat limit (by decide : 424<592)
  have eo : (errSlot vf).toNat=B.toNat+412 := err ▸ toNat_add_ofNat limit (by decide : 412<592)
  have buffer := (wall (oldBuffer vf) 64 (by omega) (by omega) (by omega)).trans buf
  have error := (wall (errSlot vf) 32 (by omega) (by omega) (by omega)).trans saved
  have file := room.call.file
  have undo := WriteRequest.fileAccessOfSpace file (unbufferFrame vf m).space
  have view : Memory.space (unbuffer vf m)=Memory.space (unbuffer vf core.mem) :=
    (unbufferFrame vf m).space.trans (fin.kept.space.trans (unbufferFrame vf core.mem).space.symm)
  have keep (off bits : Nat) (member : (off,bits)∈(0,32)::stableWords) :
      field (unbuffer vf m) (stream vf) off bits=field (unbuffer vf core.mem) (stream vf) off bits := by
    have bounds : ∀ z ∈ (0,32)::stableWords, 0<z.2/8 ∧ z.1+z.2/8≤Musl.Stdio.fileBytes ∧
      (z.1+z.2/8≤32 ∨ 48≤z.1) ∧ (z.1+z.2/8≤56 ∨ 64≤z.1) ∧ (z.1+z.2/8≤88 ∨ 104≤z.1) := by decide +kernel
    obtain ⟨nz,fit,we,wb,ptr⟩ := bounds (off,bits) member
    dsimp only at nz fit we wb ptr
    have pos : (stream vf+BitVec.ofNat 64 off).toNat=stderr.toNat+off := by
      rw [h.stderr]; exact toNat_add_ofNat (by decide : stderr.toNat+233≤Memory.userLimit) (by change off<233; change off+bits/8≤232 at fit; omega)
    have start : stderr.toNat=0x417020 := rfl
    have limit_ : Memory.userLimit=2^47 := rfl
    change off+bits/8≤232 at fit
    exact (undoOther file off bits nz fit we wb ptr).trans
      ((wall _ bits (by rw [pos]; omega) (.inl (by rw [pos]; omega)) (by rw [pos]; omega)).trans
        (undoOther h.call.file off bits nz fit we wb ptr).symm)
  have flags := congrArg (fun n : BitVec 32 => n &&& ~~~48) (keep 0 32 (by decide))
  have cleared := unbuffered (c:=vf) file
  have window (off : Nat) (lo : 4≤off) (fit : off+8≤232) := (restoreOther undo off 64 (by decide) fit lo).symm
  have read (off : Nat) (which : off=8 ∨ off=16) : field (unbuffer vf m) (stream vf) off 64=0 := by
    rcases which with rfl|rfl
    · exact (undoOther file 8 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans room.window.rpos
    · exact (undoOther file 16 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans room.window.rend
  have rd {a n} (r : Readable (unbuffer vf core.mem) a n) : Readable (unbuffer vf m) a n :=
    ⟨r.1,Accessible.of_space' view r.2⟩
  have wr {a n} (w : Writable code (unbuffer vf core.mem) a n) : Writable code (unbuffer vf m) a n :=
    ⟨w.1,Accessible.of_space' view w.2.1,fun x hx => Apart.of_space' view (w.2.2 x hx)⟩
  have zero := (window 40 (by decide) (by decide)).trans cleared.pos
  have empty := (window 56 (by decide) (by decide)).trans cleared.base
  refine ⟨⟨rep.nonnull,rd rep.readable,wr rep.writable,(keep 120 32 (by decide)).trans rep.descriptor,
    (keep 168 64 (by decide)).trans rep.getlnUnused,(keep 140 32 (by decide)).trans rep.lock,
    fun err => (keep 144 32 (by decide)).trans (rep.stderrLbf err),flags.trans rep.flags,?_,
    (window 88 (by decide) (by decide)).trans (cleared.buffer.trans buffer),
    (window 96 (by decide) (by decide)).trans cleared.size,rep.bufLow,rd rep.bufRead,wr rep.bufWrite,
    .inl ⟨read 8 (.inl rfl),read 16 (.inr rfl)⟩,
    .inl ⟨empty,zero,(window 32 (by decide) (by decide)).trans cleared.end_⟩,
    fun _ _ => zero.trans empty.symm,fun _ => (read 8 (.inl rfl)).trans (read 16 (.inr rfl)).symm⟩,buffer,error,?_⟩
  · exact ⟨(keep 24 64 (by decide)).trans rep.callbacks.1,(keep 80 64 (by decide)).trans rep.callbacks.2.1,
      (keep 64 64 (by decide)).trans rep.callbacks.2.2.1,(keep 72 64 (by decide)).trans rep.callbacks.2.2.2⟩
  · intro a bits limit_ off
    apply wall _ _ (Nat.le_trans limit_ (by decide)) (.inl (Nat.le_trans limit_ floor))
    change a.toNat+bits/8≤0x417020 ∨ 0x417020+232≤a.toNat at off
    omega


end ProvableZdr.Llama2c.ReadCheckpoint

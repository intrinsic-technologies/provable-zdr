import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds
import ProvableZdr.Llama2c.Musl.Stdio.ReadReply

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadReply
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
private theorem readLookup : image.func "__stdio_read" = some (Fn.__stdio_read.ir place___stdio_read) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__stdio_read.fn, place___stdio_read⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl

def link (scalar : Bool) : BitVec 64 := if scalar then 0x40efc7 else 0x40ef83

noncomputable abbrev fromKernel (scalar : Bool) (v : Regs) (m : KernelData) :=
  block (if scalar then 10 else 4) (if scalar then Fn.__stdio_read.b10 else Fn.__stdio_read.b4) v m

private noncomputable abbrev afterCall (scalar : Bool) (v : Regs) (m : KernelData) :=
  block (if scalar then 11 else 5) (if scalar then Fn.__stdio_read.b11 else Fn.__stdio_read.b5) v m

def spilled (scalar : Bool) (v : Regs) (m : KernelData) := memStore m (word v 4-8) (link scalar)

noncomputable def normalizerRanges (scalar : Bool) (v : Regs) (m : KernelData) : List Range :=
  [(word v 4-8,8),(word v 4-8-16,8),(word v 4-8-32,8),(Musl.errnoSlot (spilled scalar v m) (word v 53),4)]

structure NormalizerReady (scalar : Bool) (v : Regs) (m : KernelData) : Prop where
  read : Readable m (word v 4-8) 8
  write : Writable code m (word v 4-8) 8
  errno : Musl.ErrorResult (word v 0) → ∀ u : Regs, word u 4 = word v 4-8 → word u 53 = word v 53 →
    Musl.SyscallRetErrorOk image.code (u,spilled scalar v m)

/-- From either kernel continuation, the binary calls the same registered
normalizer and joins at the signed result test. Scalar read has one extra jump. -/
theorem normalize (scalar : Bool) (v : Regs) (m : KernelData) (ready : NormalizerReady scalar v m) :
    ∃ w dst, StepsLe image 18 (fromKernel scalar v m) (block 5 Fn.__stdio_read.b5 w dst) ∧
      CalleeSavedKept v w ∧ word w 4 = word v 4 ∧
      word w 0 = (if Musl.ErrorResult (word v 0) then -1 else word v 0) ∧
      KeptBytes m dst (normalizerRanges scalar v m) ∧
      (Musl.ErrorResult (word v 0) → (Musl.errnoSlot (spilled scalar v m) (word v 53)).toNat + 4 ≤ Memory.userLimit ∧
        memLoad dst (Musl.errnoSlot (spilled scalar v m) (word v 53)) 32 =
        (-(word v 0)).setWidth 32) ∧ (¬Musl.ErrorResult (word v 0) → dst = spilled scalar v m) := by
  have site : ∃ u, (fromKernel scalar v m).blockStep image = .ofOption
      (Thread.enterFn image "__syscall_ret" u (spilled scalar v m)
        [.call "__stdio_read" (if scalar then 11 else 5) (some ⟨64,link scalar⟩)]) ∧
      word u 7 = word v 0 ∧ word u 4 = word v 4-8 ∧ word u 53 = word v 53 ∧ CalleeSavedKept v u := by
    cases scalar <;> rw [Thread.blockStep_enter readLookup] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [Fn.__stdio_read.b4_eval]; dsimp only; erw [ite_eq_left ready.write]
      exact ⟨_,rfl,rfl,rfl,rfl,CalleeSavedKept.refl _⟩
    · rw [Fn.__stdio_read.b10_eval]; dsimp only; erw [ite_eq_left ready.write]
      exact ⟨_,rfl,rfl,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨u,site,raw,sp,fs,keep⟩ := site
  let inner : Call := ⟨u,spilled scalar v m⟩
  have frame := KeptBytes.store m (word v 4-8) (link scalar)
  have tag : inner.ret = link scalar := by
    change memLoad (spilled scalar v m) (word u 4) 64 = _
    rw [sp]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ ready.write
  have pre : (Musl.syscallRetSpec image.code).pre (u,spilled scalar v m) u (spilled scalar v m) := by
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · change Readable _ (word u 4) 8; rw [sp]; exact frame.readable ready.read
    · change inner.ret.toNat < _; rw [tag]; cases scalar <;> decide
    · intro h; exact ready.errno (raw ▸ h) u sp fs
  obtain ⟨o,post,resume⟩ := StepsLe.call syscallRet_within readLookup site pre
  obtain ⟨ret,value,kept,err,good⟩ := syscallRet_post inner post
  have accept : Frame.accepts (some ⟨64,link scalar⟩) o.tag = true := by rw [ret.1,tag]; cases scalar <;> rfl
  have entered : Thread.enter image "__stdio_read" (if scalar then 11 else 5) o.values o.store [] =
      some (afterCall scalar o.values o.store) := by
    cases scalar <;> simp [Thread.enter_of_func readLookup,Fn.__stdio_read.ir]
  have called : StepsLe image 17 (fromKernel scalar v m) (afterCall scalar o.values o.store) := by
    apply (resume _ accept entered).mono
    cases scalar
    · change max 1 (Fn.__stdio_read.counts 4).length + 15 ≤ 17; decide
    · change max 1 (Fn.__stdio_read.counts 10).length + 15 ≤ 17; decide
  have common : ∃ w, StepsLe image 18 (fromKernel scalar v m) (block 5 Fn.__stdio_read.b5 w o.store) ∧
      CalleeSavedKept o.values w ∧ word w 0 = word o.values 0 ∧ word w 4 = word o.values 4 := by
    cases scalar
    · exact ⟨o.values,called.mono (by decide),CalleeSavedKept.refl _,rfl,rfl⟩
    · have jump : ∃ w, (block 11 Fn.__stdio_read.b11 o.values o.store).blockStep image =
          .next (block 5 Fn.__stdio_read.b5 w o.store) ∧
          CalleeSavedKept o.values w ∧ word w 0 = word o.values 0 ∧ word w 4 = word o.values 4 := by
        rw [Thread.blockStep_enter readLookup,Fn.__stdio_read.b11_eval]
        simp only [Thread.transfer_jump_local,Thread.enter_of_func readLookup,Fn.__stdio_read.ir,Table.reduceGet?,
          Option.map_some,Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,CalleeSavedKept.refl _,rfl,rfl⟩
      obtain ⟨w,jump,k,ax,rsp⟩ := jump
      exact ⟨w,called.trans (StepsLe.blockAt readLookup jump (by decide : max 1 (Fn.__stdio_read.counts 11).length ≤ 1)),k,ax,rsp⟩
  obtain ⟨w,path,k,ax,rsp⟩ := common
  have footprint := frame.trans kept
  have ranges : [(word v 4-8,8)] ++ errnoWrites inner = normalizerRanges scalar v m := by
    change _ ++ [(word u 4-16,8),(word u 4-32,8),(Musl.errnoSlot _ (word u 53),4)] = _
    rw [sp,fs]; rfl
  refine ⟨w,o.store,path,(keep.trans ret.2.2).trans k,?_,?_,ranges ▸ footprint,?_,?_⟩
  · rw [rsp,ret.2.1]; change word u 4+8 = _; rw [sp]; bv_omega
  · rw [ax,value]; change (if Musl.ErrorResult (word u 7) then -1 else word u 7) = _; rw [raw]
  · intro bad
    have low := (ready.errno bad u sp fs).slot.1
    change (Musl.errnoSlot (spilled scalar v m) (word u 53)).toNat + 4 ≤ _ at low
    rw [fs] at low
    exact ⟨low,by rw [←fs,←raw]; exact err (raw ▸ bad)⟩
  · intro ok; exact good (raw ▸ ok)


noncomputable def activeRanges (scalar : Bool) (v : Regs) (m : KernelData) : List Range :=
  if Musl.ErrorResult (word v 0) then normalizerRanges scalar v m else [(word v 4-8,8)]

/-- A raw zero or Linux errno from either read site normalizes, updates FILE.flags
and returns zero bytes to the caller. The successful EOF path needs only one
scratch word and has no TLS access. -/
theorem nonpositive_reply (c : Call) (scalar : Bool) (v : Regs) (m : KernelData)
    (raw : word v 0 = 0 ∨ Musl.ErrorResult (word v 0))
    (ready : NormalizerReady scalar v m) (reg : Saved c v) (room : FrameReady c m)
    (write : Writable code m (word c.args 7) 4)
    (slots : ∀ i ∈ ([0,8,16,24] : List Nat), ∀ r ∈ activeRanges scalar v m,
      Apart m (c.rsp-BitVec.ofNat 64 i) 8 r.1 r.2)
    (flags : ∀ r ∈ activeRanges scalar v m, Apart m (word c.args 7) 4 r.1 r.2) :
    ∃ o, ExecWithin image 32 (fromKernel scalar v m) o ∧ c.Returns o ∧ word o.values 0 = 0 ∧
      memLoad o.store (word c.args 7) 32 = newFlags m (word c.args 7) (decide (Musl.ErrorResult (word v 0))) ∧
      KeptBytes m o.store (activeRanges scalar v m ++ [(word c.args 7,4)]) ∧
      (Musl.ErrorResult (word v 0) → memLoad o.store (Musl.errnoSlot (spilled scalar v m) (word v 53)) 32 =
        (-(word v 0)).setWidth 32) ∧
      (word v 0 = 0 → o.store = memStore (spilled scalar v m) (word c.args 7) (newFlags m (word c.args 7) false)) := by
  obtain ⟨w,dst,path,keep,sp,result,allWrites,errno,ok⟩ := normalize scalar v m ready
  have footprint : KeptBytes m dst (activeRanges scalar v m) := by
    by_cases err : Musl.ErrorResult (word v 0)
    · simpa only [activeRanges,ite_eq_left err] using allWrites
    · rw [activeRanges,ite_eq_right err,ok err]
      exact KeptBytes.store _ _ _
  let err := decide (Musl.ErrorResult (word v 0))
  have normalized : word w 0 = if err then -1 else 0 := by
    unfold err; rw [result]
    rcases raw with z|e
    · rw [z]; decide
    · simp [e]
  obtain ⟨bx,_,_,r13,r14,r15,ctrl⟩ := keep
  have saved : Saved c w := ⟨sp.trans reg.sp,bx.trans reg.file,r13.trans reg.r13,r14.trans reg.r14,
    r15.trans reg.r15,ctrl.trans reg.controls⟩
  have same : newFlags dst (word c.args 7) err = newFlags m (word c.args 7) err := by
    unfold newFlags
    rw [footprint.load (n := 32) write.1 flags]
  obtain ⟨o,done_,ret,n,exactStore,mark⟩ := zero_or_error c w dst err normalized saved (room.kept footprint slots) (footprint.writable write)
  refine ⟨o,path.exec done_,ret,n,mark.trans same,?_,?_,?_⟩
  · rw [exactStore]; exact footprint.trans (KeptBytes.store _ _ _)
  · intro bad
    obtain ⟨low,val⟩ := errno bad
    let slot := Musl.errnoSlot (spilled scalar v m) (word v 53)
    have apart := flags (slot,4) (by simp [activeRanges,bad,normalizerRanges,slot])
    rw [exactStore,memLoad_memStore_apart_kernel dst _ low (Apart.of_space' footprint.space apart.symm)]
    exact val
  · intro z
    have fresh : ¬Musl.ErrorResult (word v 0) := by rw [z]; decide
    have flag : err = false := by simp [err,fresh]
    rw [exactStore,same,ok fresh,flag]

end ProvableZdr.Llama2c.Musl.Stdio.ReadReply

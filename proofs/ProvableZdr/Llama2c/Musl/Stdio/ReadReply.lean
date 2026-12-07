import ProvableZdr.Llama2c.Img.Evals427
import ProvableZdr.Llama2c.Img.Evals428
import ProvableZdr.Llama2c.Musl.Stdio.FileAccess

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadReply
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
private theorem lookup : image.func "__stdio_read" = some (Fn.__stdio_read.ir place___stdio_read) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__stdio_read.fn, place___stdio_read⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl

noncomputable abbrev block (b : Nat) (f : Placement → Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"__stdio_read",b,0,⟨v,f place___stdio_read,m⟩,[]⟩

def newFlags (m : KernelData) (p : BitVec 64) (err : Bool) := memLoad m p 32 ||| (if err then 32 else 16)

structure Saved (c : Call) (v : Regs) : Prop where
  sp : word v 4 = c.rsp-56
  file : word v 3 = word c.args 7
  r13 : word v 13 = word c.args 13
  r14 : word v 14 = word c.args 14
  r15 : word v 15 = word c.args 15
  controls : savedControls v = savedControls c.args

theorem Saved.keep {c v w} (k : Keep v w) (ready : Saved c v) : Saved c w := by
  obtain ⟨rbx,sp,_,_,r13,r14,r15,ctrl⟩ := k
  exact ⟨(congrArg (Value.get 64) sp).trans ready.sp, (congrArg (Value.get 64) rbx).trans ready.file,
    (congrArg (Value.get 64) r13).trans ready.r13,(congrArg (Value.get 64) r14).trans ready.r14,
    (congrArg (Value.get 64) r15).trans ready.r15,ctrl.trans ready.controls⟩

/-- The four words read by the epilogue after syscall normalization. Only
these words and FILE.flags need to be separated. -/
structure FrameReady (c : Call) (m : KernelData) : Prop where
  read : ∀ i ∈ ([0,8,16,24] : List Nat), Readable m (c.rsp-BitVec.ofNat 64 i) 8
  apart : ∀ i ∈ ([0,8,16,24] : List Nat), Apart m (c.rsp-BitVec.ofNat 64 i) 8 (word c.args 7) 4
  rbx : memLoad m (c.rsp-24) 64 = word c.args 3
  rbp : memLoad m (c.rsp-16) 64 = word c.args 5
  r12 : memLoad m (c.rsp-8) 64 = word c.args 12
  target : memLoad m c.rsp 64 = c.ret
  low : c.ret.toNat < Memory.userLimit

theorem FrameReady.kept {c m dst ranges} (room : FrameReady c m) (kept : KeptBytes m dst ranges)
    (separate : ∀ i ∈ ([0,8,16,24] : List Nat), ∀ r ∈ ranges,
      Apart m (c.rsp-BitVec.ofNat 64 i) 8 r.1 r.2) : FrameReady c dst := by
  have saved (i : Nat) (hi : i ∈ [0,8,16,24]) := kept.load (n := 64) (room.read i hi).1 (separate i hi)
  refine ⟨fun i hi => kept.readable (room.read i hi),fun i hi => Apart.of_space' kept.space (room.apart i hi),
    (saved 24 (by decide)).trans room.rbx,(saved 16 (by decide)).trans room.rbp,(saved 8 (by decide)).trans room.r12,
    ?_,room.low⟩
  exact (by simpa using saved 0 (by decide) : memLoad dst c.rsp 64 = memLoad m c.rsp 64).trans room.target

private theorem offsets (p : BitVec 64) :
    p-56+32 = p-24 ∧ p-56+40 = p-16 ∧ p-56+48 = p-8 ∧ p-56+56 = p ∧ p-56+64 = p+8 :=
  ⟨by bv_omega,by bv_omega,by bv_omega,by bv_omega,by bv_omega⟩

theorem epilogue (c : Call) (v : Regs) (m : KernelData) (reg : Saved c v) (room : FrameReady c m) :
    ∃ o, ExecWithin image 6 (block 13 Fn.__stdio_read.b13 v m) o ∧ c.Returns o ∧
      word o.values 0 = word v 2 ∧ o.store = m := by
  have sp : Value.get 64 v[4] = c.rsp-56 := reg.sp
  have rd : Readable m c.rsp 8 := by simpa using room.read 0 (by decide)
  obtain ⟨a,b,d,e,f⟩ := offsets c.rsp
  have finish : ∃ o, (block 13 Fn.__stdio_read.b13 v m).blockStep image = .done o ∧ c.Returns o ∧
      word o.values 0 = word v 2 ∧ o.store = m := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_read.b13_eval]
    simp only [sp,a,b,d,e,f]
    erw [ite_eq_left (room.read 24 (by decide)),ite_eq_left (room.read 16 (by decide)),ite_eq_left (room.read 8 (by decide))]
    rw [room.target]
    simp only [rd,room.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,rfl,room.rbx,room.rbp,room.r12,reg.r13,reg.r14,reg.r15,reg.controls⟩,rfl,rfl⟩
  obtain ⟨o,fin,post,result,mem⟩ := finish
  exact ⟨o,ExecWithin.doneAt lookup fin (by decide : (Fn.__stdio_read.counts 13).length ≤ 6),post,result,mem⟩

/-- After normalization, zero sets F_EOF and −1 sets F_ERR. Both paths return
zero bytes. They share a bounded binary epilogue and preserve every other FILE field. -/
theorem zero_or_error (c : Call) (v : Regs) (m : KernelData) (err : Bool)
    (reply : word v 0 = if err then -1 else 0) (reg : Saved c v) (room : FrameReady c m)
    (write : Writable code m (word c.args 7) 4) :
    ∃ o, ExecWithin image 14 (block 5 Fn.__stdio_read.b5 v m) o ∧ c.Returns o ∧ word o.values 0 = 0 ∧
      o.store = memStore m (word c.args 7) (newFlags m (word c.args 7) err) ∧
      memLoad o.store (word c.args 7) 32 = newFlags m (word c.args 7) err := by
  have go : ∃ u, (block 5 Fn.__stdio_read.b5 v m).blockStep image = .next (block 12 Fn.__stdio_read.b12 u m) ∧
      Keep v u ∧ word u 0 = word v 0 := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_read.b5_eval]
    cases err <;> unfold word at reply <;> simp only [reply] <;>
      change ∃ u, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _ <;>
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_read.ir,
        Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;>
      exact ⟨_,rfl,Keep.refl _,rfl⟩
  obtain ⟨u,step,keep,rc⟩ := go
  let p := word c.args 7
  let updated := memStore m p (newFlags m p err)
  have ru := reg.keep keep
  have rc' := rc.trans reply
  have flag : ∃ w, (block 12 Fn.__stdio_read.b12 u m).blockStep image =
      .next (block 13 Fn.__stdio_read.b13 w updated) ∧ Keep u w ∧ word w 2 = 0 := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_read.b12_eval]
    dsimp only
    have ptr : Value.get 64 u[3] = p := ru.file
    rw [ptr, image_code]
    erw [ite_eq_left write]
    unfold word at rc'
    rw [rc']
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_read.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    cases err <;> exact ⟨_,rfl,Keep.refl _,rfl⟩
  obtain ⟨w,mark,kept,zero⟩ := flag
  have rw_ := ru.keep kept
  have frame : KeptBytes m updated [(p,4)] := KeptBytes.store _ _ _
  have afterFlags := room.kept frame (fun i hi => by simpa using room.apart i hi)
  obtain ⟨o,last,ret,count,mem⟩ := epilogue c w updated rw_ afterFlags
  exact ⟨o,((StepsLe.blockAt lookup step (by decide : max 1 (Fn.__stdio_read.counts 5).length ≤ 2)).trans
    (StepsLe.blockAt lookup mark (by decide : max 1 (Fn.__stdio_read.counts 12).length ≤ 6))).exec last,
    ret,count.trans zero,mem,by rw [mem]; exact memLoad_memStore_kernel code m p (by decide) (by decide) _ write⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadReply

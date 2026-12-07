import ProvableZdr.Llama2c.Musl.Stdio.FreadPartial
import ProvableZdr.Llama2c.Musl.Stdio.Toread
import ProvableZdr.Llama2c.Musl.Stdio.Direction
import ProvableZdr.Llama2c.Musl.Stdio.WriteResumeFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev childSlot (c : Call) := c.rsp-80
abbrev modePC : Ptr := 0x4089ae
abbrev dataPC : Ptr := 0x4089be
abbrev modeWrites (c : Call) : List Range := [(childSlot c,8),(childSlot c-8,8),(fp c,232)]

structure ModeRoom (c : Call) (m : KernelData) : Prop where
  file : FileAccess m (fp c)
  linkRead : Readable m (childSlot c) 8
  linkWrite : Writable code m (childSlot c) 8
  saveRead : Readable m (childSlot c-8) 8
  saveWrite : Writable code m (childSlot c-8) 8
  apart : Apart m (childSlot c) 8 (childSlot c-8) 8
  linkFile : Apart m (childSlot c) 8 (fp c) 232
  saveFile : Apart m (childSlot c-8) 8 (fp c) 232

private def readSpec : FnSpec KernelData where
  Ctx := Call
  pre := Toread.spec.pre
  post c o := Toread.spec.post c o ∧ o.values[22]=c.args[22]

private theorem readWithin : SatisfiesWithin image "__toread" readSpec (fun _ => 26) := by
  intro c v m pre
  obtain ⟨t,o,start,path,post⟩ := Toread.within c v m pre
  have args := pre.1.1
  refine ⟨t,o,start,path,post,?_⟩
  unfold Thread.enterFn at start
  split at start
  · contradiction
  · exact (Direction.within (by decide) start path).trans (congrArg (fun (a : Regs) => a[22]) args)

structure ModeResult (c : Call) (m : KernelData) (o : CFG.Output Value KernelData Reg.count) : Prop where
  call : ∃ inner : Call, inner.mem=memStore m (childSlot c) modePC ∧ inner.rsp=childSlot c ∧
    word inner.args 7=fp c ∧ Toread.Room inner (fp c) ∧ Toread.spec.post inner o
  frame : KeptBytes m o.store (modeWrites c)
  value : word o.values 0=Toread.eofResult (memLoad m (fp c) 32)

/-- The branch on residual byte count calls the real input-mode helper and
returns through the guarded address at 0x4089ae. The resulting flags test
distinguishes a live regular file from sticky EOF. -/
theorem readMode {c n v m} (r : Loop c v n) (more : n.toNat < (size c).toNat) (g : ModeRoom c m)
    (empty : field m (fp c) 40 64=field m (fp c) 56 64) (allowed : (memLoad m (fp c) 32).setWidth 8 &&& 4=0)
    (s : List (Frame KernelData)) :
    ∃ o, StepsLe image 31 (block 10 Fn.fread.b10 v m s) (block 12 Fn.fread.b12 o.values o.store s) ∧
      Loop c o.values n ∧ ModeResult c m o := by
  have nz : Value.get 64 v[3] ≠ 0 := by change word v 3 ≠ 0; rw [r.remaining]; bv_omega
  have branch : ∃ w, (block 10 Fn.fread.b10 v m s).blockStep image = .next (block 11 Fn.fread.b11 w m s) ∧ Loop c w n := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b10_eval]
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_eq_false_iff_ne.mpr nz]
    exact ⟨_,rfl,⟨r.file,r.sp,r.dest,r.remaining,r.items,r.width,r.total,r.df,r.ctrl⟩⟩
  obtain ⟨w,step,loop⟩ := branch
  let saved := memStore m (childSlot c) modePC
  have fr : KeptBytes m saved [(childSlot c,8)] := KeptBytes.store _ _ _
  have called : ∃ args, (block 11 Fn.fread.b11 w m s).blockStep image =
      .ofOption (Thread.enterFn image "__toread" args saved (.call "fread" 12 (some ⟨64,modePC⟩)::s)) ∧
      word args 4=childSlot c ∧ word args 7=fp c ∧ CalleeSavedKept w args ∧ args[22]=w[22] := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b11_eval]
    have sp : Value.get 64 w[4]-8=childSlot c := by change word w 4-8=_; rw [loop.sp]; unfold childSlot; bv_omega
    dsimp only
    rw [sp,image_code,ite_eq_left g.linkWrite]
    exact ⟨_,rfl,rfl,loop.file,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨args,called,sp,ptr,keep,df⟩ := called
  let inner : Call := ⟨args,saved⟩
  have slot : inner.rsp=childSlot c := sp
  have guard : inner.ret=modePC := by
    change memLoad saved inner.rsp 64=_; rw [slot]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ g.linkWrite
  have room : Toread.Room inner (fp c) := by
    refine ⟨WriteRequest.fileAccessOfSpace g.file fr.space,?_,?_,?_,?_,?_⟩ <;> rw [slot]
    · exact fr.readable g.saveRead
    · exact fr.writable g.saveWrite
    · exact Apart.of_space' fr.space g.apart
    · exact Apart.of_space' fr.space g.linkFile
    · exact Apart.of_space' fr.space g.saveFile
  have same (off bits : Nat) (low : 0<bits/8) (bound : off+bits/8 ≤ 232) :
      field saved (fp c) off bits=field m (fp c) off bits := by
    apply fr.load (g.file.readAt off _ bound low).1
    intro r hr; obtain rfl := List.mem_singleton.mp hr; exact (g.file.apartFrame g.linkFile off _ bound low).symm
  have flags : memLoad saved (fp c) 32=memLoad m (fp c) 32 := by simpa [field] using same 0 32 (by decide) (by decide)
  have pre : readSpec.pre inner args saved := by
    refine ⟨⟨rfl,rfl⟩,⟨slot ▸ fr.readable g.linkRead,guard ▸ (by decide : modePC.toNat < Memory.userLimit)⟩,?_,?_,?_⟩
    · rw [ptr]; exact room
    · rw [ptr,same 40 64 (by decide) (by decide),same 56 64 (by decide) (by decide)]; exact empty
    · rw [ptr,flags]; exact allowed
  obtain ⟨o,⟨post,direction⟩,resume⟩ := StepsLe.call readWithin lookup called pre
  have ⟨abi,_,rc,stores⟩ := post
  have accept : Frame.accepts (some ⟨64,modePC⟩) o.tag=true := by rw [abi.1,guard]; rfl
  have returned : Thread.enter image "fread" 12 o.values o.store s=some (block 12 Fn.fread.b12 o.values o.store s) := by
    rw [Thread.enter_of_func lookup]; rfl
  have toCall := StepsLe.blockAt lookup step (by decide : max 1 (Fn.fread.counts 10).length ≤ 2)
  have path := toCall.trans (resume _ accept returned)
  have finalSp : word o.values 4=word w 4 := by rw [abi.2.1,slot,loop.sp]; unfold childSlot; bv_omega
  refine ⟨o,path.mono (by change 2+(max 1 (Fn.fread.counts 11).length+(26+1))≤31; decide),loop.keep (keep.trans abi.2.2) finalSp (direction.trans df),?_,?_,?_⟩
  · exact ⟨inner,rfl,slot,ptr,room,post⟩
  · change KeptBytes saved o.store [(inner.rsp-8,8),(word args 7,232)] at stores
    rw [slot,ptr] at stores; exact fr.trans stores
  · change word o.values 0=Toread.eofResult (memLoad saved (word args 7) 32) at rc
    rwa [ptr,flags] at rc

end ProvableZdr.Llama2c.Musl.Stdio.Fread

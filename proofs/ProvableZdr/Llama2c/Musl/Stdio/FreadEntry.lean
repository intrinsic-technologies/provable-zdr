import ProvableZdr.Llama2c.Musl.Stdio.FreadArgs
import ProvableZdr.Llama2c.Img.Evals237
import ProvableZdr.Llama2c.Img.Evals238
import ProvableZdr.Llama2c.Img.Evals239
import ProvableZdr.Llama2c.Musl.Stdio.FgetsFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "fread" = some (Fn.fread.ir place_fread) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fread.fn,place_fread⟩)
    (i:=entries.findIdx (fun e => e.fn.name == "fread")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"fread",i,0,⟨v,body place_fread,m⟩,s⟩

abbrev Slot := Fgets.Slot
abbrev flag (c : Call) := c.rsp-68
abbrev prepared (c : Call) := memStore (Fgets.pushed c) (flag c) (0 : BitVec 32)
def prepWrites (c : Call) : List Range := ranges c (Fgets.spills c) ++ [(flag c,4)]

structure Entry (c : Call) : Prop where
  file : FileAccess c.mem (fp c)
  lock : field c.mem (fp c) 140 32 = -1
  room : Room 10 c
  separate : ∀ i : Slot, Apart c.mem (slot c i) 8 (fp c) fileBytes
  flagWrite : Writable code c.mem (flag c) 4
  flagApart : Apart c.mem (flag c) 4 (fp c) fileBytes
  one : word c.args 2 = 1
  positive : size c ≠ 0

theorem prepFrame (c : Call) : KeptBytes c.mem (prepared c) (prepWrites c) :=
  (Fgets.pushed_frame c).trans (KeptBytes.store ..)

theorem pushedField {c} (e : Entry c) (off bits) (lo : 0<bits/8) (hi : off+bits/8 ≤ fileBytes) :
    field (Fgets.pushed c) (fp c) off bits = field c.mem (fp c) off bits := by
  apply (Fgets.pushed_frame c).load (n:=bits) (e.file.readAt off _ hi lo).1
  intro w hw; obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hw
  exact (e.file.apartFrame (e.separate pair.1) off _ hi lo).symm

theorem prepField {c} (e : Entry c) (off bits) (lo : 0<bits/8) (hi : off+bits/8 ≤ fileBytes) :
    field (prepared c) (fp c) off bits = field c.mem (fp c) off bits := by
  have p := Fgets.pushed_frame c
  have mark := KeptBytes.store (Fgets.pushed c) (flag c) (0 : BitVec 32)
  apply (mark.load (n:=bits) (e.file.readAt off _ hi lo).1 ?_).trans (pushedField e off bits lo hi)
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  exact Apart.of_space' p.space (e.file.apartFrame e.flagApart off _ hi lo).symm

structure Registers (c : Call) (v : Regs) : Prop where
  file : word v 5 = fp c
  sp : word v 4 = c.rsp-72
  dest : word v 12 = dst c
  items : word v 13 = 1
  width : word v 14 = size c
  total : word v 15 = size c
  df : v[22] = c.args[22]
  ctrl : savedControls v = savedControls c.args

/-- The actual calls in read_checkpoint and build_tokenizer request one
item. For nonzero size fread remembers that count, skips the FILE lock and
prepares the register state used by both buffered and refill reads. -/
theorem enter (c : Call) (e : Entry c) (s : List (Frame KernelData)) :
    ∃ t v, Thread.enterFn image "fread" c.args c.mem s = some t ∧
      StepsLe image 23 t (block 2 Fn.fread.b2 v (prepared c) s) ∧ Registers c v := by
  have start : Thread.enterFn image "fread" c.args c.mem s = some (block 0 Fn.fread.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  let k := save c ((Fgets.spills c).take 4) c.mem
  have run₀ : ∃ v, (block 0 Fn.fread.b0 c.args c.mem s).blockStep image = .next (block 1 Fn.fread.b1 v k s) ∧
      word v 4 = c.rsp-32 ∧ word v 1 = fp c ∧ word v 5 = word c.args 5 ∧ word v 3 = word c.args 3 ∧
      word v 6 = size c ∧ word v 12 = dst c ∧ word v 13 = 1 ∧ word v 14 = size c ∧ word v 15 = size c ∧
      v[22] = c.args[22] ∧ savedControls v = savedControls c.args := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    have wr (i : Slot) (h : i ≠ 0) := e.room.write i h
    erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),ite_eq_left (wr 4 (by decide))]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,e.one,rfl,?_,rfl,rfl⟩
    change size c*word c.args 2=size c; rw [e.one]; exact BitVec.mul_one _
  obtain ⟨v,run₀,sp,file,bp,bx,si,v12,v13,v14,v15,df,ctrl⟩ := run₀
  have sp5 : Value.get 64 v[4]-8 = slot c (5 : Slot) := by change word v 4-8=_; rw [sp]; unfold slot; dsimp; bv_omega
  have sp6 : Value.get 64 v[4]-16 = slot c (6 : Slot) := by change word v 4-16=_; rw [sp]; unfold slot; dsimp; bv_omega
  have flagAt : Value.get 64 v[4]-36 = flag c := by change word v 4-36=_; rw [sp]; unfold flag; bv_omega
  have stackAt : Value.get 64 v[4]-40 = c.rsp-72 := by change word v 4-40=_; rw [sp]; bv_omega
  have kf := save_kept c ((Fgets.spills c).take 4) c.mem
  have ws := kf.writable (e.room.write 5 (by decide))
  have wx := kf.writable (e.room.write 6 (by decide))
  have wr := (Fgets.pushed_frame c).writable e.flagWrite
  have rd := (Fgets.pushed_frame c).readable (e.file.readAt 140 4 (by decide) (by decide))
  have lk := (pushedField e 140 32 (by decide) (by decide)).trans e.lock
  have run₁ : ∃ w, (block 1 Fn.fread.b1 v k s).blockStep image = .next (block 2 Fn.fread.b2 w (prepared c) s) ∧ Registers c w := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b1_eval]
    change Value.get 64 v[1] = fp c at file
    change Value.get 64 v[5] = _ at bp; change Value.get 64 v[3] = _ at bx
    dsimp only
    rw [sp5,sp6,flagAt,stackAt,file,bp,bx,image_code,ite_eq_left ws]
    erw [ite_eq_left ((KeptBytes.store ..).writable wx)]
    erw [ite_eq_left rd,ite_eq_left wr]
    change memLoad (Fgets.pushed c) (fp c+140) 32 = -1 at lk
    erw [lk]
    have si' : Value.get 64 v[6] ≠ 0 := by change word v 6 ≠ 0; rw [si]; exact e.positive
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,ite_eq_right si']
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,rfl,v12,v13,v14,v15,df,ctrl⟩⟩
  obtain ⟨w,run₁,regs⟩ := run₁
  exact ⟨_,w,start,((StepsLe.blockAt lookup run₀ (by decide : max 1 (Fn.fread.counts 0).length ≤ 11)).trans
    (StepsLe.blockAt lookup run₁ (by decide : max 1 (Fn.fread.counts 1).length ≤ 12))),regs⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fread

import ProvableZdr.Llama2c.Img.Evals246
import ProvableZdr.Llama2c.Img.Evals247
import ProvableZdr.Llama2c.Musl.Stdio.FgetsFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "fwrite"=some (Fn.fwrite.ir place_fwrite) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fwrite.fn,place_fwrite⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="fwrite")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"fwrite",i,0,⟨v,body place_fwrite,m⟩,s⟩

abbrev width (c : Call) := word c.args 6
abbrev src (c : Call) := word c.args 7
abbrev fp (c : Call) := word c.args 1
abbrev total (c : Call) := width c*word c.args 2
abbrev items (c : Call) : Ptr := if width c=0 then 0 else word c.args 2
abbrev linkPC : Ptr := 0x408d19
abbrev linkSlot (c : Call) := slot c (8 : Fgets.Slot)
abbrev saved (c : Call) := memStore (Fgets.pushed c) (linkSlot c) linkPC
abbrev frames (s : List (Frame KernelData)) := Frame.call "fwrite" 3 (some ⟨64,linkPC⟩)::s

structure Entry (c : Call) : Prop where
  file : FileAccess c.mem (fp c)
  unlocked : field c.mem (fp c) 140 32= -1
  room : Room 10 c
  apart : ∀ i : Fgets.Slot, Apart c.mem (slot c i) 8 (fp c) fileBytes

structure Child (c inner : Call) : Prop where
  file : word inner.args 2=fp c
  source : word inner.args 7=src c
  count : word inner.args 6=total c
  sp : inner.rsp=linkSlot c
  saveItems : word inner.args 3=items c
  saveWidth : word inner.args 5=width c
  saveTotal : word inner.args 14=total c
  ctrl : savedControls inner.args=savedControls c.args
  df : inner.args[22]=c.args[22]
  mem : inner.mem=saved c

/-- The unlocked public fwrite entry passes the actual product, source
and FILE to __fwritex and saves the item size and count for its return. -/
theorem enter (c : Call) (e : Entry c) (s : List (Frame KernelData)) :
    ∃ t inner, Thread.enterFn image "fwrite" c.args c.mem s=some t ∧ Child c inner ∧
      ∀ u, Thread.enterFn image "__fwritex" inner.args inner.mem (frames s)=some u → StepsLe image 22 t u := by
  have start : Thread.enterFn image "fwrite" c.args c.mem s=some (block 0 Fn.fwrite.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  let k := save c ((Fgets.spills c).take 5) c.mem
  have first : ∃ v, (block 0 Fn.fwrite.b0 c.args c.mem s).blockStep image = .next (block 1 Fn.fwrite.b1 v k s) ∧
      word v 4=c.rsp-40 ∧ word v 1=fp c ∧ word v 2=word c.args 2 ∧ word v 3=word c.args 3 ∧ word v 6=width c ∧
      word v 7=src c ∧ word v 14=total c ∧ word v 0=0 ∧ v[22]=c.args[22] ∧ savedControls v=savedControls c.args := by
    rw [Thread.blockStep_enter lookup,Fn.fwrite.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    have wr (i : Fgets.Slot) (h : i≠0) := e.room.write i h
    erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),
      ite_eq_left (wr 4 (by decide)),ite_eq_left (wr 5 (by decide))]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fwrite.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v,first,sp,file,rdx,bx,si,source,product,zero,df,ctrl⟩ := first
  have sf : Value.get 64 v[4]-8=slot c (6 : Fgets.Slot) := by change word v 4-8=_; rw [sp]; unfold slot; dsimp; bv_omega
  have pushed : memStore k (slot c (6 : Fgets.Slot)) (word v 3)=Fgets.pushed c := by rw [bx]; rfl
  have fr := Fgets.pushed_frame c
  have lock := fr.load (n:=32) (e.file.readAt 140 4 (by decide) (by decide)).1 (by
    intro w hw; obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hw
    exact (e.file.apartFrame (e.apart pair.1) 140 4 (by decide) (by decide)).symm)
  have lk := lock.trans e.unlocked
  have next : ∃ w, (block 1 Fn.fwrite.b1 v k s).blockStep image = .next (block 2 Fn.fwrite.b2 w (Fgets.pushed c) s) ∧
      word w 4=c.rsp-56 ∧ word w 1=fp c ∧ word w 3=items c ∧ word w 5=width c ∧ word w 7=src c ∧
      word w 14=total c ∧ w[22]=c.args[22] ∧ savedControls w=savedControls c.args := by
    rw [Thread.blockStep_enter lookup,Fn.fwrite.b1_eval]
    have pk := (save_kept c ((Fgets.spills c).take 5) c.mem).writable (e.room.write 6 (by decide))
    change memLoad (Fgets.pushed c) (fp c+140) 32= -1 at lk
    have rd := fr.readable (e.file.readAt 140 4 (by decide) (by decide))
    change Readable (Fgets.pushed c) (fp c+140) 4 at rd
    change Value.get 64 v[3]=_ at bx
    change Value.get 64 v[1]=_ at file
    change memStore k (slot c (6 : Fgets.Slot)) (Value.get 64 v[3])=_ at pushed
    dsimp only
    rw [sf,pushed,file,image_code,ite_eq_left pk,ite_eq_left rd,lk]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fwrite.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,?_,file,?_,si,source,product,df,ctrl⟩
    · change word v 4-16=c.rsp-56; rw [sp]; bv_omega
    · change (if _ then word v 2 else word v 0)=items c
      simp only [BitVec.and_self,Refine.testFlags_ZF]
      rw [rdx,zero]; change (if !((word v 6)==0) then _ else _)=_
      rw [si]; by_cases h : width c=0 <;> simp [h,items]
  obtain ⟨w,next,sp,file,count,size,source,product,df,ctrl⟩ := next
  have link : Value.get 64 w[4]-8=linkSlot c := by change word w 4-8=_; rw [sp]; unfold linkSlot slot; dsimp; bv_omega
  have transfer : ∃ args, (block 2 Fn.fwrite.b2 w (Fgets.pushed c) s).blockStep image =
      .ofOption (Thread.enterFn image "__fwritex" args (saved c) (frames s)) ∧ Child c ⟨args,saved c⟩ := by
    rw [Thread.blockStep_enter lookup,Fn.fwrite.b2_eval,link,image_code,ite_eq_left (fr.writable (e.room.write 8 (by decide)))]
    exact ⟨_,rfl,file,source,product,rfl,count,size,product,ctrl,df,rfl⟩
  obtain ⟨args,step,child⟩ := transfer
  refine ⟨_,_,start,child,?_⟩; intro u enters
  rw [enters] at step
  exact ((StepsLe.blockAt lookup first (by decide : max 1 (Fn.fwrite.counts 0).length≤10)).trans
    ((StepsLe.blockAt lookup next (by decide : max 1 (Fn.fwrite.counts 1).length≤9)).trans
    (StepsLe.blockAt lookup step (by decide : max 1 (Fn.fwrite.counts 2).length≤3)))).mono (by decide)

end ProvableZdr.Llama2c.Musl.Stdio.Fwrite

import ProvableZdr.Mallocng.Public.Handoff
import ProvableZdr.Llama2c.Img.Evals200

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs Range word NumDisjoint KeptBytes StepsLe savedControls)
open ProvableZdr.Llama2c.StackWords (slot)

private abbrev pc : BitVec 64 := 0x407995

/-- Pushing the unlock return tag changes one word below the six saved registers. -/
private theorem push_frame {c H v m sc} (hp : HeapPre c c.call.args c.call.mem)
    (h : Slot19State c v m H sc) (w : Regs) (sp : word w 4=word v 4) :
    MemoryState c (memStore m (word w 4-8) pc) H := by
  let b := word w 4-8
  have eq : b=c.call.rsp-80 := by dsimp only [b]; rw [sp,h.rsp]; bv_omega
  have wr : Writable image.code m b 8 := by dsimp only [b]; rw [sp]; exact h.pushWrite
  have kb := KeptBytes.store m b pc
  have sub : Within (b,8) (scratchBase c,stackScratch) := eq ▸ stack_within hp (by decide) (by decide)
  have ext : Within (b,8) (scratchBase c,stackScratch+8) := ⟨sub.1,by have := sub.2; dsimp only at *; omega⟩
  have reflRange (r : Range) : Within r r := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have old := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
  have fields := h.inv.1.layout.apart_fields (fun f hf => NumDisjoint.within (reflRange _) sub (old.2.2 f hf))
    (NumDisjoint.within (reflRange _) sub old.1.symm)
    (fun r hr => NumDisjoint.within (reflRange _) ext (h.stackRegions r hr))
  have inv : HeapInv c.E (memStore m b pc) H := ⟨h.inv.1,h.inv.2.1.frame h.inj kb (by
    intro x hx; obtain rfl := List.mem_singleton.mp hx; exact ⟨wr.1,fields⟩),h.inv.2.2.of_kept kb⟩
  have err := h.errno.of_kept kb h.inj (by
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    exact ⟨wr.1,NumDisjoint.within (reflRange _) ext hp.tlsApart.1⟩)
  have fr := h.frame.then_kept kb h.inj h.sys.files (h.sys.space.imp fun _ hz => hz.1)
    (by intro x hx; obtain rfl := List.mem_singleton.mp hx; exact wr)
    (by intro x hx; obtain rfl := List.mem_singleton.mp hx; exact .inl ⟨_,by simp [ownWrites,scratch],sub⟩)
  have keeps := Free.bytes_of_disjoint (A:=c.keep) kb h.inj
    (fun a ha => ((h.anchors a ha).2.sub (Nat.le_refl _) (by omega) : Readable m a.1 a.2).1)
    (by intro a ha x hx; obtain rfl := List.mem_singleton.mp hx
        exact ⟨wr.1,NumDisjoint.within (reflRange _) sub ((hp.keepApart a ha).2.2 _ (by simp [scratch]))⟩)
  have users := Free.bytes_of_disjoint (A:=H.allocs) kb h.inj (by
    intro a ha; obtain ⟨r,hr,_,_,hi⟩ := h.inv.1.allocsGroup a ha; exact Nat.le_trans hi (h.inv.1.regionsLow _ hr)) (by
    intro a ha x hx; obtain rfl := List.mem_singleton.mp hx
    obtain ⟨r,hr,_,lo,hi⟩ := h.inv.1.allocsGroup a ha
    exact ⟨wr.1,NumDisjoint.within (show Within a r.range from ⟨lo,hi⟩) ext (h.stackRegions r hr)⟩)
  rw [h.allocs] at users
  have enough := Nat.le_trans (by decide : 80≤stackScratch) hp.stack.1
  have saves := h.saves.kept kb (by
    intro j x hx; obtain rfl := List.mem_singleton.mp hx
    apply h.inj.apart (h.saves.rd j).1 wr.1
    right
    change b.toNat+8 ≤ (slot c.call j).toNat
    have bottom : (c.call.rsp-80).toNat=c.call.rsp.toNat-80 := ProvableZdr.Llama2c.rsp_sub_toNat enough
    have bound := j.isLt
    rw [eq,bottom,slot,ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 8*j.val≤c.call.rsp.toNat)]
    omega)
  exact ⟨inv,h.inj.of_space kb.space,err,h.sys.of_kept kb,fr,
    fun a ha j hj => (keeps a ha j hj).trans (h.keep a ha j hj),
    fun a ha j hj => (users a ha j hj).trans (h.users a ha j hj),h.allocs,h.base,
    fun a ha => ⟨(h.anchors a ha).1,kb.readable (h.anchors a ha).2⟩,saves⟩

theorem failed_unlock_where {P : Meta → Prop} {depth} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) :
    PureEdge (ScratchDepth.Failed53At depth) (ScratchDepth.OwnerFooter depth P) 16 := by
  intro c s rs t hp h
  cases h with
  | mk input frame neg reps keep lock =>
    rename_i v m H sc w
    let z := memStore m (word w 4-8) pc
    have state := push_frame hp input w keep.1
    have wr : Writable image.code m (word w 4-8) 8 := keep.1 ▸ input.pushWrite
    have read : Readable m (word w 4-8) 8 := keep.1 ▸ input.pushRead
    have pcEq : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 203=pc := by decide +kernel
    have entered : ∃ a, (blk 53 Fn.__libc_malloc_impl.b53 w m []).blockStep image =
        .ofOption (Thread.enterFn image "__unlock" a z (.call "__libc_malloc_impl" 54 (some ⟨64,pc⟩)::[])) ∧
        word a 7=word w 14 ∧ word a 4=word w 4-8 ∧ savedControls a=savedControls w ∧ a[22]=w[22] := by
      unfold word at wr
      rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b53_eval]
      simp only [wr,pcEq,↓reduceIte]
      exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨a,call,lockArg,top,ctrl,df⟩ := entered
    let d : Call := ⟨a,z⟩
    have ret : d.ret=pc := by
      change memLoad z (word a 4) 64=_
      rw [top]; exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ wr
    have pre : Free.unlockDF.pre d a z := by
      refine ⟨⟨rfl,rfl⟩,⟨?_,by rw [ret]; decide⟩,?_⟩
      · change Readable z (word a 4) 8; rw [top]; exact read.memStore _ _
      · change Readable z (word a 7) 4 ∧ memLoad z (word a 7) 32=0
        rw [lockArg,lock]
        exact state.inv.2.1.fields (⟨mallocLockAddr,4,0⟩ : Field) (Ntf.static_mem_fields
          (List.mem_append_right _ (by simp [globalFields])))
    obtain ⟨o,⟨⟨back,store⟩,flag⟩,resume⟩ := StepsLe.call Free.unlockDF_within func_malloc call pre
    have accept : Frame.accepts (some ⟨64,pc⟩) o.tag=true := by rw [back.1,ret]; rfl
    have path := resume _ accept (by rw [Thread.enter_of_func func_malloc];rfl)
    change o.store=z at store
    rw [store] at path
    have path12 : StepsLe image 12 (blk 53 Fn.__libc_malloc_impl.b53 w m [])
        (blk 54 Fn.__libc_malloc_impl.b54 o.values z []) := path.mono (by
          change max 1 (((Fn.__libc_malloc_impl.ir place___libc_malloc_impl).counts 53).length-0)+(4+1)≤12; decide)
    have tail : ∃ y, (blk 54 Fn.__libc_malloc_impl.b54 o.values z []).blockStep image =
        .next (blk 23 Fn.__libc_malloc_impl.b23 y z []) ∧ word y 4=word o.values 4 ∧
        savedControls y=savedControls o.values ∧ y[22]=o.values[22] := by
      rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b54_eval]
      refine ⟨?_,?jump,?sp,?ctl,?df⟩
      case jump => malloc_jump
      all_goals rfl
    obtain ⟨y,j,sp,control,dir⟩ := tail
    have rsp := back.2.1
    change word o.values 4=word a 4+8 at rsp
    have endSp : word y 4=c.call.rsp-72 := by rw [sp,rsp,top,keep.1,input.rsp]; bv_omega
    have doneState : ReturnState c y z H := ⟨state,endSp,
      control.trans (back.2.2.2.2.2.2.2.2.trans (ctrl.trans (keep.2.2.2.trans input.controls))),
      (dir.trans (flag.trans (df.trans keep.2.2.1))) ▸ input.df,input.budget⟩
    obtain ⟨n,hn,run⟩ := path12.trans (StepsLe.blockAt (n:=4) func_malloc j (by decide))
    have push : word w 4-8=c.call.rsp-80 := by rw [keep.1,input.rsp]; bv_omega
    have sub : Within (word w 4-8,8) (scratchBase c depth,depth) := push ▸
      stack_within (i:=80) (ScratchDepth.pre_at_depth hp upper) (by decide) lower
    have after := frame.then_kept (KeptBytes.store m (word w 4-8) pc) input.inj input.sys.files
      (input.sys.space.imp fun _ h => h.1) (code := image.code)
      (by intro q hq; obtain rfl := List.mem_singleton.mp hq; exact wr)
      (by intro q hq; obtain rfl := List.mem_singleton.mp hq; exact .inl ⟨_,by simp [ownWrites,scratch],sub⟩)
    exact ⟨_,⟨n,hn,run.append s⟩,.failed doneState after reps⟩

theorem failed_unlock_at_depth {depth} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) :
    PureEdge (ScratchDepth.Failed53At depth) (FooterAt depth) 16 := by
  intro c s rs t hp h
  obtain ⟨u,path,done⟩ := failed_unlock_where (P := fun _ => True) lower upper hp h
  exact ⟨u,path,done.forget⟩

theorem failed_unlock : PureEdge Failed53 Footer 16 := by
  intro c s rs t hp h
  cases h with
  | mk input neg reps keep lock =>
    obtain ⟨u,path,done⟩ := failed_unlock_at_depth (by decide : 80≤stackScratch) (Nat.le_refl _) hp
      (.mk input input.frame neg reps keep lock)
    exact ⟨u,path,ScratchDepth.footer_forget done⟩

end ProvableZdr.Mallocng.Malloc.Public

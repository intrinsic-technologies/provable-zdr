import ProvableZdr.Llama2c.Musl.Stdio.ListAddLock
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Musl.Stdio.ListAdd
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev staged (c : Call) (old : Ptr) := store c old (locked c ++ links c old) c.mem

/-- Set the new FILE's next pointer to the old list head. If there was a head,
the branch installs the back link at old+104 as well. -/
theorem link {c old v} (g : Room c old) (r : Saved c v) (sp : word v 4=c.rsp-8)
    (ax : word v 0=head) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 5 (block 1 Fn.__ofl_add.b1 v (store c old (locked c) c.mem) s) (block 3 Fn.__ofl_add.b3 w (staged c old) s) ∧
      Saved c w ∧ word w 4=c.rsp-8 ∧ word w 0=head := by
  let m := store c old (locked c) c.mem
  let m' := memStore m (file c+112) old
  have k := frame c old (locked c) c.mem
  have val : memLoad m head 64=old := (load g .head (by simp [Cell.Valid]) _ (lockedValid c old) c.mem rfl).trans g.start
  have rd : Readable m head 8 := k.readable (g.read .head (by simp [Cell.Valid]))
  have wr : Writable code m (file c+112) 8 := k.writable (g.write .next (by simp [Cell.Valid]) (by decide))
  have bx : Value.get 64 v[3]=file c := r.bx
  unfold word at ax
  by_cases empty : old=0
  · have mem : staged c old=m' := by unfold staged links; rw [ite_eq_left empty,store_append]; rfl
    rw [mem]
    have jump : ∃ w, (block 1 Fn.__ofl_add.b1 v m s).blockStep image=.next (block 3 Fn.__ofl_add.b3 w m' s) ∧
        Saved c w ∧ word w 4=c.rsp-8 ∧ word w 0=head := by
      rw [Thread.blockStep_enter lookup,Fn.__ofl_add.b1_eval]; dsimp only
      rw [ax,bx,ite_eq_left rd,image_code,ite_eq_left wr,val]
      unfold m'; rw [empty]; simp only [BitVec.and_self,Refine.testFlags_ZF,beq_self_eq_true,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__ofl_add.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,r.kept (CalleeSavedKept.refl _),sp,ax⟩
    obtain ⟨w,z,rest⟩ := jump; exact ⟨_,StepsLe.blockAt lookup z (by decide),rest⟩
  · have mem : staged c old=memStore m' (old+104) (file c) := by unfold staged links; rw [ite_eq_right empty,store_append]; rfl
    rw [mem]
    have jump : ∃ w, (block 1 Fn.__ofl_add.b1 v m s).blockStep image=.next (block 2 Fn.__ofl_add.b2 w m' s) ∧
        Saved c w ∧ word w 4=c.rsp-8 ∧ word w 0=head ∧ word w 2=old := by
      rw [Thread.blockStep_enter lookup,Fn.__ofl_add.b1_eval]; dsimp only
      rw [ax,bx,ite_eq_left rd,image_code,ite_eq_left wr,val]
      simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,empty,↓reduceIte,Thread.transfer_jump_local,
        Thread.enter_of_func lookup,Fn.__ofl_add.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,r.kept (CalleeSavedKept.refl _),sp,ax,rfl⟩
    obtain ⟨w,z,r',sp',ax',dx⟩ := jump
    have wrPrev : Writable code m' (old+104) 8 := (KeptBytes.store m (file c+112) old).writable (k.writable
      (g.write .prev (fun _ => empty) (by decide)))
    have back : ∃ u, (block 2 Fn.__ofl_add.b2 w m' s).blockStep image=.next
        (block 3 Fn.__ofl_add.b3 u (memStore m' (old+104) (file c)) s) ∧ Saved c u ∧ word u 4=c.rsp-8 ∧ word u 0=head := by
      have bx' : Value.get 64 w[3]=file c := r'.bx
      unfold word at dx; rw [Thread.blockStep_enter lookup,Fn.__ofl_add.b2_eval,dx,bx',image_code,ite_eq_left wrPrev]
      exact ⟨_,rfl,r'.kept (CalleeSavedKept.refl _),sp',ax'⟩
    obtain ⟨u,y,rest⟩ := back
    exact ⟨_,(StepsLe.blockAt lookup z (n:=4) (by decide)).trans (StepsLe.blockAt lookup y (n:=1) (by decide)),rest⟩

end ProvableZdr.Llama2c.Musl.Stdio.ListAdd

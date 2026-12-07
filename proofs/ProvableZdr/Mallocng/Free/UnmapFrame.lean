import ProvableZdr.Mallocng.Free.UnmapHeap

/-! The caller's errno and saved registers survive every munmap reply. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Range Regs NumDisjoint KeptBytes)

theorem site_slot {c g s mi H v d r} (site : UnmapSite c g s mi H v d r)
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) : Musl.errnoSlotOf d.args d.mem = errnoAddr c.tp :=
  slot_at (released_errno pre site.ready) ((congrArg (fun q => q.2.2.1.1) site.regs).trans pre.fs)

theorem site_writes {c g s mi H v d r} (site : UnmapSite c g s mi H v d r)
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) : wrapperWrites d = [unmapStack c.call,(errnoAddr c.tp,4)] := by
  unfold wrapperWrites; rw [frame_at site.sp,site_slot site pre]

theorem wrapper_sub {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) :
    Within (unmapStack c.call) (scratchBase c freeScratch,freeScratch) :=
  stack_within pre (k := 112) (n := 64) (by decide) (by decide)

theorem self_apart {E m tp} (err : ErrnoOk E m tp) : NumDisjoint (tp,8) (errnoAddr tp,4) := by
  left; change tp.toNat + 8 ≤ (tp + BitVec.ofNat 64 52).toNat
  have low := err.1.1
  rw [toNat_add_small (by unfold Memory.userLimit at low; omega)]; omega

theorem stack_extend {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) {k}
    (small : k ≤ 32) : Within (stackWord c.call k,8) (scratchBase c freeScratch,freeScratch+8) := by
  have fin := pre.stack.1
  unfold Within stackWord scratchBase
  simp only [ProvableZdr.Llama2c.rsp_sub_toNat fin,ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans small (Nat.le_trans (by decide : 32 ≤ freeScratch) fin))]
  unfold freeScratch at *; omega

theorem returned_words {c g s mi H v d r o value} (site : UnmapSite c g s mi H v d r)
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (out : UnmapResult d r o value) :
    ErrnoOk c.E o.store c.tp ∧ Restorable c.call o.store := by
  have member : r ∈ c.H.regions := site.ready.rel.keeps.regions ▸ site.member
  have ap (a) (ha : a ∈ (c.tp,8)::(c.call.rsp,8)::scratch c freeScratch) :=
    (pre.scratchApart a ha).2.1 r member
  have tls := off_range (v := value) (fun _ => ap (c.tp,8) (by simp))
  have errno := off_range (v := value) (fun _ => ap (errnoAddr c.tp,4) (by simp [scratch]))
  have old := released_errno pre site.ready
  have self := self_apart old
  have refl (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have base := wrapper_sub pre
  have full : Within (unmapStack c.call) (scratchBase c freeScratch,freeScratch+8) :=
    ⟨base.1,Nat.le_trans base.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  have code b (hb : b ∈ c.E.code) : ¬ changed value r b.1.toNat := fun h => pre.inv.1.regionsCode r member b hb h.2
  have writes := site_writes site pre
  refine ⟨⟨AM.cm_readable out.cm old.1 tls,?_,AM.cm_readable out.cm old.2.2.1 errno,
    AM.writable_through out.cm old.2.2.2 errno code⟩,?_⟩
  · apply Eq.trans _ old.2.1
    apply AM.cm_load out.cm old.1.1 tls
    apply out_byte (a := (c.tp,8)); rw [writes]
    intro w hw; rcases List.mem_cons.mp hw with rfl | h
    · exact NumDisjoint.within (refl _) full pre.tlsApart.1
    · obtain rfl := List.mem_singleton.mp h; exact self
  · intro k hk
    have saved := site.ready.saved k hk
    have info : k = 0 ∨ 8 ≤ k ∧ k ≤ 32 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    have small : k ≤ 32 := by omega
    have apart : NumDisjoint r.range (stackWord c.call k,8) := by
      rcases info with rfl | h
      · simpa [stackWord] using ap (c.call.rsp,8) (by simp)
      · exact NumDisjoint.within (refl _) (stack_within pre (Nat.le_trans h.2 (by decide : 32 ≤ freeScratch)) h.1)
          (ap (scratchBase c freeScratch,freeScratch) (by simp [scratch]))
    have off := off_range (v := value) (fun _ => apart)
    refine ⟨AM.cm_readable out.cm saved.1 off,(AM.cm_load out.cm saved.1.1 off ?_).trans saved.2⟩
    apply out_byte (a := (stackWord c.call k,8))
    intro w hw; rw [writes] at hw; rcases List.mem_cons.mp hw with rfl | h
    · right
      have kfin := Nat.le_trans small (Nat.le_trans (by decide : 32 ≤ freeScratch) pre.stack.1)
      have ffin := Nat.le_trans (by decide : 112 ≤ freeScratch) pre.stack.1
      change (c.call.rsp - BitVec.ofNat 64 112).toNat + 64 ≤ (c.call.rsp - BitVec.ofNat 64 k).toNat
      rw [ProvableZdr.Llama2c.rsp_sub_toNat ffin,ProvableZdr.Llama2c.rsp_sub_toNat kfin]; omega
    · obtain rfl := List.mem_singleton.mp h
      exact (NumDisjoint.within (refl _) (stack_extend pre small) pre.tlsApart.2).symm

theorem restored_effect {d r o value} (out : UnmapResult d r o value) (x : BitVec 32)
    (wr : Writable image.code o.store (Musl.errnoSlotOf d.args d.mem) 4) :
    UnmapResult d r {o with store := memStore o.store (Musl.errnoSlotOf d.args d.mem) x} value := by
  have one := KeptBytes.store o.store (Musl.errnoSlotOf d.args d.mem) x
  have store := CallMem.of_kept one out.inj out.inv.files (out.inv.space.imp fun _ h => h.1) (code := image.code)
    (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact wr) (changed value r)
  have cm := (chain out.cm store).mono (fun _ h => h) (by
    intro a old w hw; rcases List.mem_append.mp hw with h | h
    · exact old w h
    · obtain rfl := List.mem_singleton.mp h; exact old _ (by simp [wrapperWrites]))
  obtain ⟨b,e⟩ := one.eq
  obtain ⟨sp,present,brk,pages⟩ := out.pages
  exact ⟨cm,out.inv.of_kept one,out.inj.of_space one.space,⟨sp,by rw [e]; exact present,brk,pages⟩,out.ret⟩

end ProvableZdr.Mallocng.Free

import ProvableZdr.Mallocng.Free.Errno
import ProvableZdr.Mallocng.Free.MapInfo

/-! The mapped release reaches the real wrapper with its precise region and stack window. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe KeptBytes NumDisjoint)
open ProvableZdr.Llama2c.Musl.Mman ProvableZdr.Llama2c.Musl.Mman.Unmap

def unmapStack (c : Call) : ProvableZdr.Llama2c.Range := (c.rsp - 112,64)

theorem frame_at {c : Call} {u : Regs} (sp : word u 4 = childSP c) :
    Musl.wrapperFrame u munmapDepth = unmapStack c := by
  refine Prod.ext ?_ rfl
  change word u 4 - 64 = c.rsp - 112
  rw [sp,childSP]; bv_omega

theorem slot_at {c : HeapCall} {m} {u : Regs} (err : ErrnoOk c.E m c.tp) (fs : word u 53 = c.tp) :
    Musl.errnoSlotOf u m = errnoAddr c.tp := by
  change memLoad m (word u 53) 64 + 0x34 = _
  rw [fs,err.2.1]; rfl

/-- Linux's `LAM_U57` untag mask keeps an address below bit 57. -/
theorem and_untagMask {a : BitVec 64} (h : a.toNat < 2 ^ 57) :
    a &&& Syscalls.Memory.Range.untagMaskU57 = a := by
  have low : a = a &&& BitVec.ofNat 64 (2 ^ 57 - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (2 ^ 57 - 1) % 2 ^ 64 = 2 ^ 57 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
  rw [low, BitVec.and_assoc]
  rfl

/-- An address below bit 57 has no tag bits, so `munmap` never stops at the tagged-address gap
(`Munmap.validOnlyUntagged`). -/
theorem untagged_of_low {a : Syscalls.Memory.Munmap.Arguments} (h : a.address.toNat < 2 ^ 57) :
    Syscalls.Memory.Munmap.validOnlyUntagged a = false := by
  have same : a.untagged = a := by
    cases a; simp only [Syscalls.Memory.Munmap.Arguments.untagged] at h ⊢; rw [and_untagMask h]
  unfold Syscalls.Memory.Munmap.validOnlyUntagged; rw [same]
  cases Syscalls.Memory.Munmap.valid a <;> rfl

theorem off_of_apart {r : Region} {w : ProvableZdr.Llama2c.Range} {x : Nat}
    (apart : NumDisjoint r.range w) (hx : w.1.toNat ≤ x ∧ x < w.1.toNat + w.2) : ¬ InRegion r x := by
  unfold InRegion; change r.base.toNat + r.len ≤ w.1.toNat ∨ w.1.toNat + w.2 ≤ r.base.toNat at apart
  omega

theorem wrapper_pre {c : HeapCall} {g s mi H v m u r}
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (ready : Released c g s mi H v m)
    (member : r ∈ H.regions) (target : UnmapRegion r mi) (sp : word u 4 = childSP c.call)
    (fs : word u 53 = c.tp) (args : munmapArgs u = ⟨mi.1,mi.2⟩)
    (ret : memLoad m (childSP c.call) 64 = unmapPC) : MunmapPre ⟨u,m⟩ u m := by
  have depth := pre.stack.1
  obtain ⟨W,kb,pure⟩ := ready.frame
  have sys := pre.sys.of_kept kb
  have inj := pre.inj.of_space kb.space
  have err := released_errno pre ready
  have slot := slot_at err fs
  have frame := frame_at sp
  have h112 := stack_within pre (k := 112) (n := 72) (by decide) (by decide)
  have addr : (childSP c.call).toNat = c.call.rsp.toNat - 48 := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 48 ≤ freeScratch) depth)
  have base : (unmapStack c.call).1.toNat = c.call.rsp.toNat - 112 := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 112 ≤ freeScratch) depth)
  have sub : Within ((unmapStack c.call).1,72) (scratchBase c freeScratch,freeScratch+8) :=
    ⟨h112.1,Nat.le_trans h112.2 (Nat.add_le_add_left (Nat.le_add_right freeScratch 8) _)⟩
  have low : (unmapStack c.call).1.toNat + 72 ≤ Memory.userLimit := Nat.le_trans h112.2 pre.stack.2.1.1
  have t := err.1.1
  have e := err.2.2.1.1
  have ufs : NumDisjoint (c.tp,8) (errnoAddr c.tp,4) := by
    left; change c.tp.toNat + 8 ≤ (c.tp + BitVec.ofNat 64 52).toNat
    rw [toNat_add_small (by unfold Memory.userLimit at t; omega)]; omega
  have same (w : ProvableZdr.Llama2c.Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have entry : Musl.WrapperEntry image.code u m munmapDepth := by
    refine ⟨sys.ready, AM.code_low, ?_, ?_, ?_, fun x y _ _ ne cell => inj x y trivial trivial ne cell,
      ?_, ?_, ?_, ?_, ?_⟩
    · change Readable m (word u 4) 8; rw [sp]; exact (release_push_room pre kb).1
    · change (memLoad m (word u 4) 64).toNat < _; rw [sp,ret]; decide +kernel
    · rw [frame, ← pre.code]
      have sub64 := stack_within pre (k := 112) (n := 64) (by decide) (by decide)
      exact ⟨kb.writable (pre.stack.2.2.sub sub64.1 sub64.2), kb.readable (pre.stack.2.1.sub sub64.1 sub64.2)⟩
    · change Readable m (word u 53) 8; rw [fs]; exact err.1
    · change Apart m (word u 53) 8 _ _; rw [fs,frame]
      exact inj.apart t low (NumDisjoint.within (same _) sub pre.tlsApart.1)
    · rw [slot, ← pre.code]; exact err.2.2.2
    · rw [slot,frame]; exact inj.apart e low (NumDisjoint.within (same _) sub pre.tlsApart.2)
    · change Apart m (word u 53) 8 (Musl.errnoSlotOf u m) 4; rw [fs,slot]; exact inj.apart t e ufs
  have untagged : Syscalls.Memory.Munmap.validOnlyUntagged (munmapArgs u) = false := by
    rw [args]; apply untagged_of_low; show mi.1.toNat < _; rw [← target.base]
    have := target.low; have := target.positive; unfold Memory.userLimit at *; omega
  obtain ⟨space,present,valid⟩ := sys.space
  refine ⟨⟨rfl,rfl⟩,entry,⟨space,present⟩,fun space' h => (Option.some.inj (h.symm.trans present)) ▸ valid,?_,untagged⟩
  have member' : r ∈ c.H.regions := ready.rel.keeps.regions ▸ member
  intro x kept
  have p : word u 7 = mi.1 := congrArg LinuxUser.Syscalls.Memory.Munmap.Arguments.address args
  have n : word u 6 = mi.2 := congrArg LinuxUser.Syscalls.Memory.Munmap.Arguments.length args
  unfold UKeeps; rw [p,n]; apply (target.outside x).mpr
  rcases kept with ⟨inst,hi,rfl⟩ | stack | tls | errno
  · exact pre.inv.1.regionsCode r member' inst (pre.code ▸ hi)
  · have b : (word u 4 - BitVec.ofNat 64 mmapDepth).toNat = (unmapStack c.call).1.toNat :=
      congrArg (fun w : ProvableZdr.Llama2c.Range => w.1.toNat) frame
    rw [sp,addr] at stack
    have bot : (childSP c.call - BitVec.ofNat 64 mmapDepth).toNat = c.call.rsp.toNat - 112 := sp ▸ b.trans base
    rw [bot] at stack
    exact off_of_apart ((pre.scratchApart _ (by simp [scratch])).2.1 r member') ⟨Nat.le_trans h112.1 (base ▸ stack.1),by
      have := h112.2; change (unmapStack c.call).1.toNat + 72 ≤ _ at this; rw [base] at this
      unfold freeScratch at depth; omega⟩
  · rw [fs] at tls; exact off_of_apart ((pre.scratchApart (c.tp,8) (by simp)).2.1 r member') tls
  · rw [slot] at errno; exact off_of_apart ((pre.scratchApart (errnoAddr c.tp,4) (by simp [scratch])).2.1 r member') errno

structure UnmapSite (c : HeapCall) (g : Meta) (s : Slot) (mi : BitVec 64 × BitVec 64)
    (H : HeapState) (v : Regs) (d : Call) (r : Region) : Prop where
  ready : Released c g s mi H v d.mem
  member : r ∈ H.regions
  target : UnmapRegion r mi
  erased : HeapWF c.E (H.unmapGroup r)
  args : munmapArgs d.args = ⟨mi.1,mi.2⟩
  pre : MunmapPre d d.args d.mem
  sp : word d.args 4 = childSP c.call
  errno : word d.args 12 = errnoAddr c.tp
  ret : d.ret = unmapPC
  regs : ReturnRegs d.args = ReturnRegs c.call.args

theorem unmap_site {c : HeapCall} {g s mi H v m} (outer : HeapPre c c.call.args c.call.mem freeScratch none)
    (ready : Released c g s mi H v m) (nz : mi.2 ≠ 0) (ax : word v 0 = errnoAddr c.tp)
    (stack : List (Frame KernelData)) :
    ∃ d r, (blk 34 Fn.__libc_free.b34 v m stack).blockStep image =
      .ofOption (Thread.enterFn image "__munmap" d.args d.mem (.call "__libc_free" 35 (some ⟨64,unmapPC⟩) :: stack)) ∧
      UnmapSite c g s mi H v d r := by
  obtain ⟨W,kb,pure⟩ := ready.frame
  have atPush : word v 4 - 8 = childSP c.call := by rw [ready.sp,childSP]; bv_omega
  have read := (released_errno outer ready).2.2.1
  obtain ⟨u,call,p,n,err,_,sp,frame⟩ := b34_call v m stack (ax ▸ read) (atPush ▸ (release_push_room outer kb).2)
  rw [atPush] at call sp
  have regs := frame.trans ready.regs
  have fs := (congrArg (fun q => q.2.2.1.1) regs).trans outer.fs
  have args : munmapArgs u = ⟨mi.1,mi.2⟩ := by unfold munmapArgs; rw [p,n,ready.ptr,ready.len]
  have pushed := released_push outer ready unmapPC
  have ret := child_push_return outer kb unmapPC
  obtain ⟨r,member,target,_,erased,_⟩ := release_region ready.rel (outer.inv.1.dropUser _) ready.inv.1 nz
  exact ⟨⟨u,_⟩,r,call,pushed,member,target,erased,args,wrapper_pre outer pushed member target sp fs args ret,
    sp,err.trans ax,(show memLoad (memStore m (childSP c.call) unmapPC) (word u 4) 64 = unmapPC by rw [sp]; exact ret),regs⟩

end ProvableZdr.Mallocng.Free

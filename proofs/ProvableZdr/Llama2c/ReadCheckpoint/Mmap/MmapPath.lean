import ProvableZdr.Llama2c.Musl.Mman.Mmap

/-!
# `__mmap` before and after its `syscall`, for any flags

The `pre_path`, `keeps_of` and `mreplyReady_of` (`ProvableZdr.Llama2c.Musl.Mman`) take its anonymous
`MmapPre`, but use only the wrapper entry, the offset and length checks, and (for `keeps_of`) the
`MAP_FIXED` apartness. These are the same proofs over exactly those hypotheses, for the
checkpoint's file-backed call. (Request to A: state the three lemmas over these hypotheses so
these copies can be removed.)
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapFile

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Mman

set_option maxHeartbeats 800000 in
/-- **From the entry to the `syscall`**, on either path: the call's registers, the pushed RBX and
R12, the writes inside the frame. -/
theorem filePrePath (c : Call) (w₀ : Musl.WrapperEntry image.code c.args c.mem mmapDepth)
    (offset : (word c.args 9).setWidth 32 &&& 0xfff = 0) (length : word c.args 6 ≤ 0x7ffffffffffffffe)
    (s : List (Frame KernelData)) :
    ∃ n v m', n ≤ 40 ∧ StepsN image n (mBlock 0 Fn.__mmap.b0 c.args c.mem s) (mBlock 4 Fn.__mmap.b4 v m' s) ∧
      KeptBytes c.mem m' [(fbase c.args, 64)] ∧
      memLoad m' (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12 ∧
      memLoad m' (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3 ∧
      word v 0 = 9 ∧ word v 7 = word c.args 7 ∧ word v 6 = word c.args 6 ∧
      word v 2 = ((word c.args 2).setWidth 32).signExtend 64 ∧
      word v 10 = ((word c.args 1).setWidth 32).signExtend 64 ∧
      word v 8 = ((word c.args 8).setWidth 32).signExtend 64 ∧ word v 9 = word c.args 9 ∧
      word v 3 = ((word c.args 1).setWidth 32).setWidth 64 ∧ word v 12 = word c.args 7 ∧
      word v 4 = fbase c.args + 8 ∧ KeepRest c.args v := by
  have w := w₀
  have lo := fbase_low w
  have t := top64 w
  have r8 : word c.args 4 - 8 = fbase c.args + BitVec.ofNat 64 56 := by
    show word c.args 4 - 8 = word c.args 4 - 64 + 56; bv_omega
  have r16 : word c.args 4 - 16 = fbase c.args + BitVec.ofNat 64 48 := by
    show word c.args 4 - 16 = word c.args 4 - 64 + 48; bv_omega
  have r56 : word c.args 4 - 56 = fbase c.args + 8 := by
    show word c.args 4 - 56 = word c.args 4 - 64 + 8; bv_omega
  let m₁ := memStore (memStore c.mem (word c.args 4 - 8) (word c.args 12)) (word c.args 4 - 16) (word c.args 3)
  have s₁ : Memory.space m₁ = Memory.space c.mem :=
    (space_memStore _ _ _).trans (space_memStore _ _ _)
  have w8 : Writable image.code c.mem (word c.args 4 - 8) 8 := by
    rw [r8]; exact (frameWR w (by decide)).1
  have w16 : Writable image.code (memStore c.mem (word c.args 4 - 8) (word c.args 12))
      (word c.args 4 - 16) 8 := by
    rw [r16]; exact writable_of_space (space_memStore _ _ _) (frameWR w (by decide)).1
  obtain ⟨v₁, st0, sp₁, eq₁⟩ := m0_step c.args c.mem s w8 w16 offset
  obtain ⟨v₂, st1, eq₂⟩ := m1_step v₁ m₁ s (by
    rw [show word v₁ 6 = word c.args 6 from congrArg (Value.get 64) (eq₁ 6 (by decide) (by decide) (by decide))]
    exact length)
  obtain ⟨v₃, st2, r12, r3, eq₃⟩ := m2_step v₂ m₁ s
  have e1 : word v₂ 1 = word c.args 1 :=
    (congrArg (Value.get 64) (eq₂ 1 (by decide) (by decide) (by decide))).trans
      (congrArg (Value.get 64) (eq₁ 1 (by decide) (by decide) (by decide)))
  have eqv (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h3 : i ≠ 3) (h4 : i ≠ 4) (h12 : i ≠ 12)
      (h16 : i ≠ 16) (h19 : i ≠ 19) : v₃[i] = c.args[i] :=
    ((eq₃ i hi h3 h12 h19).trans (eq₂ i hi h0 h16)).trans (eq₁ i hi h4 h19)
  have sp₃ : word v₃ 4 = fbase c.args + 8 := by
    rw [show word v₃ 4 = word v₁ 4 from (congrArg (Value.get 64) ((eq₃ 4 (by decide) (by decide) (by decide)
      (by decide)).trans (eq₂ 4 (by decide) (by decide) (by decide)))), sp₁, r56]
  have p56 : memLoad m₁ (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12 := by
    rw [← r8]
    rw [memLoad_memStore_apart_kernel _ _ (by rw [r8]; exact (frameWR w (by decide)).2.1)
      (by rw [r8, r16]; exact Apart.of_space' (space_memStore _ _ _) (frameApart w (by decide) (by decide) (by decide)))]
    exact memLoad_memStore_kernel code c.mem _ (by decide) (by decide) _ w8
  have p48 : memLoad m₁ (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3 := by
    rw [← r16]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ w16
  have k₁ : KeptBytes c.mem m₁ [(fbase c.args, 64)] := by
    have e56 := fbase_add w (a := 56) (by decide)
    have e48 := fbase_add w (a := 48) (by decide)
    have e8' : (word c.args 4 - 8).toNat = (fbase c.args).toNat + 56 := by rw [r8]; exact e56
    have e16' : (word c.args 4 - 16).toNat = (fbase c.args).toNat + 48 := by rw [r16]; exact e48
    refine ((KeptBytes.refl c.mem _).extend (KeptBytes.store c.mem _ (word c.args 12))
      (List.mem_singleton_self _) ?_ ?_ (by omega)).extend (KeptBytes.store _ _ (word c.args 3))
      (List.mem_singleton_self _) ?_ ?_ (by omega)
    all_goals (try simp only [Nat.reduceDiv]); omega
  -- the two paths meet at block 3
  have meet : ∃ n₃ v₄ m₃, n₃ ≤ 12 ∧
      StepsN image n₃ (if ((word v₂ 1).setWidth 8 &&& 0x10) = 0 then mBlock 3 Fn.__mmap.b3 v₃ m₁ s
        else mBlock 14 Fn.__mmap.b14 v₃ m₁ s) (mBlock 3 Fn.__mmap.b3 v₄ m₃ s) ∧
      KeptBytes m₁ m₃ [(fbase c.args, 40)] ∧
      (word v₄ 2).setWidth 32 = (word c.args 2).setWidth 32 ∧ word v₄ 6 = word c.args 6 ∧
      (word v₄ 8).setWidth 32 = (word c.args 8).setWidth 32 ∧ word v₄ 9 = word c.args 9 ∧
      word v₄ 4 = fbase c.args + 8 ∧ word v₄ 3 = ((word c.args 1).setWidth 32).setWidth 64 ∧
      word v₄ 12 = word c.args 7 ∧ KeepRest c.args v₄ := by
    have base : KeepRest c.args v₃ :=
      ⟨congrArg (Value.get 64) (eqv 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        congrArg (Value.get 64) (eqv 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        congrArg (Value.get 64) (eqv 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        congrArg (Value.get 64) (eqv 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        savedControls_of_eq
          (congrArg (Value.get 64) (eqv 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
          (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
            (eqv 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))⟩
    have g (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h3 : i ≠ 3) (h4 : i ≠ 4) (h12 : i ≠ 12)
        (h16 : i ≠ 16) (h19 : i ≠ 19) : word v₃ i hi = word c.args i hi :=
      congrArg (Value.get 64) (eqv i hi h0 h3 h4 h12 h16 h19)
    have r3' : word v₃ 3 = ((word c.args 1).setWidth 32).setWidth 64 := by rw [r3, e1]
    have r12' : word v₃ 12 = word c.args 7 := by
      rw [r12]
      exact congrArg (Value.get 64) ((eq₂ 7 (by decide) (by decide) (by decide)).trans
        (eq₁ 7 (by decide) (by decide) (by decide)))
    by_cases fx : (word v₂ 1).setWidth 8 &&& 0x10 = 0
    · rw [if_pos fx]
      exact ⟨0, v₃, m₁, by decide, .zero _, KeptBytes.refl _ _,
        congrArg _ (g 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        g 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        congrArg _ (g 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        g 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        sp₃, r3', r12', base⟩
    · rw [if_neg fx]
      obtain ⟨n, v₄, m₃, hn, path, kept, e2, e6, e8, e9, e4, e3, e12, rest⟩ := fixed_path w s s₁ sp₃
      refine ⟨n, v₄, m₃, hn, path, kept, ?_, ?_, ?_, ?_, e4.trans sp₃, e3.trans r3', e12.trans r12',
        base.trans rest⟩
      · rw [e2, g 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
      · rw [e6, g 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rw [e8, g 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
      · rw [e9, g 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  obtain ⟨n₃, v₄, m₃, hn₃, path₃, kept₃, e2, e6, e8, e9, e4, e3, e12, rest⟩ := meet
  obtain ⟨v₅, st3, f0, f7, f6, f2, f10, f8, f9, x3, x4, x5, x12, x13, x14, x15, x39, x53⟩ :=
    m3_step v₄ m₃ s
  have l0 : (Fn.__mmap.counts 0).length = 5 := by decide
  have l1 : (Fn.__mmap.counts 1).length = 3 := by decide
  have l2 : (Fn.__mmap.counts 2).length ≤ 5 := by decide
  have l3 : (Fn.__mmap.counts 3).length ≤ 6 := by decide
  have path := (StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st0).trans
    ((StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st1).trans
    ((StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st2).trans
    (path₃.trans (StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st3))))
  have low56 := (frameWR w (a := 56) (n := 8) (by decide)).2.1
  have low48 := (frameWR w (a := 48) (n := 8) (by decide)).2.1
  have lo40 : (fbase c.args).toNat + 40 ≤ Memory.userLimit := by omega
  have z56 : (fbase c.args + BitVec.ofNat 64 0).toNat = (fbase c.args).toNat :=
    fbase_add w (by decide)
  refine ⟨_, v₅, m₃, ?_, path, ?_, ?_, ?_, f0, f7.trans e12, f6.trans e6, ?_, ?_, ?_, f9.trans e9,
    ?_, ?_, ?_, ?_⟩
  · change max 1 ((Fn.__mmap.counts 0).length - 0) + (max 1 ((Fn.__mmap.counts 1).length - 0) +
      (max 1 ((Fn.__mmap.counts 2).length - 0) + (n₃ + max 1 ((Fn.__mmap.counts 3).length - 0)))) ≤ 40
    omega
  · refine k₁.absorb kept₃ (fun w' hw' => ⟨(fbase c.args, 64), List.mem_singleton_self _, ?_⟩)
    obtain rfl := List.mem_singleton.mp hw'
    exact ⟨Nat.le_refl _, by dsimp only; omega, lo⟩
  · have ap : Apart m₁ (fbase c.args + BitVec.ofNat 64 56) 8 (fbase c.args) 40 := by
      have := Apart.of_space' s₁ (frameApart w (a := 56) (b := 0) (n := 8) (n' := 40)
        (by decide) (by decide) (by decide))
      rwa [show fbase c.args + BitVec.ofNat 64 0 = fbase c.args from BitVec.add_zero _] at this
    rw [kept₃.load low56 (fun w' hw' => by obtain rfl := List.mem_singleton.mp hw'; exact ap), p56]
  · have ap : Apart m₁ (fbase c.args + BitVec.ofNat 64 48) 8 (fbase c.args) 40 := by
      have := Apart.of_space' s₁ (frameApart w (a := 48) (b := 0) (n := 8) (n' := 40)
        (by decide) (by decide) (by decide))
      rwa [show fbase c.args + BitVec.ofNat 64 0 = fbase c.args from BitVec.add_zero _] at this
    rw [kept₃.load low48 (fun w' hw' => by obtain rfl := List.mem_singleton.mp hw'; exact ap), p48]
  · rw [f2, e2]
  · rw [f10, e3]
    congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  · rw [f8, e8]
  · rw [show word v₅ 3 = word v₄ 3 from congrArg (Value.get 64) x3, e3]
  · rw [show word v₅ 12 = word v₄ 12 from congrArg (Value.get 64) x12, e12]
  · rw [show word v₅ 4 = word v₄ 4 from congrArg (Value.get 64) x4, e4]
  · exact rest.trans ⟨congrArg (Value.get 64) x5, congrArg (Value.get 64) x13, congrArg (Value.get 64) x14,
      congrArg (Value.get 64) x15, savedControls_of_eq (congrArg (Value.get 64) x53)
        (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) x39)⟩

/-- The bytes `__mmap` must keep are kept: mapped at the entry (the code too, at a pending call),
outside a `MAP_FIXED` range. -/
theorem fileKeeps {c : Call} (w₀ : Musl.WrapperEntry image.code c.args c.mem mmapDepth)
    (notFixed : (mmapArgs c.args).flags ≠ 0x32)
    (code : ∀ b ∈ image.code, ∃ mp, (Memory.space c.mem).mappingAt? b.1.toNat = some mp) :
    ∀ x, MmapKept c.args c.mem x → MmapKeeps c x := by
  have w := w₀
  have t := top64 w
  intro x hx
  refine ⟨?_, fun h32 => absurd h32 notFixed⟩
  rcases hx with ⟨b, hb, rfl⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact code b hb
  · have b : word c.args 4 - BitVec.ofNat 64 mmapDepth = fbase c.args := rfl
    rw [b] at lo
    by_cases hf : x < (fbase c.args).toNat + 64
    · obtain ⟨i, hi', rfl⟩ := off_le lo hf
      obtain ⟨mp, hmp, -⟩ := w.frame.2.2 i hi'
      exact ⟨mp, hmp⟩
    · obtain ⟨i, hi', rfl⟩ := off_le (a := word c.args 4) (n := 8) (by omega) hi
      obtain ⟨mp, hmp, -⟩ := w.ret.2 i hi'
      exact ⟨mp, hmp⟩
  · obtain ⟨i, hi', rfl⟩ := off_le lo hi
    obtain ⟨mp, hmp, -⟩ := w.fs.2 i hi'
    exact ⟨mp, hmp⟩
  · obtain ⟨i, hi', rfl⟩ := off_le lo hi
    obtain ⟨mp, hmp, -⟩ := w.errno.2.1 i hi'
    exact ⟨mp, hmp⟩

/-- **The continuation's needs, after the call**, from the frame written before it and the view
the call leaves of the kept bytes. -/
theorem fileReplyReady {c : Call} (w₀ : Musl.WrapperEntry image.code c.args c.mem mmapDepth)
    (notFixed : (mmapArgs c.args).flags ≠ 0x32)
    (code : ∀ b ∈ image.code, ∃ mp, (Memory.space c.mem).mappingAt? b.1.toNat = some mp)
    {m₄ z : KernelData} (kept : KeptBytes c.mem m₄ [(fbase c.args, 64)])
    (p56 : memLoad m₄ (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12)
    (p48 : memLoad m₄ (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3)
    (view : View m₄ z (MmapKeeps c)) {v : Regs} (sp : word v 4 = fbase c.args + 8)
    (r12 : word v 12 = word c.args 7) (r3 : (word v 3).setWidth 32 = (word c.args 1).setWidth 32)
    (rest : KeepRest c.args v) :
    MReplyReady c v z ∧ Musl.errnoSlot z (word c.args 53) = Musl.errnoSlotOf c.args c.mem := by
  have w := w₀
  have cover := fileKeeps w₀ notFixed code
  have hmap : MapsOn c.mem z (MmapKeeps c) := (MapsOn.of_space kept.space).trans view.maps
  have top : c.rsp = fbase c.args + BitVec.ofNat 64 64 := (BitVec.sub_add_cancel _ _).symm
  have t := top64 w
  have r : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
  have lo := fbase_low w
  have e0 : fbase c.args + BitVec.ofNat 64 0 = fbase c.args := BitVec.add_zero _
  have far {a : BitVec 64} {n : Nat} (h : Apart c.mem a n (fbase c.args) 64) :
      ∀ w' ∈ [(fbase c.args, 64)], Apart c.mem a n w'.1 w'.2 := by
    intro w' hw'; obtain rfl := List.mem_singleton.mp hw'; exact h
  have fa := w.fsApart
  change Apart c.mem (word c.args 53) 8 (fbase c.args) 72 at fa
  have fa64 : Apart c.mem (word c.args 53) 8 (fbase c.args) 64 :=
    fa.sub (by omega) (Nat.le_refl _) (by omega)
  have slot : Musl.errnoSlot z (word c.args 53) = Musl.errnoSlotOf c.args c.mem := by
    unfold Musl.errnoSlot Musl.errnoSlotOf Musl.errnoSlot
    rw [view.load w.fs.1 (coverFs64 cover), kept.load w.fs.1 (far fa64)]; rfl
  have retAp : Apart c.mem c.rsp 8 (fbase c.args) 64 := by
    have h := frameApart w (a := 64) (b := 0) (n := 8) (n' := 64) (by decide) (by decide) (by decide)
    rw [e0] at h; rw [top]; exact h
  refine ⟨⟨sp, r12, r3, rest,
    hmap.readable (coverFrame w cover (by decide)) (frameWR w (a := 48) (n := 8) (by decide)).2,
    hmap.readable (coverFrame w cover (by decide)) (frameWR w (a := 56) (n := 8) (by decide)).2,
    ?_, ?_, ?_, ?_, w.retLow, (BitVec.sub_add_cancel _ _).symm, ?_⟩, slot⟩
  · rw [view.load (frameWR w (a := 48) (n := 8) (by decide)).2.1 (coverFrame w cover (by decide)), p48]
  · rw [view.load (frameWR w (a := 56) (n := 8) (by decide)).2.1 (coverFrame w cover (by decide)), p56]
  · have cv : Covers (MmapKeeps c) c.rsp 8 := by rw [top]; exact coverFrame w cover (by decide)
    exact hmap.readable cv w.ret
  · have cv : Covers (MmapKeeps c) c.rsp 8 := by rw [top]; exact coverFrame w cover (by decide)
    rw [view.load w.ret.1 cv, kept.load w.ret.1 (far retAp)]; rfl
  · intro u _ u4 u53
    exact errorOk64 w cover hmap u4 u53 slot

end ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapFile

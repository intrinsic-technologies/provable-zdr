import ProvableZdr.Mallocng.AllocMeta.Spec

/-!
# Heap frames across pure stores

A run of stores into writable memory changes only the backing store's bytes
(`ProvableZdr.Llama2c.KeptBytes`). The kernel facts (`HeapSys`), the heap's pages (`HeapData`), `errno`'s
readiness (`ErrnoOk`) and a heap frame (`HeapFrameW`) follow, the last when every write lies in a
listed range or a heap region: a writable byte is on no file-system page (`writable_noFile`, from
the boundary invariant's `Space.FilesApart`), so the file pages keep their bytes.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint AllInjective KeptBytes)

/-- **A writable byte is on no file-system page.** -/
theorem writable_noFile {code : CodeMap} {m : KernelData} (hf : ProvableZdr.Llama2c.Basic.Space.FilesApart m)
    {a : BitVec 64} {n : Nat} (hw : Writable code m a n) {j : Nat} (hj : j < n) {p o : Nat}
    (hl : Memory.location (Memory.space m) (a + BitVec.ofNat 64 j).toNat = some (p, o)) :
    p ∉ m.fileSystem.pages := by
  rw [toNat_add_ofNat hw.1 hj] at hl
  obtain ⟨mp, hmp, hal⟩ := hw.2.1 j hj
  unfold Memory.location AddressSpace.resolve at hl
  rw [hmp] at hl
  simp only [Option.bind_some, Option.map_map] at hl
  cases hb : mp.backing with
  | none => rw [hb] at hl; cases hl
  | some q =>
    rw [hb] at hl
    simp only [Option.map_some, Function.comp, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    have hwr : mp.permissions.write = true := by
      unfold AddressSpace.Mapping.pagePermissions at hal
      rw [hb] at hal
      revert hal
      cases mp.kind <;> cases mp.fileState <;>
        simp [AddressSpace.Permissions.allows, LinuxUser.Machine.Platform.access]
    exact hf _ _ _ hmp hwr hb

/-- The kernel facts survive stores. -/
theorem HeapSys.of_kept {m m' : KernelData} {W : List Range} (h : HeapSys m) (kb : KeptBytes m m' W) :
    HeapSys m' := by
  obtain ⟨b, rfl⟩ := kb.eq
  have np := kb.nextPage
  exact ⟨⟨h.ready.quiet, ⟨h.ready.kvm.files, h.ready.kvm.vms⟩, h.ready.noHandler⟩, h.space, ⟨fun p hp => by rw [np]; exact h.allocated.files p hp,
    fun x p off hl => by rw [np]; exact h.allocated.mapped x p off hl⟩, h.files, h.process⟩

/-- The heap's pages survive stores. -/
theorem HeapData.of_kept {E : HeapEnv} {m m' : KernelData} {W : List Range} {H : HeapState}
    (h : HeapData E m H) (kb : KeptBytes m m' W) : HeapData E m' H := by
  obtain ⟨b, rfl⟩ := kb.eq
  exact ⟨h.budget, h.noFile, h.regionsAnon, h.foreignMapped, h.brk⟩

/-- The heap's pages depend only on the regions, `dataBase` and `ctx.brk`. -/
theorem HeapData.congr {E : HeapEnv} {m : KernelData} {H H' : HeapState} (h : HeapData E m H)
    (hr : H'.regions = H.regions) (hb : H'.dataBase = H.dataBase) (hk : H'.ctx.brk = H.ctx.brk)
    (hs : H'.spent = H.spent) : HeapData E m H' :=
  ⟨by unfold HeapState.dataPages; rw [hr, hb, hs]; exact h.budget,
    fun r hr' => h.noFile r (hr ▸ hr'), fun r hr' => h.regionsAnon r (hr ▸ hr'), h.foreignMapped,
    fun sp hs => by rw [hk]; exact h.brk sp hs⟩

/-- `errno`'s readiness survives stores apart from the thread pointer's word. -/
theorem ErrnoOk.of_kept {E : HeapEnv} {m m' : KernelData} {W : List Range} {tp : BitVec 64}
    (h : ErrnoOk E m tp) (kb : KeptBytes m m' W) (inj : AllInjective m)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (tp, 8) w) :
    ErrnoOk E m' tp :=
  ⟨kb.readable h.1, by rw [kb.load_disj inj (by have := h.1.1; omega) hW]; exact h.2.1,
    kb.readable h.2.2.1, kb.writable h.2.2.2⟩

/-- **The frame of a run of stores**: each write writable, inside a listed range or a heap
region. -/
theorem HeapFrameW.of_kept {H H' : HeapState} {W W' : List Range} {m m' : KernelData}
    {code : CodeMap} (kb : KeptBytes m m' W') (inj : AllInjective m)
    (files : ProvableZdr.Llama2c.Basic.Space.FilesApart m) (sp : ∃ sp, m.currentSpace? = some sp)
    (wr : ∀ w ∈ W', Writable code m w.1 w.2)
    (cover : ∀ w ∈ W', (∃ u ∈ W, Within w u) ∨ ∃ r ∈ H.regions ++ H'.regions, Within w r.range) :
    HeapFrameW H W m m' H' := by
  refine ⟨fun x _ => by rw [kb.space], fun x hx off out => ?_, ?_, ?_⟩
  · refine kb.bytes x hx fun w hw => ?_
    have lw := (wr w hw).1
    refine inj.apart (by omega) lw ?_
    rcases cover w hw with ⟨u, hu, h1, h2⟩ | ⟨r, hr, h1, h2⟩
    · have := out u hu
      unfold NumDisjoint; dsimp only at *; omega
    · have := off r hr
      simp only [Region.range] at h1 h2
      unfold NumDisjoint; dsimp only at *; omega
  · obtain ⟨b, rfl⟩ := kb.eq
    refine ⟨rfl, fun p hp off hoff => kb.cells p off hoff fun w hw j hj hl => ?_⟩
    exact writable_noFile files (wr w hw) hj hl hp
  · obtain ⟨b, rfl⟩ := kb.eq
    exact (KernelKept.refl_of_space sp).backing b


/-- **A heap frame followed by stores** inside listed ranges or heap regions is a heap frame. -/
theorem HeapFrameW.then_kept {H H' : HeapState} {W W' : List Range} {m m₁ m₂ : KernelData}
    {code : CodeMap} (h : HeapFrameW H W m m₁ H') (kb : KeptBytes m₁ m₂ W') (inj : AllInjective m₁)
    (files : ProvableZdr.Llama2c.Basic.Space.FilesApart m₁) (sp : ∃ sp, m₁.currentSpace? = some sp)
    (wr : ∀ w ∈ W', Writable code m₁ w.1 w.2)
    (cover : ∀ w ∈ W', (∃ u ∈ W, Within w u) ∨ ∃ r ∈ H.regions ++ H'.regions, Within w r.range) :
    HeapFrameW H W m m₂ H' := by
  have k := HeapFrameW.of_kept (H := H) (H' := H') (W := W) kb inj files sp wr cover
  refine ⟨fun x hx => (k.mappings x hx).trans (h.mappings x hx),
    fun x hx off out => (k.bytes x hx off out).trans (h.bytes x hx off out),
    ⟨k.files.1.trans h.files.1, fun p hp off hoff => ?_⟩, ?_⟩
  · rw [k.files.2 p (h.files.1 ▸ hp) off hoff]; exact h.files.2 p hp off hoff
  · obtain ⟨b, rfl⟩ := kb.eq
    exact h.kernel.backing b

/-! ## Expiries -/

open LinuxUserProofs.VM in
/-- The kernel facts survive an expiry. -/
theorem HeapSys.expiredKernel {k : KernelData} (h : HeapSys k) {file : OpenFileId} {opened : OpenFile}
    {state : Timerfd.State} {deadline : Deadline} (time : TimeState)
    (hf : k.openFiles.openFiles.get? file = some opened) (ht : opened.target = .timerfd state)
    (hd : state.timer = .armed deadline) : HeapSys (expiredKernel k file state deadline time) :=
  ⟨Musl.CallsReady.expiryKeeps k file opened state deadline time hf ht hd h.ready, h.space,
    ⟨h.allocated.files, h.allocated.mapped⟩, h.files, h.process⟩

open LinuxUserProofs.VM in
/-- A heap frame survives an expiry at its end. -/
theorem HeapFrameW.expiredKernel {H H' : HeapState} {W : List Range} {m m' : KernelData}
    (h : HeapFrameW H W m m' H') {file : OpenFileId} {opened : OpenFile}
    {state : Timerfd.State} {deadline : Deadline} (time : TimeState)
    (hf : m'.openFiles.openFiles.get? file = some opened) (ht : opened.target = .timerfd state)
    (hd : state.timer = .armed deadline) :
    HeapFrameW H W m (LinuxUserProofs.VM.expiredKernel m' file state deadline time) H' := by
  obtain ⟨maps, bytes, files, kk⟩ := h
  exact ⟨maps, bytes, files, kk.expiredKernel time hf ht hd⟩


section Expired

variable {k : KernelData} {file : OpenFileId} {state : Timerfd.State} {deadline : Deadline}
  {time : TimeState}

theorem space_expired :
    Memory.space (LinuxUserProofs.VM.expiredKernel k file state deadline time) = Memory.space k := rfl

theorem readable_expired {a : BitVec 64} {n : Nat} (h : Readable k a n) :
    Readable (LinuxUserProofs.VM.expiredKernel k file state deadline time) a n :=
  ⟨h.1, ProvableZdr.Llama2c.Accessible.of_space' space_expired h.2⟩

theorem writable_expired {code : CodeMap} {a : BitVec 64} {n : Nat} (h : Writable code k a n) :
    Writable code (LinuxUserProofs.VM.expiredKernel k file state deadline time) a n :=
  ⟨h.1, ProvableZdr.Llama2c.Accessible.of_space' space_expired h.2.1, fun x hx => ProvableZdr.Llama2c.Apart.of_space' space_expired (h.2.2 x hx)⟩

theorem HeapInv.expired {E : HeapEnv} {H : HeapState} (h : HeapInv E k H) :
    HeapInv E (LinuxUserProofs.VM.expiredKernel k file state deadline time) H :=
  ⟨h.1, ⟨fun f hf => ⟨readable_expired (h.2.1.fields f hf).1, (h.2.1.fields f hf).2⟩,
    fun r hr hk => ⟨readable_expired (h.2.1.rw r hr hk).1, writable_expired (h.2.1.rw r hr hk).2⟩,
    ⟨readable_expired h.2.1.ctxRW.1, writable_expired h.2.1.ctxRW.2⟩⟩,
    ⟨h.2.2.budget, h.2.2.noFile, h.2.2.regionsAnon, h.2.2.foreignMapped, h.2.2.brk⟩⟩

theorem AllInjective.expired (h : AllInjective k) :
    AllInjective (LinuxUserProofs.VM.expiredKernel k file state deadline time) :=
  h.of_space space_expired

theorem ErrnoOk.expired {E : HeapEnv} {tp : BitVec 64} (h : ErrnoOk E k tp) :
    ErrnoOk E (LinuxUserProofs.VM.expiredKernel k file state deadline time) tp :=
  ⟨readable_expired h.1, h.2.1, readable_expired h.2.2.1, writable_expired h.2.2.2⟩

end Expired

end ProvableZdr.Mallocng

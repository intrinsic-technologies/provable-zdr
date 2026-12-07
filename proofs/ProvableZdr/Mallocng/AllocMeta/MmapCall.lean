import ProvableZdr.Mallocng.AllocMeta.PageEffect
import ProvableZdr.Mallocng.AllocMeta.PathBrk34
import ProvableZdr.Mallocng.WrapperReply

/-!
# `alloc_meta`'s `__mmap` calls: the effects on the address space

`alloc_meta` maps with `PROT_NONE` only: the guard page after a first `brk` (block 39,
`MAP_FIXED`, one page at the old break) and the reserve (block 27, anywhere). An `mmap` effect on
the pages `[P, P + C)` (`PageEffect`) changes mappings only there, keeps the regions positive and
ordered, the program break and the backing of allocated pages, adds no writable page, and keeps
`Allocated`, `AllInjective` and `FilesApart`. The three effects: endpoint splits only
(`effect_split`), fresh `PROT_NONE` pages (`effect_fresh`) and an unmap (`effect_unmap`); the
guard's reply takes one of them (`guard_effect`).
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call AllInjective NumDisjoint ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.Basic.Space (Outside Allocated FilesApart RegionsOk)

/-- The guard's arguments: `MAP_ANONYMOUS|MAP_PRIVATE|MAP_FIXED`, one page at `b`, `PROT_NONE`. -/
abbrev guardArgs (b : BitVec 64) : Syscalls.Memory.Mmap.Arguments := ⟨b, 4096, 0, 0x32, -1, 0⟩

theorem guard_validate {sp : AddressSpace} {capFloor : Nat} {b : BitVec 64} (al : b.toNat % 4096 = 0)
    (hl : b.toNat + 4096 ≤ Syscalls.Memory.Range.taskSize) (cap : capFloor ≤ b.toNat) :
    Syscalls.Memory.Mmap.validate sp capFloor (guardArgs b) b.toNat = none := by
  have tsz : Syscalls.Memory.Range.taskSize = 2 ^ 47 - 4096 := rfl
  have bl : Syscalls.Memory.Range.byteLength (4096 : BitVec 64) = 4096 := rfl
  have lim : (guardArgs b).addressLimit = Syscalls.Memory.Range.taskSize := by
    simp [Syscalls.Memory.Mmap.Arguments.addressLimit, Syscalls.Memory.Mmap.Arguments.hasFlag,
      Syscalls.Memory.Mmap.Arguments.MAP_32BIT]
  have al' : b.toNat % BackingStore.pageSize = 0 := al
  have fixedOK : (guardArgs b).fixedAddressError? b.toNat = none := by
    have outside : ¬ (0 < 2 ^ 64 - b.toNat ∧ 2 ^ 64 - b.toNat ≤ Syscalls.Errno.MAX_ERRNO) := by
      change ¬ (0 < 2 ^ 64 - b.toNat ∧ 2 ^ 64 - b.toNat ≤ 4095)
      omega
    simp only [Syscalls.Memory.Mmap.Arguments.fixedAddressError?,dite_eq_right outside,ite_self]
  unfold Syscalls.Memory.Mmap.validate Syscalls.Memory.Mmap.validatePlacement
  simp only [bl, lim, al']
  simp [Syscalls.Memory.Mmap.Arguments.hasFlag, Syscalls.Memory.Mmap.Arguments.MAP_FIXED_NOREPLACE,
    Syscalls.Memory.Mmap.Arguments.mappingType, Syscalls.Memory.Mmap.Arguments.MAP_TYPE,
    Syscalls.Memory.Mmap.Arguments.MAP_PRIVATE, Syscalls.Memory.Mmap.Arguments.MAP_SHARED]
  simp [fixedOK,Nat.not_lt.mpr hl,Nat.not_lt.mpr cap,show ¬ Syscalls.Memory.Range.taskSize < 4096 from by decide]

/-- An `mmap` effect that leaves the kernel data as it was. -/
private theorem pageEffect_refl {s : KernelData} {t : Task} {sp : AddressSpace} (cur : s.currentTask? = some t)
    (found : s.space? t.space = some sp) (ok : RegionsOk sp) (alloc : Allocated s) (inj : AllInjective s)
    (files : FilesApart s) (P C : Nat) : PageEffect s s P C := by
  have hsp : s.currentSpace? = some sp := by simp only [KernelData.currentSpace?, cur, Option.bind_some, found]
  have msp : Memory.space s = sp := by simp only [Memory.space, hsp, Option.getD_some]
  exact ⟨⟨fun _ _ => rfl, fun _ _ _ _ => rfl, ⟨rfl, fun _ _ _ _ => rfl⟩, KernelKept.refl_of_space ⟨sp, hsp⟩⟩,
    ⟨sp, hsp, ok, by rw [msp], by rw [msp]; exact Nat.le_refl _⟩, alloc, inj, files⟩

/-- **The guard `mmap`'s effect**: on its page, every mapping kept (endpoint splits only), fresh
`PROT_NONE` pages, or none. -/
theorem guard_effect {s : KernelData} {t : Task} {sp : AddressSpace} (cur : s.currentTask? = some t)
    (found : s.space? t.space = some sp) (ok : RegionsOk sp) (alloc : Allocated s) (inj : AllInjective s)
    (files : FilesApart s) {b : BitVec 64} (al : b.toNat % 4096 = 0)
    (hl : b.toNat + 4096 ≤ Syscalls.Memory.Range.taskSize)
    (choice : Syscalls.Memory.Mmap.Choice sp s.placementFloor (guardArgs b) (.ofAnonymous (guardArgs b))) :
    PageEffect s (Syscalls.Memory.Mmap.effect s t.space sp (guardArgs b) choice).kernel (b.toNat / 4096) 1 ∧
    ((∀ x, (Memory.space (Syscalls.Memory.Mmap.effect s t.space sp (guardArgs b) choice).kernel).mappingAt? x =
        (Memory.space s).mappingAt? x) ∨
     (∀ x, ¬ Outside (b.toNat / 4096) 1 x → ∃ mp,
        (Memory.space (Syscalls.Memory.Mmap.effect s t.space sp (guardArgs b) choice).kernel).mappingAt? x =
          some mp ∧ (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous ∧
        ∀ q off, Memory.location (Memory.space
          (Syscalls.Memory.Mmap.effect s t.space sp (guardArgs b) choice).kernel) x = some (q, off) →
          s.backing.nextPage ≤ q) ∨
     (∀ x, ¬ Outside (b.toNat / 4096) 1 x →
        (Memory.space (Syscalls.Memory.Mmap.effect s t.space sp (guardArgs b) choice).kernel).mappingAt? x =
          none)) := by
  have pc : Syscalls.Memory.Range.pageCount (4096 : BitVec 64) = 1 := rfl
  have ps : BackingStore.pageSize = 4096 := rfl
  have off : ((0 : BitVec 64).toNat % BackingStore.pageSize != 0) = false := rfl
  have same := pageEffect_refl cur found ok alloc inj files (b.toNat / 4096) 1
  unfold Syscalls.Memory.Mmap.effect
  simp only [guardArgs, off, Bool.false_eq_true, ↓reduceIte]
  cases choice with
  | failed err =>
    have rep : (guardArgs b).replaces = true := by
      simp [Syscalls.Memory.Mmap.Arguments.replaces, Syscalls.Memory.Mmap.Arguments.hasFlag,
        Syscalls.Memory.Mmap.Arguments.MAP_FIXED, Syscalls.Memory.Mmap.Arguments.MAP_FIXED_NOREPLACE]
    simp only [Syscalls.Memory.Mmap.Choice.resolve]
    simp only [guardArgs] at rep
    cases hv : Syscalls.Memory.Mmap.validate sp s.capMmapFloor ⟨b, 4096, 0, 0x32, -1, 0⟩ b.toNat with
    | some e =>
      rw [ite_eq_right (by simp)]
      exact ⟨same, .inl fun _ => rfl⟩
    | none =>
      rw [ite_eq_left (by rw [rep]; rfl)]
      simp only [Syscalls.Effect.returning, pc, ps]
      obtain ⟨e, maps⟩ := effect_split cur found ok alloc inj files (b.toNat / 4096) 1
      exact ⟨e, .inl maps⟩
  | allocated a =>
    obtain ⟨addr, cand⟩ := a
    have ea : addr = b.toNat := by
      unfold Syscalls.Memory.Mmap.Arguments.Candidate at cand
      rw [if_pos (by simp [Syscalls.Memory.Mmap.Arguments.fixed, Syscalls.Memory.Mmap.Arguments.hasFlag,
        Syscalls.Memory.Mmap.Arguments.MAP_FIXED])] at cand
      exact cand
    subst ea
    simp only [Syscalls.Memory.Mmap.Choice.resolve]
    cases hv : Syscalls.Memory.Mmap.validate sp s.capMmapFloor ⟨b, 4096, 0, 0x32, -1, 0⟩ b.toNat with
    | some e => exact ⟨same, .inl fun _ => rfl⟩
    | none =>
      simp only [Syscalls.Memory.Mmap.install, Syscalls.Effect.returning,
        Syscalls.Memory.Mmap.Arguments.permissions, Syscalls.Memory.Mmap.Arguments.hasFlag,
        Syscalls.Memory.Mmap.Arguments.mappingType, Syscalls.Memory.Mmap.Arguments.MAP_TYPE,
        Syscalls.Memory.Mmap.Arguments.MAP_SHARED, Syscalls.Memory.Mmap.Arguments.MAP_GROWSDOWN,
        BitVec.reduceAnd, BitVec.reduceBEq, Bool.false_eq_true, ite_false, pc, ps]
      have pp : Syscalls.Memory.protectionPermissions 0 = ⟨false, false, false⟩ := by decide
      rw [pp]
      obtain ⟨e, fresh⟩ := effect_fresh cur found ok alloc inj files (b.toNat / 4096) 1
      exact ⟨e, .inr (.inl fresh)⟩
  | failedAfterUnmap err rep =>
    simp only [Syscalls.Memory.Mmap.Choice.resolve]
    cases hv : Syscalls.Memory.Mmap.validate sp s.capMmapFloor ⟨b, 4096, 0, 0x32, -1, 0⟩ b.toNat with
    | some e => exact ⟨same, .inl fun _ => rfl⟩
    | none =>
      simp only [Syscalls.Effect.returning, pc, ps]
      obtain ⟨e, un⟩ := effect_unmap cur found ok alloc inj files (b.toNat / 4096) 1
      exact ⟨e, .inr (.inr un)⟩

/-- The reserve's arguments: `MAP_PRIVATE|MAP_ANONYMOUS`, `len` bytes anywhere, `PROT_NONE`. -/
abbrev resArgs (len : BitVec 64) : Syscalls.Memory.Mmap.Arguments := ⟨0, len, 0, 0x22, -1, 0⟩

set_option maxHeartbeats 1000000 in
/-- **The reserve `mmap`'s effect**: nothing, with an error result, or fresh `PROT_NONE` pages at
an aligned address where the range was unmapped. -/
theorem reserve_effect {s : KernelData} {t : Task} {sp : AddressSpace} (cur : s.currentTask? = some t)
    (found : s.space? t.space = some sp) (ok : RegionsOk sp) (alloc : Allocated s) (inj : AllInjective s)
    (files : FilesApart s) (len : BitVec 64)
    (choice : Syscalls.Memory.Mmap.Choice sp s.placementFloor (resArgs len) (.ofAnonymous (resArgs len))) :
    ((Syscalls.Memory.Mmap.effect s t.space sp (resArgs len) choice).kernel = s ∧
      Musl.ErrorResult (Syscalls.Memory.Mmap.effect s t.space sp (resArgs len) choice).value) ∨
    (∃ addr, (Syscalls.Memory.Mmap.effect s t.space sp (resArgs len) choice).value = BitVec.ofNat 64 addr ∧
      addr % 4096 = 0 ∧ BackingStore.pageSize ≤ addr ∧ 0 < Syscalls.Memory.Range.byteLength len ∧
      addr + Syscalls.Memory.Range.byteLength len ≤ Syscalls.Memory.Range.taskSize ∧
      sp.Unmapped (addr / 4096) (Syscalls.Memory.Range.pageCount len) ∧
      PageEffect s (Syscalls.Memory.Mmap.effect s t.space sp (resArgs len) choice).kernel (addr / 4096)
        (Syscalls.Memory.Range.pageCount len) ∧
      ∀ x, ¬ Outside (addr / 4096) (Syscalls.Memory.Range.pageCount len) x → ∃ mp,
        (Memory.space (Syscalls.Memory.Mmap.effect s t.space sp (resArgs len) choice).kernel).mappingAt? x =
          some mp ∧ (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous ∧
        ∀ q off, Memory.location (Memory.space
          (Syscalls.Memory.Mmap.effect s t.space sp (resArgs len) choice).kernel) x = some (q, off) →
          s.backing.nextPage ≤ q) := by
  have ps : BackingStore.pageSize = 4096 := rfl
  have off : ((0 : BitVec 64).toNat % BackingStore.pageSize != 0) = false := rfl
  have rep : (resArgs len).replaces = false := by
    simp [Syscalls.Memory.Mmap.Arguments.replaces, Syscalls.Memory.Mmap.Arguments.hasFlag,
      Syscalls.Memory.Mmap.Arguments.MAP_FIXED, Syscalls.Memory.Mmap.Arguments.MAP_FIXED_NOREPLACE]
  have fx : (resArgs len).fixed = false := by
    simp [Syscalls.Memory.Mmap.Arguments.fixed, Syscalls.Memory.Mmap.Arguments.hasFlag,
      Syscalls.Memory.Mmap.Arguments.MAP_FIXED, Syscalls.Memory.Mmap.Arguments.MAP_FIXED_NOREPLACE]
  have lim : (resArgs len).addressLimit = Syscalls.Memory.Range.taskSize := by
    simp [Syscalls.Memory.Mmap.Arguments.addressLimit, Syscalls.Memory.Mmap.Arguments.hasFlag,
      Syscalls.Memory.Mmap.Arguments.MAP_32BIT]
  unfold Syscalls.Memory.Mmap.effect
  simp only [off, Bool.false_eq_true, ↓reduceIte]
  cases choice with
  | failed err =>
    left
    simp only [Syscalls.Memory.Mmap.Choice.resolve, rep, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Syscalls.Effect.returning]
    exact ⟨by first | rfl | trivial, (ProvableZdr.Llama2c.Basic.Space.errno_of_result err).1⟩
  | failedAfterUnmap err h => rw [rep] at h; cases h
  | allocated a =>
    obtain ⟨addr, cand⟩ := a
    simp only [Syscalls.Memory.Mmap.Choice.resolve]
    cases hv : Syscalls.Memory.Mmap.validate sp s.capMmapFloor (resArgs len) addr with
    | some e =>
      left
      simp only [Syscalls.Effect.returning]
      exact ⟨by first | rfl | trivial, (ProvableZdr.Llama2c.Basic.Space.errno_of_result e).1⟩
    | none =>
      right
      have placed : Syscalls.Memory.Mmap.validatePlacement sp s.capMmapFloor (resArgs len) addr = none := by
        unfold Syscalls.Memory.Mmap.validate at hv
        split at hv
        · cases hv
        · assumption
      unfold Syscalls.Memory.Mmap.validatePlacement at placed
      split at placed
      · cases placed
      rename_i hlen
      split at placed
      · cases placed
      rename_i hlim
      have pos : 0 < Syscalls.Memory.Range.byteLength len := by
        unfold Syscalls.Memory.Range.byteLength Syscalls.Memory.Range.pageCount BackingStore.pageCount
        simp only [beq_iff_eq] at hlen
        have : len.toNat ≠ 0 := fun h => hlen (BitVec.eq_of_toNat_eq h)
        unfold BackingStore.pageSize; omega
      have bound : Syscalls.Memory.Range.byteLength len ≤ Syscalls.Memory.Range.taskSize := by
        simpa only [lim,Nat.not_lt] using hlim
      unfold Syscalls.Memory.Mmap.Arguments.Candidate at cand
      rw [ite_eq_right (by rw [fx]; decide), lim, ite_eq_left ⟨pos,bound⟩] at cand
      have al : addr % 4096 = 0 := cand.2.1
      have hle : addr + Syscalls.Memory.Range.byteLength len ≤ Syscalls.Memory.Range.taskSize := cand.2.2.1
      have pp : Syscalls.Memory.protectionPermissions 0 = ⟨false, false, false⟩ := by decide
      simp only [Syscalls.Memory.Mmap.install, Syscalls.Effect.returning,
        Syscalls.Memory.Mmap.Arguments.permissions, Syscalls.Memory.Mmap.Arguments.hasFlag,
        Syscalls.Memory.Mmap.Arguments.mappingType, Syscalls.Memory.Mmap.Arguments.MAP_TYPE,
        Syscalls.Memory.Mmap.Arguments.MAP_SHARED, Syscalls.Memory.Mmap.Arguments.MAP_GROWSDOWN,
        BitVec.reduceAnd, BitVec.reduceBEq, Bool.false_eq_true, ite_false, ps, pp]
      obtain ⟨e, fresh⟩ := effect_fresh cur found ok alloc inj files (addr / 4096)
        (Syscalls.Memory.Range.pageCount len)
      have un := cand.2.2.2
      rw [ps] at un
      have floor : BackingStore.pageSize ≤ addr := Nat.le_trans (Nat.le_max_left _ _) cand.1
      exact ⟨addr, rfl, al, floor, pos, hle, un, e, fresh⟩

/-! ## Through `__mmap` -/

/-- The bytes an `alloc_meta` `__mmap` call writes outside the pages it changes: the return
address, `__mmap`'s frame and `errno`. -/
abbrev mmapWrites (c : HeapCall) : List ProvableZdr.Llama2c.Range :=
  [(c.call.rsp - BitVec.ofNat 64 48, 8), (c.call.rsp - BitVec.ofNat 64 112, 64), (errnoAddr c.tp, 4)]

/-- The trace of either alloc_meta mmap uses the wrapper's actual arguments,
    including on failure. The caller of block 39 supplies the old break. -/
theorem mmap_wrapper_siteReplies {c : HeapCall} {m : KernelData} {u : Regs} {retPc : BitVec 64} {o rs}
    (entry : m.current = c.call.mem.current) (site : HeapMmapSite u)
    (floor : (ProvableZdr.Llama2c.Musl.Mman.mmapArgs u).replaces = true → 0x419000 ≤ (ProvableZdr.Llama2c.Musl.Mman.mmapArgs u).addressHint.toNat)
    (post : ProvableZdr.Llama2c.Musl.Mman.mmapSpec.post ⟨u, memStore m (c.call.rsp - BitVec.ofNat 64 48) retPc⟩ o rs) :
    ∀ r ∈ rs, SiteReply c.E c.call.mem.current r := by
  have trace := site.siteReplies (E := c.E) (c := ⟨u, memStore m (c.call.rsp - BitVec.ofNat 64 48) retPc⟩) floor post
  obtain ⟨_,put⟩ := (KeptBytes.store m (c.call.rsp - BitVec.ofNat 64 48) retPc).eq
  have current : (memStore m (c.call.rsp - BitVec.ofNat 64 48) retPc).current = c.call.mem.current := by
    rw [put]; exact entry
  change ∀ r ∈ rs, SiteReply c.E (memStore m (c.call.rsp - BitVec.ofNat 64 48) retPc).current r at trace
  rw [current] at trace
  exact trace

set_option maxHeartbeats 4000000 in
/-- **An `alloc_meta` `__mmap` call, for the heap**: from the kernel data `m` it is called from
(the return address `retPc` stored at `rsp - 48`), given what the effect does (`heff`: the pages
`[P, P + C)` it changes, missing the writes and the code, and the facts `R` it leaves), the call's
memory and what it leaves. -/
theorem mmap_wrapper {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {m : KernelData} {u : Regs}
    {retPc : BitVec 64} (inj : AllInjective m) (sys : HeapSys m)
    (rw112 : Readable m (c.call.rsp - BitVec.ofNat 64 112) 64 ∧
      Writable c.E.code m (c.call.rsp - BitVec.ofNat 64 112) 64)
    (rw48 : Readable m (c.call.rsp - BitVec.ofNat 64 48) 8 ∧
      Writable c.E.code m (c.call.rsp - BitVec.ofNat 64 48) 8)
    (errno : ErrnoOk c.E m c.tp)
    (u4 : word u 4 = c.call.rsp - BitVec.ofNat 64 48) (u53 : word u 53 = c.tp)
    (entry : m.current = c.call.mem.current)
    (prot : (ProvableZdr.Llama2c.Musl.Mman.mmapArgs u).protection = 0 ∨ (ProvableZdr.Llama2c.Musl.Mman.mmapArgs u).protection = 3)
    (fd : (ProvableZdr.Llama2c.Musl.Mman.mmapArgs u).descriptor = -1) (offset : (ProvableZdr.Llama2c.Musl.Mman.mmapArgs u).offset = 0)
    (flags : (ProvableZdr.Llama2c.Musl.Mman.mmapArgs u).flags = 0x22 ∨ (ProvableZdr.Llama2c.Musl.Mman.mmapArgs u).flags = 0x32)
    {o : CFG.Output Value KernelData Reg.count} {rs : List (KernelState × Decision)}
    (notRefused : ¬ (rs = [] ∧ ProvableZdr.Llama2c.Musl.Mman.MmapRefused
      ⟨u, memStore m (c.call.rsp - BitVec.ofNat 64 48) retPc⟩ o))
    {R : Nat → Nat → BitVec 64 → KernelData → Prop}
    (heff : ∀ s raw value k', Allocated s → AllInjective s → FilesApart s →
      (∃ sp, s.currentSpace? = some sp ∧ RegionsOk sp) → s.backing.nextPage = m.backing.nextPage →
      Memory.space s = Memory.space m → s.fileSystem = m.fileSystem →
      (∀ b ∈ image.code, ∃ mp, (Memory.space m).mappingAt? b.1.toNat = some mp) →
      ProvableZdr.Llama2c.Musl.Mman.MmapRaw u raw → ProvableZdr.Llama2c.Musl.Mman.MmapOutcome s raw value k' →
      ∃ P C, PageEffect s k' P C ∧ R P C value k' ∧
        (∀ w ∈ mmapWrites c, ∀ i < w.2, Outside P C (w.1.toNat + i)) ∧
        (∀ x ∈ image.code, Outside P C x.1.toNat))
    (post : ProvableZdr.Llama2c.Musl.Mman.mmapSpec.post ⟨u, memStore m (c.call.rsp - BitVec.ofNat 64 48) retPc⟩ o rs) :
    (∀ r ∈ rs, HeapReply c.call.mem.current r) ∧
    ∃ P C value k', R P C value k' ∧
      word o.values 0 = (if Musl.ErrorResult (ProvableZdr.Llama2c.Musl.Mman.mmapFix u value) then -1
        else ProvableZdr.Llama2c.Musl.Mman.mmapFix u value) ∧ Memory.space o.store = Memory.space k' ∧
      CallMem m o.store (fun x => ¬ Outside P C x) (mmapWrites c) ∧
      (∃ sp, o.store.currentSpace? = some sp ∧ RegionsOk sp ∧
        sp.programBreak = (Memory.space m).programBreak ∧ spaceDataPages sp ≤ spaceDataPages (Memory.space m)) ∧
      o.store.backing.nextPage = k'.backing.nextPage ∧ AllInjective o.store ∧ HeapSys o.store ∧
      o.tag = some ⟨64, retPc⟩ ∧ word o.values 4 = c.call.rsp - 40 ∧ CalleeSavedKept u o.values := by
  have code := pre.code
  have hs := pre.stack.1
  unfold amDepth at hs
  have site : HeapMmapSite u := ⟨prot, flags, fd, offset⟩
  have witness := site.replies post
  obtain ⟨t, s₁, d, value, k', cur', hrs, -, call, ⟨raw, rawOk, outc⟩, ret, rax, -, -,
    ⟨m₄, k₀, kb₄, times₀, ph₀⟩, ⟨task, ph, W, found, inW, stored⟩, codeM⟩ := post.resolve_right notRefused
  generalize hz₀ : memStore m (c.call.rsp - BitVec.ofNat 64 48) retPc = z₀ at *
  change z₀.current = some t at cur'
  have kb : KeptBytes m z₀ [(c.call.rsp - BitVec.ofNat 64 48, 8)] := hz₀ ▸ KeptBytes.store m _ _
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  obtain ⟨t1, ee, e1, ta, ea⟩ := tls_nums pre
  -- the kernel data at the syscall
  obtain ⟨sp, hsp, ok⟩ := sys.space
  have msp : Memory.space m = sp := by simp only [Memory.space, hsp, Option.getD_some]
  obtain ⟨b₀, hb₀⟩ := kb.eq
  have hsp₀ : z₀.currentSpace? = some sp := by rw [hb₀]; exact hsp
  have inj₀ : AllInjective z₀ := inj.of_space kb.space
  have sys₀ : HeapSys z₀ := HeapSys.of_kept sys kb
  have e112 : word u 4 - BitVec.ofNat 64 64 = c.call.rsp - BitVec.ofNat 64 112 := by
    rw [u4, BitVec.sub_sub]; rfl
  have fr : Musl.wrapperFrame u ProvableZdr.Llama2c.Musl.Mman.mmapDepth = (c.call.rsp - BitVec.ofNat 64 112, 64) := by
    unfold Musl.wrapperFrame ProvableZdr.Llama2c.Musl.Mman.mmapDepth; exact Prod.ext e112 rfl
  have w112₀ : Writable c.E.code z₀ (c.call.rsp - BitVec.ofNat 64 112) 64 := by
    rw [← hz₀]; exact rw112.2.memStore _ _
  have kb₄' : KeptBytes z₀ m₄ [(c.call.rsp - BitVec.ofNat 64 112, 64)] := fr ▸ kb₄
  obtain ⟨b₄, hb₄⟩ := kb₄'.eq
  have hsp₄ : m₄.currentSpace? = some sp := by rw [hb₄]; exact hsp₀
  have m₁ := TimersExpired.memory times₀
  have cur₄ : m₄.current = some t := by rw [hb₄]; exact cur'
  have curk₀ : k₀.current = some t := m₁.2.2.1.trans cur₄
  have m₂ := PhaseChanged.memory ph₀ curk₀
  have hsp₁ : s₁.external.currentSpace? = some sp := m₂.1.trans (m₁.1.trans hsp₄)
  have ms₁ : Memory.space s₁.external = Memory.space m := by
    rw [msp]; simp only [Memory.space, hsp₁, Option.getD_some]
  have bks₁ : s₁.external.backing.nextPage = m.backing.nextPage := by
    rw [m₂.2, m₁.2.1, kb₄'.nextPage, kb.nextPage]
  have cmA := CallMem.of_kept (code := c.E.code) kb inj sys.files ⟨sp, hsp⟩ (fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact rw48.2) (fun _ => False)
  have cmA' := CallMem.of_kept (code := c.E.code) kb₄' inj₀ sys₀.files ⟨sp, hsp₀⟩ (fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact w112₀) (fun _ => False)
  have cmB := CallMem.of_timers times₀ ⟨sp, hsp₄⟩ (fun _ => False) []
  have cmC := CallMem.of_phase ph₀ curk₀ (fun _ => False) []
  have cm₁ := ((cmA.trans cmA').trans cmB).trans cmC
  have fss₁ : s₁.external.fileSystem = m.fileSystem := cm₁.files.1
  have locs₁ : ∀ x, Memory.location (Memory.space s₁.external) x = Memory.location (Memory.space m) x :=
    fun x => by rw [ms₁]
  have alloc₁ : Allocated s₁.external := allocated_of_view sys.allocated locs₁ bks₁ fss₁
  have inj₁ : AllInjective s₁.external := inj.of_space ms₁
  have files₁ : FilesApart s₁.external := fun x mp q hm hw hb => by
    rw [fss₁]; rw [ms₁] at hm; exact sys.files x mp q hm hw hb
  -- the effect
  obtain ⟨P, C, eff, hR, outW, outCode⟩ := heff s₁.external raw value k' alloc₁ inj₁ files₁
    ⟨sp, hsp₁, ok⟩ bks₁ ms₁ fss₁ (fun b hb => by rw [← hz₀, space_memStore] at codeM; exact codeM b hb)
    rawOk outc
  have cmA₂ := CallMem.of_kept (code := c.E.code) kb inj sys.files ⟨sp, hsp⟩ (fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact rw48.2) (fun x => ¬ Outside P C x)
  have cmA₂' := CallMem.of_kept (code := c.E.code) kb₄' inj₀ sys₀.files ⟨sp, hsp₀⟩ (fun w hw => by
    rw [List.mem_singleton] at hw; subst hw; exact w112₀) (fun x => ¬ Outside P C x)
  have cmB₂ := CallMem.of_timers times₀ ⟨sp, hsp₄⟩ (fun x => ¬ Outside P C x) []
  have cmC₂ := CallMem.of_phase ph₀ curk₀ (fun x => ¬ Outside P C x) []
  have curs₁ : s₁.external.current = some t := by
    obtain ⟨_, _, _, _, _, hh⟩ := ph₀; rw [hh]; exact curk₀
  have curk' : k'.current = some t := eff.cm.kernel.current.trans curs₁
  have cmE := CallMem.of_setPhase curk' found ph (fun x => ¬ Outside P C x) []
  have cm₂ := (((((cmA₂.trans cmA₂').trans cmB₂).trans cmC₂).trans eff.cm).trans cmE).mono
    (Chg' := fun x => ¬ Outside P C x) (fun x hx => by simp only [or_self] at hx; exact hx) (fun x hx => hx)
  generalize hk'' : k'.setTask t { task with phase := ph } = k'' at stored cm₂ cmE
  obtain ⟨sp', cs', ok', pb', wp'⟩ := eff.space
  have spk'' : Memory.space k'' = Memory.space k' := by
    rw [← hk'']; unfold Memory.space
    rw [currentSpace_setTask k' t task { task with phase := ph } curk' found rfl]
  have csk'' : k''.currentSpace? = some sp' := by
    rw [← hk'', currentSpace_setTask k' t task { task with phase := ph } curk' found rfl]; exact cs'
  have injk'' : AllInjective k'' := eff.inj.of_space spk''
  have fsk'' : k''.fileSystem = k'.fileSystem := by rw [← hk'']; rfl
  have filesk'' : FilesApart k'' := fun x mp q hm hw hb => by
    rw [fsk'']; rw [spk''] at hm; exact eff.files x mp q hm hw hb
  -- the wrapper's stores
  have ld_tp : memLoad z₀ c.tp 64 = c.tp := by
    rw [kb.load_disj inj (by omega) (fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      refine ⟨rw48.1.1, ?_⟩
      simp only [NumDisjoint]; rw [t48]; omega)]
    exact errno.2.1
  have slot : Musl.errnoSlotOf u z₀ = errnoAddr c.tp := by
    unfold Musl.errnoSlotOf Musl.errnoSlot
    change memLoad z₀ (word u 53) 64 + 0x34 = _
    rw [u53, ld_tp]; rfl
  have nc : ∀ x ∈ c.E.code, ¬ ¬ Outside P C x.1.toNat := fun x hx hn => hn (outCode x (code ▸ hx))
  have wrFrame : Writable c.E.code k'' (c.call.rsp - BitVec.ofNat 64 112) 64 :=
    writable_through cm₂ rw112.2 (fun i hi hn => hn (outW (c.call.rsp - BitVec.ofNat 64 112, 64) (by simp) i hi)) nc
  have wrErr : Writable c.E.code k'' (errnoAddr c.tp) 4 :=
    writable_through cm₂ errno.2.2.2 (fun i hi hn => hn (outW (errnoAddr c.tp, 4) (by simp) i hi)) nc
  have wrW : ∀ w ∈ W, Writable c.E.code k'' w.1 w.2 := by
    intro w hw
    obtain ⟨a, ha, h1, h2⟩ := inW w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [fr] at h1 h2; exact wrFrame.sub h1 h2
    · rw [slot] at h1 h2; exact wrErr.sub h1 h2
  have cmF := CallMem.of_stored stored injk'' filesk'' ⟨sp', csk''⟩ wrW (fun x => ¬ Outside P C x)
  have cm := (cm₂.trans cmF).mono (Chg' := fun x => ¬ Outside P C x)
    (fun x hx => by simp only [or_self] at hx; exact hx) (fun x hx => hx)
  obtain ⟨k₃, kb₃, times₃⟩ := stored
  have m₃ := TimersExpired.memory times₃
  have spo : Memory.space o.store = Memory.space k'' := by
    rw [← kb₃.space]; unfold Memory.space; rw [m₃.1]
  have cso : o.store.currentSpace? = some sp' := by
    rw [m₃.1]; obtain ⟨b, hb⟩ := kb₃.eq; rw [hb]; exact csk''
  have npo : o.store.backing.nextPage = k'.backing.nextPage := by
    rw [m₃.2.1, kb₃.nextPage, ← hk'']; rfl
  have injo : AllInjective o.store := injk''.of_space (spo.trans rfl)
  have fso : o.store.fileSystem = k'.fileSystem := cmF.files.1.trans fsk''
  have cmo : CallMem m o.store (fun x => ¬ Outside P C x) (mmapWrites c) := by
    refine cm.mono (fun x hx => hx) ?_
    intro x hx w hw hin
    simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or, or_assoc] at hw
    rcases hw with rfl | rfl | hw
    · exact hx _ (by simp) hin
    · exact hx _ (by simp) hin
    · obtain ⟨a, ha, h1, h2⟩ := inW w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [fr] at h1 h2
        exact hx (c.call.rsp - BitVec.ofNat 64 112, 64) (by simp) ⟨by dsimp only at h1 ⊢; omega,
          by dsimp only at h2 ⊢; omega⟩
      · rw [slot] at h1 h2
        exact hx (errnoAddr c.tp, 4) (by simp) ⟨by dsimp only at h1 ⊢; omega,
          by dsimp only at h2 ⊢; omega⟩
  refine ⟨?_, P, C, value, k', hR, rax, spo.trans spk'', cmo, ⟨sp', cso, ok', by rw [pb', ms₁], by rw [← ms₁]; exact wp'⟩,
    npo, injo, ⟨Musl.CallsReady.of_kernelKept sys.ready cmo.kernel, ⟨sp', cso, ok'⟩, ?_, ?_,
      cmo.kernel.currentProcess ▸ sys.process⟩, ?_, ?_, ck_of_keep (fun _ _ _ _ _ _ => rfl) ret.2.2⟩
  · have current : z₀.current = c.call.mem.current := by rw [hb₀]; exact entry
    exact current ▸ witness
  · exact allocated_of_view eff.alloc (fun x => by rw [spo, spk'']) npo fso
  · intro x mp q hm hw hb; rw [fso]; rw [spo, spk''] at hm; exact eff.files x mp q hm hw hb
  · rw [ret.1]; congr 2
    change memLoad z₀ (word u 4) 64 = _
    rw [u4, ← hz₀, memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ (by rw [← code]; exact rw48.2)]
  · rw [ret.2.1]; change word u 4 + 8 = _; rw [u4]; exact sub48_add8 _

/-- **`__mmap`'s entry** for an `alloc_meta` call, from the kernel data before the return address
is stored. -/
theorem mmap_entry {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {m : KernelData} {u : Regs}
    {retPc : BitVec 64} (inj : AllInjective m) (ready : Musl.CallsReady m)
    (rw112 : Readable m (c.call.rsp - BitVec.ofNat 64 112) 64 ∧
      Writable c.E.code m (c.call.rsp - BitVec.ofNat 64 112) 64)
    (rw48 : Readable m (c.call.rsp - BitVec.ofNat 64 48) 8 ∧
      Writable c.E.code m (c.call.rsp - BitVec.ofNat 64 48) 8)
    (errno : ErrnoOk c.E m c.tp) (u4 : word u 4 = c.call.rsp - BitVec.ofNat 64 48) (u53 : word u 53 = c.tp)
    (rlow : retPc.toNat < Memory.userLimit) :
    Musl.WrapperEntry image.code u (memStore m (c.call.rsp - BitVec.ofNat 64 48) retPc)
      ProvableZdr.Llama2c.Musl.Mman.mmapDepth := by
  have code := pre.code
  have hs := pre.stack.1
  unfold amDepth at hs
  generalize hz₀ : memStore m (c.call.rsp - BitVec.ofNat 64 48) retPc = z₀
  have kb : KeptBytes m z₀ [(c.call.rsp - BitVec.ofNat 64 48, 8)] := hz₀ ▸ KeptBytes.store m _ _
  have inj₀ : AllInjective z₀ := inj.of_space kb.space
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have e112 : word u 4 - BitVec.ofNat 64 64 = c.call.rsp - BitVec.ofNat 64 112 := by
    rw [u4, BitVec.sub_sub]; rfl
  have fr : Musl.wrapperFrame u ProvableZdr.Llama2c.Musl.Mman.mmapDepth = (c.call.rsp - BitVec.ofNat 64 112, 64) := by
    unfold Musl.wrapperFrame ProvableZdr.Llama2c.Musl.Mman.mmapDepth; exact Prod.ext e112 rfl
  obtain ⟨t1, ee, e1, ta, ea⟩ := tls_nums pre
  have r48 := rw48.1.1
  have ld_tp : memLoad z₀ c.tp 64 = c.tp := by
    rw [kb.load_disj inj (by omega) (fun w hw => by
      rw [List.mem_singleton] at hw; subst hw
      refine ⟨rw48.1.1, ?_⟩
      simp only [NumDisjoint]; rw [t48]; omega)]
    exact errno.2.1
  have slot : Musl.errnoSlotOf u z₀ = errnoAddr c.tp := by
    unfold Musl.errnoSlotOf Musl.errnoSlot
    change memLoad z₀ (word u 53) 64 + 0x34 = _
    rw [u53, ld_tp]; rfl
  obtain ⟨b, hb⟩ := kb.eq
  refine ⟨?_, code_low, ?_, ?_, ?_, fun x y _ _ ne cell => inj₀ x y trivial trivial ne cell, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb]; exact callsReady_spaces ready m.spaces b
  · change Readable z₀ (word u 4) 8; rw [u4]; exact kb.readable rw48.1
  · change (memLoad z₀ (word u 4) 64).toNat < _
    rw [u4, ← hz₀, memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ (by rw [← code]; exact rw48.2)]
    exact rlow
  · rw [fr]; exact ⟨by rw [← code]; exact kb.writable rw112.2, kb.readable rw112.1⟩
  · change Readable z₀ (word u 53) 8; rw [u53]; exact kb.readable errno.1
  · change Apart z₀ (word u 53) 8 (Musl.wrapperFrame u ProvableZdr.Llama2c.Musl.Mman.mmapDepth).1 (ProvableZdr.Llama2c.Musl.Mman.mmapDepth + 8)
    rw [u53, fr]
    exact inj₀.apart t1 (by rw [t112]; simp only [ProvableZdr.Llama2c.Musl.Mman.mmapDepth]; omega)
      (by simp only [NumDisjoint, t112, ProvableZdr.Llama2c.Musl.Mman.mmapDepth]; omega)
  · rw [slot, ← code]; exact kb.writable errno.2.2.2
  · change Apart z₀ (Musl.errnoSlotOf u z₀) 4 (Musl.wrapperFrame u ProvableZdr.Llama2c.Musl.Mman.mmapDepth).1
      (ProvableZdr.Llama2c.Musl.Mman.mmapDepth + 8)
    rw [slot, fr]
    exact inj₀.apart e1 (by rw [t112]; simp only [ProvableZdr.Llama2c.Musl.Mman.mmapDepth]; omega)
      (by simp only [NumDisjoint, t112, ProvableZdr.Llama2c.Musl.Mman.mmapDepth]; omega)
  · change Apart z₀ (word u 53) 8 (Musl.errnoSlot z₀ (word u 53)) 4
    rw [show Musl.errnoSlot z₀ (word u 53) = errnoAddr c.tp from slot, u53]
    exact inj₀.apart t1 e1 (by simp only [NumDisjoint, ee]; omega)

/-! ## The heap after new regions -/

/-- `HeapData` but the break: what a new range of regions keeps before `ctx.brk` is stored. -/
structure HeapPages (E : HeapEnv) (m : KernelData) (H : HeapState) : Prop where
  budget : spaceDataPages (Memory.space m) ≤ H.dataBase + H.dataPages
  noFile : ∀ r ∈ H.regions, ∀ x, r.base.toNat ≤ x → x < r.base.toNat + r.len →
    ∀ p off, Memory.location (Memory.space m) x = some (p, off) → p ∉ m.fileSystem.pages
  regionsAnon : ∀ r ∈ H.regions, ∀ x, r.base.toNat ≤ x → x < r.base.toNat + r.len →
    ∃ mp, (Memory.space m).mappingAt? x = some mp ∧ (∃ q, mp.backing = some q) ∧
      mp.kind = .privateAnonymous
  foreignMapped : RangesMapped m E.foreign

theorem HeapPages.of_kept {E : HeapEnv} {m m' : KernelData} {W : List ProvableZdr.Llama2c.Range} {H : HeapState}
    (h : HeapPages E m H) (kb : KeptBytes m m' W) : HeapPages E m' H := by
  obtain ⟨b, rfl⟩ := kb.eq
  exact ⟨h.budget, h.noFile, h.regionsAnon, h.foreignMapped⟩

/-- A call's changes outside `Chg'` that are unmapped before and after change nothing. -/
theorem CallMem.shrink {z z' : KernelData} {Chg Chg' : Nat → Prop} {W : List ProvableZdr.Llama2c.Range}
    (cm : CallMem z z' Chg W)
    (h : ∀ x, Chg x → ¬ Chg' x →
      (Memory.space z').mappingAt? x = none ∧ (Memory.space z).mappingAt? x = none) :
    CallMem z z' Chg' W := by
  refine ⟨fun x hx => ?_, fun x lx hx out => ?_, cm.files, cm.kernel⟩
  · by_cases hc : Chg x
    · rw [(h x hc hx).1, (h x hc hx).2]
    · exact cm.maps x hc
  · by_cases hc : Chg x.toNat
    · rw [memByte_kernel _ _ lx, memByte_kernel _ _ lx]
      simp only [Memory.byte, Memory.location, AddressSpace.resolve, (h _ hc hx).1, (h _ hc hx).2,
        Option.bind_none, Option.map_none]
    · exact cm.bytes x lx hc out

/-- Bytes apart from the stack window and `errno` are apart from an `alloc_meta` `__mmap`'s
writes. -/
theorem outside_mmapWrites {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {w : ProvableZdr.Llama2c.Range}
    (hwin : NumDisjoint w (amScratchBase c, amDepth + 8)) (herr : NumDisjoint w (errnoAddr c.tp, 4)) :
    ∀ i < w.2, OutsideAll (mmapWrites c) (w.1.toNat + i) := by
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  simp only [NumDisjoint, tb, amDepth] at hwin herr
  intro i hi u hu hin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> dsimp only at hin <;> (try rw [t48] at hin) <;>
    (try rw [t112] at hin) <;> omega

set_option maxHeartbeats 4000000 in
/-- **The heap after new regions in a fresh range** `[lo, hi)` (unmapped at block 16), made by
calls whose memory is `CallMem` with changes in the new regions and an `__mmap`'s writes: the heap
with them in memory, its pages but the break, `errno`, and the frame of the calls so far. -/
theorem new_heap {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z zf : KernelData} (h : AtNew c Hm v z) {lo hi : Nat}
    (codeOut : ∀ x ∈ c.E.code, ¬ (lo ≤ x.1.toNat ∧ x.1.toNat < hi))
    {N : List Region} (nIn : ∀ r ∈ N, lo ≤ r.base.toNat ∧ r.base.toNat + r.len ≤ hi)
    (cm : CallMem z zf (fun x => ∃ r ∈ N, InRange r.range x) (mmapWrites c))
    (was : ∀ x, lo ≤ x → x < hi → (Memory.space z).mappingAt? x = none)
    (mappedN : ∀ r ∈ N, ∀ x, InRange r.range x → ∃ mp, (Memory.space zf).mappingAt? x = some mp ∧
      (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous)
    (locN : ∀ r ∈ N, ∀ x, InRange r.range x → ∀ q off,
      Memory.location (Memory.space zf) x = some (q, off) → z.backing.nextPage ≤ q)
    (rwN : ∀ r ∈ N, r.kind.isRW = true → Readable zf r.base r.len ∧ Writable c.E.code zf r.base r.len)
    {extra : Nat} (wp : spaceDataPages (Memory.space zf) ≤
      spaceDataPages (Memory.space z) + (N.map Region.dataPages).sum + extra) :
    HeapMem c.E zf { Hm with regions := Hm.regions ++ N } ∧
    HeapPages c.E zf { Hm with regions := Hm.regions ++ N, spent := Hm.spent + extra } ∧
    ErrnoOk c.E zf c.tp ∧
    HeapFrameW c.H (amWrites c) c.call.mem zf { Hm with regions := Hm.regions ++ N } ∧
      AmBytes c.H c.call.mem zf ∧ AmPlacement c.H c.call.mem (Hm.regions ++ N) := by
  have code := pre.code
  have hwl := h.wf.layout
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  have t48 : (c.call.rsp - BitVec.ofNat 64 48).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have t112 : (c.call.rsp - BitVec.ofNat 64 112).toNat = c.call.rsp.toNat - 112 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have unch : ∀ x, (Memory.space z).mappingAt? x ≠ none → ¬ ∃ r ∈ N, InRange r.range x := by
    rintro x hx ⟨r, hr, hin⟩
    obtain ⟨l, u⟩ := nIn r hr
    unfold InRange at hin; dsimp only [Region.range] at hin
    exact hx (was x (by omega) (by omega))
  have offR : ∀ {a : BitVec 64} {n : Nat}, Readable z a n → ∀ i < n, ¬ ∃ r ∈ N, InRange r.range (a.toNat + i) :=
    fun hr i hi => unch _ (mapped_of_readable hr i hi)
  have offCode : ∀ x ∈ c.E.code, ¬ ∃ r ∈ N, InRange r.range x.1.toNat := by
    rintro x hx ⟨r, hr, hin⟩
    obtain ⟨l, u⟩ := nIn r hr
    unfold InRange at hin; dsimp only [Region.range] at hin
    exact codeOut x hx ⟨by omega, by omega⟩
  have sw := pre.scratchApart (amScratchBase c, amDepth + 8) (by simp)
  have se := pre.scratchApart (errnoAddr c.tp, 4) (by simp)
  have fOut : ∀ f ∈ Hm.fields, ∀ i < f.width, OutsideAll (mmapWrites c) (f.addr.toNat + i) := by
    intro f hf
    have hf' : f ∈ ({ Hm with ctx := Hm.ctx } : HeapState).fields := hf
    have key : NumDisjoint f.range (amScratchBase c, amDepth + 8) ∧ NumDisjoint f.range (errnoAddr c.tp, 4) := by
      rcases fields_withCtx' Hm.ctx (.inl rfl) hf' with hc | hw
      · have wc := ctxField_within hc
        exact ⟨NumDisjoint.within wc ⟨Nat.le_refl _, Nat.le_refl _⟩ sw.1.symm,
          NumDisjoint.within wc ⟨Nat.le_refl _, Nat.le_refl _⟩ se.1.symm⟩
      · exact ⟨fieldsWithout_apart_range hwl (fun r hr => h.apart _ (by simp) r hr) sw.2.2 hw,
          fieldsWithout_apart_range hwl (fun r hr => h.apart _ (by simp) r hr) se.2.2 hw⟩
    exact outside_mmapWrites pre key.1 key.2
  have nc : ∀ x ∈ c.E.code, ¬ (fun x => ∃ r ∈ N, InRange r.range x) x.1.toNat := offCode
  have fsz : zf.fileSystem = z.fileSystem := cm.files.1
  have hfiles := h.sys.allocated.files
  obtain ⟨t1, ee, e1, ta, ea⟩ := tls_nums pre
  have tpOut : ∀ i < 8, OutsideAll (mmapWrites c) (c.tp.toNat + i) :=
    outside_mmapWrites pre (w := (c.tp, 8)) pre.tlsApart.1 (by simp only [NumDisjoint]; omega)
  refine ⟨⟨fun f hf => cm_holds cm (h.mem.fields f hf) (offR (h.mem.fields f hf).1) (fOut f hf),
      fun r hr hrw => ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, h.bytes.trans (protected_call pre cm (fun w hw i hi =>
      ⟨offR (h.readProtected hw) i hi, outside_mmapWrites pre (protected_scratch pre hw).1
        (protected_scratch pre hw).2 i hi⟩)), h.placement.appendFresh h.sofar (fun r hr x left right => by
      obtain ⟨rl,rr⟩ := nIn r hr
      exact was x (by omega) (by omega))⟩
  · rcases List.mem_append.1 hr with hr' | hr'
    · obtain ⟨hrd, hwr⟩ := h.mem.rw r hr' hrw
      exact ⟨cm_readable cm hrd (offR hrd), writable_through cm hwr (offR hrd) nc⟩
    · exact rwN r hr' hrw
  · obtain ⟨hrd, hwr⟩ := h.mem.ctxRW
    exact ⟨cm_readable cm hrd (offR hrd), writable_through cm hwr (offR hrd) nc⟩
  · have b0 := h.data.budget
    show spaceDataPages (Memory.space zf) ≤ Hm.dataBase +
      (((Hm.regions ++ N).map Region.dataPages).sum + (Hm.spent + extra))
    rw [List.map_append, List.sum_append]
    unfold HeapState.dataPages at b0
    omega
  · intro r hr x h1 h2 q o hq
    rw [fsz]
    rcases List.mem_append.1 hr with hr' | hr'
    · obtain ⟨mp, hmp, -⟩ := h.data.regionsAnon r hr' x h1 h2
      have ux := unch x (by rw [hmp]; exact Option.some_ne_none _)
      rw [show Memory.location (Memory.space zf) x = Memory.location (Memory.space z) x by
        simp only [Memory.location, AddressSpace.resolve, cm.maps x ux]] at hq
      exact h.data.noFile r hr' x h1 h2 q o hq
    · have hn := locN r hr' x ⟨h1, h2⟩ q o hq
      exact fun hin => absurd (hfiles q hin) (Nat.not_lt.2 hn)
  · intro r hr x h1 h2
    rcases List.mem_append.1 hr with hr' | hr'
    · obtain ⟨mp, hmp, hbk, hk⟩ := h.data.regionsAnon r hr' x h1 h2
      have ux := unch x (by rw [hmp]; exact Option.some_ne_none _)
      exact ⟨mp, by rw [cm.maps x ux]; exact hmp, hbk, hk⟩
    · exact mappedN r hr' x ⟨h1, h2⟩
  · intro x hx
    refine ⟨(h.data.foreignMapped x hx).1, fun i hi => ?_⟩
    have m := (h.data.foreignMapped x hx).2 i hi
    rw [cm.maps _ (unch _ m)]; exact m
  · refine ⟨cm_readable cm h.errno.1 (offR h.errno.1), ?_,
      cm_readable cm h.errno.2.2.1 (offR h.errno.2.2.1),
      writable_through cm h.errno.2.2.2 (offR h.errno.2.2.1) nc⟩
    rw [cm_load cm (by have := h.errno.1.1; omega) (fun i hi => offR h.errno.1 i (by omega))
      (fun i hi => tpOut i (by omega))]
    exact h.errno.2.1
  · refine h.sofar.then_call cm (fun x ⟨r, hr, hin⟩ => ⟨r, List.mem_append_right _ (List.mem_append_right _ hr), hin⟩)
      ?_ (fun r hr x hin => ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩)
    intro w hw x hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    left
    rcases hw with rfl | rfl | rfl
    · refine ⟨(amScratchBase c, amDepth), by simp [amWrites], ?_⟩
      unfold InRange at hin ⊢; dsimp only at hin ⊢; rw [t48] at hin; rw [tb]; unfold amDepth; omega
    · refine ⟨(amScratchBase c, amDepth), by simp [amWrites], ?_⟩
      unfold InRange at hin ⊢; dsimp only at hin ⊢; rw [t112] at hin; rw [tb]; unfold amDepth; omega
    · exact ⟨(errnoAddr c.tp, 4), by simp [amWrites], hin⟩

/-- **What an unmapped range at block 16 misses** (`AtNew.pageApart` for any length). -/
theorem AtNew.rangeApart {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState}
    {v : Regs} {z : KernelData} (h : AtNew c Hm v z) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (un : ∀ j < n, (Memory.space z).mappingAt? (b.toNat + j) = none) :
    (∀ r ∈ Hm.regions, NumDisjoint r.range (b, n)) ∧
    (∀ f ∈ Hm.fieldsWithout [], NumDisjoint f.range (b, n)) ∧
    (∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range (b, n)) ∧
    (∀ x ∈ c.E.foreign, NumDisjoint (b, n) x) ∧
    NumDisjoint (b, n) (ctxAddr, ctxSize) ∧
    NumDisjoint (b, n) (amScratchBase c, amDepth + 8) ∧ NumDisjoint (c.tp, 8) (b, n) ∧
    NumDisjoint (errnoAddr c.tp, 4) (b, n) := by
  have apartP : ∀ {a : BitVec 64} {k : Nat}, 0 < k →
      (∀ i < k, (Memory.space z).mappingAt? (a.toNat + i) ≠ none) → NumDisjoint (a, k) (b, n) :=
    fun hk ha => disjoint_of_unmapped ha un hk hn
  have regA : ∀ r ∈ Hm.regions, NumDisjoint r.range (b, n) := by
    intro r hr
    refine apartP (h.wf.regionsPos r hr) fun i hi => ?_
    obtain ⟨mp, hmp, -⟩ := h.data.regionsAnon r hr (r.base.toNat + i) (by omega) (by omega)
    rw [hmp]; exact Option.some_ne_none _
  have stA : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range (b, n) := by
    intro f hf
    have hfH : f ∈ Hm.fields := by
      unfold HeapState.fields
      simp only [List.mem_append] at hf ⊢
      rcases hf with h' | h' <;> simp only [h', true_or, or_true]
    exact apartP (static_width_pos f hf) (mapped_of_readable (h.mem.fields f hfH).1)
  have hs := pre.stack.1
  unfold amDepth at hs
  have tb : (amScratchBase c).toNat = c.call.rsp.toNat - 256 := ProvableZdr.Llama2c.rsp_sub_toNat hs
  refine ⟨regA, fun f hf => fields_apart_of h.wf.layout regA stA hf, stA, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · exact (apartP (h.data.foreignMapped x hx).1 (h.data.foreignMapped x hx).2).symm
  · exact (apartP (by unfold ctxSize; decide) (mapped_of_readable h.mem.ctxRW.1)).symm
  · refine (apartP (by unfold amDepth; decide) fun i hi => ?_).symm
    by_cases hi' : i < amDepth
    · exact mapped_of_readable h.win.1 i hi'
    · unfold amDepth at hi hi'
      have := mapped_of_readable h.frame.ret.1 (i - 256) (by omega)
      rwa [show c.call.rsp.toNat + (i - 256) = (amScratchBase c).toNat + i by omega] at this
  · exact apartP (by decide) (mapped_of_readable h.errno.1)
  · exact apartP (by decide) (mapped_of_readable h.errno.2.2.1)

/-- **The heap with new regions in an unmapped range is well formed**, the new area at `p`. -/
theorem newRegs_wf {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {Hm : HeapState} {v : Regs}
    {z : KernelData} (h : AtNew c Hm v z) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hlo : 0x419000 ≤ b.toNat) (hhi : b.toNat + n ≤ AddressSpace.userAddressLimit)
    (un : ∀ j < n, (Memory.space z).mappingAt? (b.toNat + j) = none)
    {N : List Region} (nIn : ∀ r ∈ N, b.toNat ≤ r.base.toNat ∧ r.base.toNat + r.len ≤ b.toNat + n)
    (nPos : ∀ r ∈ N, 0 < r.len) (nDisj : N.Pairwise fun r r' => NumDisjoint r.range r'.range)
    {p : BitVec 64} (hp : p.toNat % 4096 = 0) {prov : Prov} (hreg : ⟨p, 4096, prov, .metaArea⟩ ∈ N)
    {brk' : BitVec 64} (hbrk : brk'.toNat % 4096 = 0) :
    HeapWF c.E (linkArea Hm p (Hm.regions ++ N) 0 (p + 4096) brk') := by
  obtain ⟨regA, -, stA, foA, ctA, -, -, -⟩ := h.rangeApart pre hn un
  have code := pre.code
  have win : ∀ r ∈ N, Within r.range (b, n) := fun r hr =>
    ⟨(nIn r hr).1, by dsimp only [Region.range]; exact (nIn r hr).2⟩
  refine HeapWF.linkArea h.wf h.init hp (prov := prov) (List.mem_append_right _ hreg)
    (fun r hr _ => List.mem_append_left _ hr)
    (fun r hr _ => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (win _ hreg) (regA r hr))
    (fun h0 => absurd h0 (Nat.lt_irrefl 0)) (.inr (.inr hbrk)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact List.pairwise_append.2 ⟨h.wf.regionsDisjoint, nDisj,
      fun r hr r' hr' => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (win r' hr') (regA r hr)⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsBelowTaskSize r hr'
    · have := (nIn r hr').2; omega
  · intro r hr x hx
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsForeign r hr' x hx
    · exact NumDisjoint.within (win r hr') ⟨Nat.le_refl _, Nat.le_refl _⟩ (foA x hx)
  · intro r hr x hx
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsCode r hr' x hx
    · have := code_bounds x (code ▸ hx); have := (nIn r hr').1; omega
  · intro r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsCtx r hr'
    · exact NumDisjoint.within (win r hr') ⟨Nat.le_refl _, Nat.le_refl _⟩ ctA
  · intro r hr f hf
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.layout.staticApart r hr' f hf
    · exact (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (win r hr') (stA f hf)).symm
  · intro r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsPos r hr'
    · exact nPos r hr'
  · intro r hr
    rcases List.mem_append.1 hr with hr' | hr'
    · exact h.wf.regionsAboveZero r hr'
    · exact Nat.le_trans (Nat.le_trans (by decide : BackingStore.pageSize ≤ 0x419000) hlo) (nIn r hr').1

end ProvableZdr.Mallocng.AM

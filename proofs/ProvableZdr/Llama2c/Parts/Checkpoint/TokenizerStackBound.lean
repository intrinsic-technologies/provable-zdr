import ProvableZdr.Llama2c.Launch.Foreign.Segments
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenFrame

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86Proofs LinuxUser LinuxUserProofs Spec Composition Concrete Mallocng
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointReadObligations

open LinuxUserProofs.VM in
/-- The loader maps only the ELF segments and its page-aligned stack. -/
private theorem launchMappedBelowTop (l : Launch) {addr mp}
    (mapped : (Memory.space l.initial.external).mappingAt? addr = some mp) :
    addr < readerStackTop l := by
  let p := l.ok.loaded.choose
  let ch := l.ok.loaded.choose_spec.choose
  let stack := Loader.layout p Llama2c.input l.launch ch
  obtain ⟨read, possible, load⟩ := l.ok.loaded.choose_spec.choose_spec
  have img : Memory.space l.initial.external = (Loader.image p Llama2c.input l.launch ch none).space := by
    rw [load_ok_eq_build load (ProvableZdr.Llama2c.elf_static read)]
    simp only [Memory.space, Linux.build_currentSpace, Option.getD_some, p, ch]
  rw [img] at mapped
  change addr < stack.top
  apply Nat.lt_of_not_ge
  intro above
  let page := addr / BackingStore.pageSize
  have segmentEnds := Launch.Foreign.segmentEnd read ch
  have topAligned := layout_top_mod p Llama2c.input l.launch ch possible
  have bottomAligned := layout_bottom_mod p Llama2c.input l.launch ch possible
  change stack.top % 4096 = 0 at topAligned
  change stack.bottom % 4096 = 0 at bottomAligned
  have random := possible.stackRange
  change 140737488351232 - stack.top ≤ (4194303 + 2) * 4096 at random
  have pageHigh : 0x419000 ≤ page * Loader.pageSize := by
    change 0x419000 ≤ addr / 4096 * 4096
    omega
  have noPage : (Loader.image p Llama2c.input l.launch ch none).space.pages[page]? = none := by
    rw [image_eq_stack]
    have outside := foldl_page_eq p (p.loads.map (fun seg => seg.shift (Loader.bias p ch)))
      (stackImage p Llama2c.input l.launch ch) page (by
        intro seg member
        obtain ⟨raw, hr, rfl⟩ := List.mem_map.mp member
        exact ⟨(segments_of_failure (load_ok load (ProvableZdr.Llama2c.elf_static read)).1 raw hr).1, .inr (Nat.le_trans (segmentEnds raw hr) pageHigh)⟩)
    rw [List.foldl_map] at outside
    have past : stack.bottom / 4096 + (stack.top - stack.bottom) / 4096 ≤ page := by
      change _ ≤ addr / 4096
      have le : stack.bottom ≤ stack.top := (layout_bottom_le p Llama2c.input l.launch ch).2.2
      omega
    rw [outside, stackImage]
    change _ = ({ backing := l.launch.inherited.backing } : Loader.Image).space.pages[page]?
    apply mapFresh_page_eq
    exact .inr past
  change (Loader.image p Llama2c.input l.launch ch none).space.pages[addr / BackingStore.pageSize]? = none at noPage
  simp [AddressSpace.mappingAt?, AddressSpace.mapping?, noPage] at mapped

private theorem modeSize : Llama2c.Main.Mode.Test.chat.bytes.length + 1 = 5 := by decide +kernel

/-- The saved tokenizer and mode words both point into the launch stack,
    including the full eight-byte path read and the terminating NUL of "chat". -/
theorem checkpointTokenizerStackBound {l : Launch} {ds H}
    (_ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (cut : CutState l .checkpoint ds H) :
    let s := atPrefix l ds
    let base := reg s .rsp + 24
    (memLoad s.external (base + 16) 64).toNat + 8 ≤ readerStackTop l ∧
      (memLoad s.external (base + 8) 64).toNat + 5 ≤ readerStackTop l := by
  have bound {a : BitVec 64} {n} (pos : 0 < n) (rd : Readable (atPrefix l ds).external a n) :
      a.toNat + n ≤ readerStackTop l := by
    obtain ⟨mp, found, _⟩ := rd.2 (n - 1) (by omega)
    rw [cut.extra.space] at found
    have := launchMappedBelowTop l found
    omega
  exact ⟨bound (by decide : 0 < 8) cut.extra.path.1,
    bound (by decide : 0 < 5) (modeSize ▸ cut.extra.locals.mode.argument.2.1)⟩

/-- A protected range above the reader's entry RSP survives the prologue
    pushes and the bytewise preservation recorded in the reader frame. -/
theorem checkpointProtectedBytes {l ds0 H0 ph ds s} (frame : ReaderFrame l ds0 H0 ph ds s)
    {a : BitVec 64} {n : Nat} (read : Readable (atPrefix l ds0).external a n)
    (above : (readerSp l ds0).toNat ≤ a.toNat)
    (protectedAt : ∀ i < n, ReaderProtected l ds0 (a + BitVec.ofNat 64 i)) :
    Readable s.external a n ∧ BytesKept (atPrefix l ds0).external s.external [(a, n)] := by
  let c := checkpointReaderCall (atPrefix l ds0)
  have pushes := entryFrame c
  have sp : c.rsp = readerSp l ds0 := (checkpointReaderCall_regs frame.cut0).1
  have floor := frame.statics.floor
  have atByte (i : Nat) (hi : i < n) :
      (∃ mp, (Memory.space s.external).mappingAt? (a.toNat + i) = some mp ∧
        mp.pagePermissions.allows .read = true) ∧
      memByte s.external (a + BitVec.ofNat 64 i) =
        memByte (atPrefix l ds0).external (a + BitVec.ofNat 64 i) := by
    let b := a + BitVec.ofNat 64 i
    have addr : b.toNat = a.toNat + i := toNat_add_ofNat read.1 hi
    obtain ⟨mp, found, perm⟩ := read.2 i hi
    have mapped : (Memory.space (readerEntryStore l ds0)).mappingAt? b.toNat = some mp := by
      change (Memory.space (entryStore c)).mappingAt? b.toNat = some mp
      rw [pushes.space, addr]; exact found
    have kept := frame.kept b (protectedAt i hi) (by rw [mapped]; exact Option.some_ne_none mp)
    have limit : b.toNat < Memory.userLimit := by rw [addr]; have := read.1; omega
    have old := pushes.bytes b limit (fun w hw => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hw
      obtain ⟨lo, hi⟩ := (show ∀ n ∈ entryOffsets, 8 ≤ n ∧ n ≤ 96 by decide) n hn
      have end_ : (c.rsp - BitVec.ofNat 64 n).toNat + 8 ≤ (readerSp l ds0).toNat := by
        rw [sp, rsp_sub_toNat (by omega : n ≤ (readerSp l ds0).toNat)]; omega
      apply frame.cut0.extra.locals.heap.window.injective.apart (by omega)
      · exact Nat.le_trans end_ (by have := read.1; omega)
      · exact .inr (by change (c.rsp - BitVec.ofNat 64 n).toNat + 8 ≤ b.toNat; rw [addr]; omega))
    exact ⟨⟨mp, addr ▸ kept.1.trans mapped, perm⟩, kept.2.trans old⟩
  refine ⟨⟨read.1, fun i hi => (atByte i hi).1⟩, ?_⟩
  intro w hw i hi
  obtain rfl := List.mem_singleton.mp hw
  exact (atByte i hi).2

/-- Transport a saved argv pointer below the transformer and the bytes it
    points to above main. The string remains apart from the current heap. -/
private theorem savedArgument {l ds0 H0 ph ds s H} (frame : ReaderFrame l ds0 H0 ph ds s)
    (inv : HeapInv (heapEnv l) s.external H) {off n : Nat} (offset : off ≤ 16) :
    let cell := (readerSp l ds0 + 24) + BitVec.ofNat 64 off
    let p := memLoad (atPrefix l ds0).external cell 64
    Readable (atPrefix l ds0).external p n →
    (readerSp l ds0 + 24 + 968).toNat ≤ p.toNat →
    p.toNat + n ≤ readerStackTop l →
    memLoad s.external cell 64 = p ∧ Readable s.external p n ∧
      BytesKept (atPrefix l ds0).external s.external [(p, n)] ∧
      ∀ r ∈ H.regions, NumDisjoint (p, n) r.range := by
  intro cell p read high stop
  let sp := readerSp l ds0
  have floor := frame.statics.floor
  have room : sp.toNat + 993 ≤ Memory.userLimit := by
    have h : sp.toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
    have : AddressSpace.userAddressLimit + 993 ≤ Memory.userLimit := by decide
    omega
  have addr (k : Nat) (hk : k < 993) := toNat_add_ofNat room hk
  have start : (sp - 48).toNat = sp.toNat - 48 :=
    rsp_sub_toNat (by dsimp [sp]; omega)
  have baseNat : (sp + 24).toNat = sp.toNat + 24 := addr 24 (by decide)
  have cellNat : cell.toNat = sp.toNat + 24 + off := by
    dsimp only [cell]
    exact (toNat_add_ofNat (a := sp + 24) (n := 969) (by change (sp + 24).toNat + 969 ≤ _; omega)
      (by omega : off < 969)).trans (by rw [baseNat])
  have topNat : (sp + 24 + 968).toNat = sp.toNat + 992 := by
    rw [show sp + 24 + 968 = sp + 992 by bv_omega]; exact addr 992 (by decide)
  change (sp + 24 + 968).toNat ≤ p.toNat at high
  rw [topNat] at high
  have win := frame.cut0.extra.locals.heap.window
  have cellRead : Readable (atPrefix l ds0).external cell 8 := by
    apply win.read.sub
    · rw [win.base]
      change (sp + 24 + 968).toNat - 32712 ≤ cell.toNat
      omega
    · rw [win.base]
      change cell.toNat + 8 ≤ (sp + 24 + 968).toNat - 32712 + (32712 + 56)
      omega
  have keep {a : BitVec 64} {k} (rd : Readable (atPrefix l ds0).external a k)
      (above : sp.toNat ≤ a.toNat) (end_ : a.toNat + k ≤ readerStackTop l)
      (apart : a.toNat + k ≤ sp.toNat + 104 ∨ sp.toNat + 392 ≤ a.toNat) :
      Readable s.external a k ∧ BytesKept (atPrefix l ds0).external s.external [(a, k)] := by
    apply checkpointProtectedBytes frame rd above
    intro i hi
    change (sp - 48).toNat ≤ _ ∧ _ < _ ∧ ¬ ((sp + 104).toNat ≤ _ ∧ _ < (sp + 392).toNat)
    have lo : (sp + 104).toNat = sp.toNat + 104 := addr 104 (by decide)
    have hi' : (sp + 392).toNat = sp.toNat + 392 := addr 392 (by decide)
    rw [start, toNat_add_ofNat rd.1 hi, lo, hi']
    exact ⟨by omega, by omega, by omega⟩
  have cellKeep := (keep cellRead (by omega) (by omega) (.inl (by omega))).2
  obtain ⟨rd, bytes⟩ := keep read (by omega) stop (.inr (by omega))
  refine ⟨memLoad_congr (fun i hi => cellKeep _ (List.mem_singleton_self _) i hi), rd, bytes, ?_⟩
  intro r member
  obtain ⟨_, bottom, ordered, top, _, nat, foreign⟩ := FopenObligations.FopenFrame.stackForeign_bounds frame.cut0
  refine (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
    (inv.1.regionsForeign r member _ foreign)).symm
  change (BitVec.ofNat 64 _).toNat ≤ p.toNat ∧ p.toNat + n ≤ (BitVec.ofNat 64 _).toNat + _
  rw [nat]
  change _ ≤ (sp - 48).toNat at bottom
  rw [start] at bottom
  exact ⟨by omega, by omega⟩

/-- The actual tokenizer path at the mapper, including separation from the
    current heap. Main's base is the checkpoint RSP plus 24 (mapper RSP plus 120). -/
theorem checkpointTokenizerPath {l ds0 H0 ph ds s H} (frame : ReaderFrame l ds0 H0 ph ds s)
    (inv : HeapInv (heapEnv l) s.external H) :
    let base := readerSp l ds0 + 24
    ParsedPath H s.external base (memLoad s.external (base + 16) 64) 116 := by
  let base := readerSp l ds0 + 24
  let p := memLoad (atPrefix l ds0).external (base + 16) 64
  have path : ParsedPath H0 (atPrefix l ds0).external base p 116 := frame.cut0.extra.path
  obtain ⟨ptr, rd, bytes, away⟩ := savedArgument frame inv (off := 16) (by decide)
    path.1 path.2.2.2.2.1 (checkpointTokenizerStackBound frame.ex0 frame.cut0).1
  change BytesKept (atPrefix l ds0).external s.external [(p, 8)] at bytes
  change memLoad s.external (base + 16) 64 = p at ptr
  change ParsedPath H s.external base (memLoad s.external (base + 16) 64) 116
  rw [ptr]
  have eqAt (i : Nat) (hi : i + 1 ≤ 8) := Musl.Stdio.FileHeap.fieldKept (off := i) (bits := 8)
    bytes (List.mem_singleton_self _) hi
  refine ⟨rd, ?_, (eqAt 1 (by decide)).trans path.2.2.1,
    (eqAt 2 (by decide)).trans path.2.2.2.1, path.2.2.2.2.1, path.pathHigh, ?_⟩
  · simpa [Musl.Stdio.field] using (eqAt 0 (by decide)).trans (by simpa [Musl.Stdio.field] using path.2.1)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | reg
    · exact path.2.2.2.2.2.2 _ List.mem_cons_self
    obtain ⟨region, member, rfl⟩ := List.mem_map.mp reg
    exact away region member

/-- Main's saved mode pointer, its five readable "chat" bytes including NUL,
    and separation of those bytes from each current heap region. -/
theorem checkpointModeArgument {l ds0 H0 ph ds s H} (frame : ReaderFrame l ds0 H0 ph ds s)
    (inv : HeapInv (heapEnv l) s.external H) :
    let cell := (readerSp l ds0 + 24) + 8
    let p := memLoad s.external cell 64
    p = memLoad (atPrefix l ds0).external cell 64 ∧
      CString s.external p Llama2c.Main.Mode.Test.chat.bytes ∧
      ∀ r ∈ H.regions, NumDisjoint (p, 5) r.range := by
  have arg := frame.cut0.extra.locals.mode.argument
  obtain ⟨ptr, rd, bytes, away⟩ := savedArgument frame inv (off := 8) (n := 5) (by decide)
    (modeSize ▸ arg.2.1) frame.cut0.extra.locals.argvHigh (checkpointTokenizerStackBound frame.ex0 frame.cut0).2
  let cell := (readerSp l ds0 + 24) + 8
  change memLoad s.external cell 64 = memLoad (atPrefix l ds0).external cell 64 at ptr
  dsimp only
  refine ⟨ptr, ?_⟩
  rw [ptr]
  refine ⟨⟨arg.1, modeSize ▸ rd, ?_⟩, away⟩
  intro i hi
  have fit : i < 5 := by simpa only [List.length_append, List.length_singleton, modeSize] using hi
  exact (Musl.Stdio.FileHeap.fieldKept (off := i) (bits := 8) bytes (List.mem_singleton_self _)
    (by omega)).trans (arg.2.2 i hi)

end ProvableZdr.Llama2c.Parts.Checkpoint

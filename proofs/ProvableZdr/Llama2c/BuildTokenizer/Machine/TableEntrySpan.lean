import ProvableZdr.Llama2c.BuildTokenizer.BuildCloseRecords
import ProvableZdr.Llama2c.BuildTokenizer.Machine.EntrySpan
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableEntryOf
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableWindow
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableCaller
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenResources
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenCall
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontInodes
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Saved
import ProvableZdr.Llama2c.Main.StartupLegs.Launch
import ProvableZdr.Llama2c.ReadCheckpoint.OpenAtBlock

/-! Packaging the block-0 endpoint (`EntryPos` at `0x40639d`) into B1's
`TableEntry` seam: the builder's 80-byte call frame, heap, physical facts,
front account, and unopened `BeforeFopen` state after the prologue stores
(`firstMem (entryCall s₀)`) and any interleaved timer expiries. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.Calls

set_option maxRecDepth 16000

private noncomputable def mallocBytes :=
  chunkedRead Img.load1Section.bytes ((0x40639d : BitVec 64).toNat - 0x401000) 4

private theorem mallocInside : ∀ x ∈ codeRange (0x40639d : BitVec 64) mallocBytes, x ∈ Img.code :=
  codeRange_sub_section (s := Img.load1Section) (.head _) ((0x40639d : BitVec 64).toNat - 0x401000) 4
    rfl (by decide +kernel) (by decide +kernel) rfl

/-- `malloc`'s first instruction (`0x40639d`) resumes from the physical state. -/
theorem mallocReentry {x : State Img.image} {tid u}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) (pc : x.machine.RIP = 0x40639d) :
    Reentry x.machine := by
  obtain ⟨task, found, user⟩ := run.user
  obtain ⟨_, cpl, ready, _⟩ := (ag.tasks tid _ run.position).user found user
  obtain ⟨⟨sid, resident, all_⟩, processor, syscall⟩ := ag.machine ⟨tid, _, run.position⟩
  obtain ⟨t, found', space⟩ := all_ tid _ run.position
  cases Option.some.inj (found'.symm.trans found)
  have code := codeIn_of_space run.current found space resident
  have clear : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    apply Bool.eq_false_iff.mpr
    intro repeats
    apply (ready.rep repeats).not_of_codeIn code (ib := mallocBytes)
    · decide +kernel
    · rw [pc]; exact mallocInside
    · decide +kernel
    · decide +kernel
  refine ⟨cpl, ready.threadReady clear, processor, syscall, ?_⟩
  intro img linked task' cur
  have taskAt : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?, run.current, found]
  cases Option.some.inj (taskAt.symm.trans cur)
  rw [space]
  unfold CodeInSpace at resident ⊢
  rwa [linked]

private theorem liveMalloc :
    ∀ i ∈ ([4, 5, 22, 53] : List Nat), (i, i) ∈ entryMap (Fn.malloc.live 0) := by
  decide +kernel

/-- A live register at `malloc`'s entry is the machine's. -/
theorem mallocVal {y : State image} {tid w m stack}
    (active : AtThread tid y ⟨"malloc", 0, 0, ⟨w, Fn.malloc.b0 place_malloc, m⟩, stack⟩)
    (i : Nat) (hi : i < Reg.count) (member : i ∈ ([4, 5, 22, 53] : List Nat)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = w[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i (liveMalloc i member)).2.symm

/-- Any sequence of lifted thread steps preserves `backing.nextPage`. -/
theorem stepsN_nextPage {n : Nat} {t u : Thread KernelData} (walk : StepsN image n t u) :
    u.cursor.store.backing.nextPage = t.cursor.store.backing.nextPage := by
  induction walk with
  | zero => rfl
  | succ first _ ih => exact ih.trans (threadNextPage first)

/-- Running a whole basic block with `BodyKeeps` preserves file pages through its terminator. -/
theorem blockEndFiles {n : Nat} {t u : Thread KernelData} {F start}
    (walk : StepsN image n t u) (lookup : image.func t.fn = some F)
    (fit : t.index + n = (F.counts t.label).length)
    (body : BodyKeeps t.cursor.body) (files : Files start t.cursor.store) :
    Files start u.cursor.store := by
  induction walk with
  | zero => exact files
  | @succ n t mid last first tail ih =>
    by_cases inside : t.index + 1 < (F.counts t.label).length
    · rw [Thread.step_inside lookup inside] at first
      split at first
      · rename_i c go
        cases first
        obtain ⟨body', files'⟩ := body.advance go files
        exact ih lookup (by change t.index + 1 + n = (F.counts t.label).length; omega) body' files'
      · cases first
    · have hn : n = 0 := by omega
      subst hn
      cases tail
      rw [Thread.step_last lookup inside] at first
      exact body.finish (transfer_store first) files

/-- Timer expiries preserve `TransformerMem`. -/
theorem transformerMemTimers {l H base} {a b : KernelData}
    (old : TransformerMem l H a base) (times : TimersExpired a b) :
    TransformerMem l H b base := by
  have load (p : BitVec 64) (n : Nat) : memLoad b p n = memLoad a p n :=
    Musl.memLoad_of_memory times.memory.1 times.memory.2.1 p n
  have tf (j : Nat) : ProvableZdr.Llama2c.Main.Cleanup.transformerField b (base + 80) j =
      ProvableZdr.Llama2c.Main.Cleanup.transformerField a (base + 80) j := load _ _
  have model : ProvableZdr.Llama2c.Main.Cleanup.modelBase b base = ProvableZdr.Llama2c.Main.Cleanup.modelBase a base :=
    load _ _
  have desc : Musl.Stdio.DescriptorIs b 3 (.file l.ports.model) := by
    obtain ⟨table, ent, d, sel, atFd, atId, kind⟩ := old.descriptor
    exact ⟨table, ent, d, (expiredSelection times).1.trans sel, atFd,
      timers_static_lookup times atId (.inl ⟨_, kind⟩), kind⟩
  refine ⟨fun i hi => by simp only; rw [tf i]; exact old.owns i hi,
    fun i hi j hj => by simp only; rw [tf i, tf j]; exact old.distinct i hi j hj,
    by rw [tf 9]; exact old.classifier, (load _ _).trans old.fd, desc, (load _ _).trans old.length, ?_⟩
  rw [model]
  obtain ⟨al, top, foreign, regions, read⟩ := old.mapping
  exact ⟨al, top, foreign, regions, readableTimers read times⟩

/-- The write ranges of block 0 (`firstMem c`). -/
private noncomputable def firstMemRanges (c : Call) : List Range :=
  (StackWords.ranges c (Build.savedWords c) ++ [(Llama2c.word c.args 7 + 24, 4)]) ++ [(c.rsp - 80, 8)]

private theorem firstMemFrame (c : Call) :
    KeptBytes c.mem (Build.firstMem c) (firstMemRanges c) :=
  ((StackWords.save_kept c (Build.savedWords c) c.mem).trans
    (KeptBytes.store _ (Llama2c.word c.args 7 + 24) (32000 : BitVec 32))).trans
    (KeptBytes.store _ (c.rsp - 80) (0x40420f : BitVec 64))

private theorem firstRangeGeometry {s₀ : KernelState}
    (w : Window s₀.external (reg s₀ .rsp + 8 + 968) 32712 56)
    (rdi : reg s₀ .rdi = reg s₀ .rsp + 8 + 368) {x : Range}
    (hx : x ∈ firstMemRanges (entryCall s₀)) :
    InWindow (reg s₀ .rsp + 8 + 968) 32712 56 x ∧
    x.1.toNat + x.2 ≤ Memory.userLimit ∧
    (((reg s₀ .rsp + 8 + 968).toNat - 1056 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ (reg s₀ .rsp + 8 + 968).toNat - 1048) ∨
     ((reg s₀ .rsp + 8 + 968).toNat - 1024 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ (reg s₀ .rsp + 8 + 968).toNat - 976) ∨
     ((reg s₀ .rsp + 8 + 968).toNat - 576 ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ (reg s₀ .rsp + 8 + 968).toNat - 572)) := by
  have low := w.low
  have high := w.high
  have rspEq : (entryCall s₀).rsp = reg s₀ .rsp := entryCall_rsp s₀
  have objEq : Llama2c.word (entryCall s₀).args 7 = reg s₀ .rsp + 8 + 368 := by
    have h : Llama2c.word (entryCall s₀).args 7 = reg s₀ .rdi := by
      simp only [entryCall, Llama2c.word, argsOf_get]; rfl
    exact h.trans rdi
  have checkSlot (k : Nat) (hk : k ≤ 32712) (sz : Nat) (hsz : sz ≤ k + 56)
      (addr : x.1 = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 k) (len : x.2 = sz) :
      InWindow (reg s₀ .rsp + 8 + 968) 32712 56 x ∧ x.1.toNat + x.2 ≤ Memory.userLimit ∧
      x.1.toNat = (reg s₀ .rsp + 8 + 968).toNat - k := by
    have pos := w.at_ hk
    rw [←addr] at pos
    exact ⟨⟨k, hk, by omega, addr⟩, by omega, pos⟩
  unfold firstMemRanges StackWords.ranges Build.savedWords at hx
  simp only [List.map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl) | rfl
  · obtain ⟨iw, hi, pos⟩ := checkSlot 984 (by decide) 8 (by decide)
      (by change (entryCall s₀).rsp - BitVec.ofNat 64 8 = _; rw [rspEq]; bv_omega) rfl
    dsimp only at pos
    exact ⟨iw, hi, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
  · obtain ⟨iw, hi, pos⟩ := checkSlot 992 (by decide) 8 (by decide)
      (by change (entryCall s₀).rsp - BitVec.ofNat 64 16 = _; rw [rspEq]; bv_omega) rfl
    dsimp only at pos
    exact ⟨iw, hi, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
  · obtain ⟨iw, hi, pos⟩ := checkSlot 1000 (by decide) 8 (by decide)
      (by change (entryCall s₀).rsp - BitVec.ofNat 64 24 = _; rw [rspEq]; bv_omega) rfl
    dsimp only at pos
    exact ⟨iw, hi, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
  · obtain ⟨iw, hi, pos⟩ := checkSlot 1008 (by decide) 8 (by decide)
      (by change (entryCall s₀).rsp - BitVec.ofNat 64 32 = _; rw [rspEq]; bv_omega) rfl
    dsimp only at pos
    exact ⟨iw, hi, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
  · obtain ⟨iw, hi, pos⟩ := checkSlot 1016 (by decide) 8 (by decide)
      (by change (entryCall s₀).rsp - BitVec.ofNat 64 40 = _; rw [rspEq]; bv_omega) rfl
    dsimp only at pos
    exact ⟨iw, hi, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
  · obtain ⟨iw, hi, pos⟩ := checkSlot 1024 (by decide) 8 (by decide)
      (by change (entryCall s₀).rsp - BitVec.ofNat 64 48 = _; rw [rspEq]; bv_omega) rfl
    dsimp only at pos
    exact ⟨iw, hi, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
  · obtain ⟨iw, hi, pos⟩ := checkSlot 576 (by decide) 4 (by decide)
      (by dsimp only; rw [objEq]; bv_omega) rfl
    dsimp only at pos
    exact ⟨iw, hi, .inr (.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
  · obtain ⟨iw, hi, pos⟩ := checkSlot 1056 (by decide) 8 (by decide)
      (by dsimp only; rw [rspEq]; bv_omega) rfl
    dsimp only at pos
    exact ⟨iw, hi, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

private theorem frameKeepFirst {l H} {s₀ : KernelState}
    (slot : TokenizerSlot l H s₀) (rdi : reg s₀ .rdi = reg s₀ .rsp + 8 + 368) :
    BytesKept s₀.external (Build.firstMem (entryCall s₀)) (frameKeep s₀) := by
  have w := slot.heap.window
  have hU : Memory.userLimit = 2 ^ 47 := rfl
  have e1 : reg s₀ .rsp + 8 = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 968 := by bv_omega
  have e2 : reg s₀ .rsp + 8 + 912 = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 56 := by bv_omega
  have e3 : reg s₀ .rsp + 8 - 1729 = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 2697 := by bv_omega
  have e4 : reg s₀ .rsp + 8 - 1217 = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 2185 := by bv_omega
  have n1 := w.at_ (k := 968) (by decide)
  have n2 := w.at_ (k := 56) (by decide)
  have n3 := w.at_ (k := 2697) (by decide)
  have n4 := w.at_ (k := 2185) (by decide)
  rw [←e1] at n1; rw [←e2] at n2; rw [←e3] at n3; rw [←e4] at n4
  have low := w.low
  have top : (reg s₀ .rsp + 8 + 968).toNat + 56 ≤ 2 ^ 47 - 4096 := slot.top
  have floor : 0x419000 ≤ (reg s₀ .rsp + 8 + 968).toNat - 32712 := slot.layout.stackBase
  have high : (reg s₀ .rsp + 8 + 968).toNat ≤ (memLoad s₀.external (reg s₀ .rsp + 8 + 8) 64).toNat := slot.argvHigh
  have read := slot.mode.argument.2.1.1
  rw [show ProvableZdr.Llama2c.Main.Mode.Test.chat.bytes.length + 1 = 5 by decide +kernel, hU] at read
  have fr := firstMemFrame (entryCall s₀)
  intro r hr i hi
  have apartR : r.1.toNat + r.2 ≤ Memory.userLimit ∧ ∀ x ∈ firstMemRanges (entryCall s₀), NumDisjoint r x := by
    have geom (x : Range) (hx : x ∈ firstMemRanges (entryCall s₀)) := firstRangeGeometry w rdi hx
    simp only [frameKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by dsimp only; rw [hU, n1]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, h1 | h2 | h3⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n1] <;> omega
    · refine ⟨by dsimp only; rw [hU, n2]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, h1 | h2 | h3⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n2] <;> omega
    · refine ⟨by dsimp only; rw [hU]; exact read, fun x hx => ?_⟩
      obtain ⟨_, _, h1 | h2 | h3⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> omega
    · have lit : (ProvableZdr.Llama2c.Main.Mode.Test.generate.literal).toNat = 0x4130ed := rfl
      refine ⟨by dsimp only; rw [hU, lit]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, h1 | h2 | h3⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [lit] <;> omega
    · have lit : (ProvableZdr.Llama2c.Main.Mode.Test.chat.literal).toNat = 0x413104 := rfl
      refine ⟨by dsimp only; rw [hU, lit]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, h1 | h2 | h3⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [lit] <;> omega
    · refine ⟨by dsimp only; rw [hU, n3]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, h1 | h2 | h3⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n3] <;> omega
    · refine ⟨by dsimp only; rw [hU, n4]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, h1 | h2 | h3⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n4] <;> omega
  obtain ⟨rhi, rdisj⟩ := apartR
  have pos : (r.1 + BitVec.ofNat 64 i).toNat = r.1.toNat + i := toNat_add_ofNat rhi hi
  apply fr.bytes _ (by rw [pos]; omega)
  intro x hx
  have xhi := (firstRangeGeometry w rdi hx).2.1
  apply w.injective.apart (by rw [pos]; omega) xhi
  rcases rdisj x hx with left | right
  · exact .inl (by dsimp only at left ⊢; rw [pos]; omega)
  · exact .inr (by dsimp only at right ⊢; rw [pos]; omega)

private theorem readSaved_build (c : Call) (init : BitVec 64) :
    StackWords.readSaved (1 : Fin 11) (Build.savedWords c) init = Llama2c.word c.args 15 ∧
    StackWords.readSaved (2 : Fin 11) (Build.savedWords c) init = Llama2c.word c.args 14 ∧
    StackWords.readSaved (3 : Fin 11) (Build.savedWords c) init = Llama2c.word c.args 13 ∧
    StackWords.readSaved (4 : Fin 11) (Build.savedWords c) init = Llama2c.word c.args 12 ∧
    StackWords.readSaved (5 : Fin 11) (Build.savedWords c) init = Llama2c.word c.args 5 ∧
    StackWords.readSaved (6 : Fin 11) (Build.savedWords c) init = Llama2c.word c.args 3 := by
  simp [Build.savedWords, StackWords.readSaved]

private theorem savedAfterFirst {l entry H} {s₀ : KernelState}
    (cut : CutState l .tokenizer entry H) (slot : TokenizerSlot l H s₀) (hs₀ : s₀ = atPrefix l entry) :
    ∀ save ∈ builderSaves,
      memLoad (Build.firstMem (entryCall s₀)) (reg s₀ .rsp - BitVec.ofNat 64 save.2) 64 =
        reg s₀ save.1 := by
  subst hs₀
  let c := entryCall (atPrefix l entry)
  have room := (Build.mainEntryRoom (slotMainHeap slot) (entryEntered cut slot)).1
  have w := slot.heap.window
  have rdi := (tokenizerArgsAt cut).1
  have rspEq : c.rsp = reg (atPrefix l entry) .rsp := entryCall_rsp _
  have objEq : Llama2c.word c.args 7 + 24 = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 576 := by
    have h : Llama2c.word c.args 7 = reg (atPrefix l entry) .rdi := by
      simp only [c, entryCall, Llama2c.word, argsOf_get]; rfl
    rw [h, rdi]; bv_omega
  have guardEq : c.rsp - 80 = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 1056 := by
    rw [rspEq]; bv_omega
  have frSave := StackWords.save_kept c (Build.savedWords c) (atPrefix l entry).external
  have spCount : Memory.space (Build.countMem c) = Memory.space (atPrefix l entry).external :=
    (space_memStore ..).trans frSave.space
  have readSlot (i : Fin 11) (hi1 : 1 ≤ i.val) (hi6 : i.val ≤ 6) :
      memLoad (Build.firstMem c) (StackWords.slot c i) 64 =
        StackWords.readSaved i (Build.savedWords c) (memLoad (atPrefix l entry).external (StackWords.slot c i) 64) := by
    have slotAt : StackWords.slot c i = (reg (atPrefix l entry) .rsp + 8 + 968) - BitVec.ofNat 64 (976 + 8 * i.val) := by
      unfold StackWords.slot; rw [rspEq, BitVec.ofNat_add]; bv_omega
    have rd := room.read i
    have apCount : Apart (atPrefix l entry).external (StackWords.slot c i) 8 (Llama2c.word c.args 7 + 24) 4 := by
      rw [slotAt, objEq]
      exact w.apartAt (k := 976 + 8 * i.val) (k' := 576) (n := 8) (n' := 4)
        (by omega) (by decide) (by omega) (by decide) (.inl (by omega))
    have apGuard : Apart (atPrefix l entry).external (StackWords.slot c i) 8 (c.rsp - 80) 8 := by
      rw [slotAt, guardEq]
      exact w.apartAt (k := 976 + 8 * i.val) (k' := 1056) (n := 8) (n' := 8)
        (by omega) (by decide) (by omega) (by decide) (.inr (by omega))
    change memLoad (memStore (Build.countMem c) (c.rsp - 80) (0x40420f : BitVec 64)) _ 64 = _
    rw [memLoad_memStore_apart_kernel _ _ rd.1 (Apart.of_space' spCount apGuard)]
    change memLoad (memStore (StackWords.save c (Build.savedWords c) (atPrefix l entry).external)
      (Llama2c.word c.args 7 + 24) (32000 : BitVec 32)) _ 64 = _
    rw [memLoad_memStore_apart_kernel _ _ rd.1 (Apart.of_space' frSave.space apCount)]
    exact StackWords.save_load c room i (Build.savedWords c) (atPrefix l entry).external rfl (fun pair hp => by
      simp only [Build.savedWords, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))
  intro save member
  simp only [builderSaves, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := readSlot 1 (by decide) (by decide)
    have hs : StackWords.slot c (1 : Fin 11) = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 8 := by
      unfold StackWords.slot; rw [rspEq]; rfl
    exact (hs ▸ h).trans ((readSaved_build c _).1.trans (by simp only [c, entryCall, Llama2c.word, argsOf_get]; rfl))
  · have h := readSlot 2 (by decide) (by decide)
    have hs : StackWords.slot c (2 : Fin 11) = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 16 := by
      unfold StackWords.slot; rw [rspEq]; rfl
    exact (hs ▸ h).trans ((readSaved_build c _).2.1.trans (by simp only [c, entryCall, Llama2c.word, argsOf_get]; rfl))
  · have h := readSlot 3 (by decide) (by decide)
    have hs : StackWords.slot c (3 : Fin 11) = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 24 := by
      unfold StackWords.slot; rw [rspEq]; rfl
    exact (hs ▸ h).trans ((readSaved_build c _).2.2.1.trans (by simp only [c, entryCall, Llama2c.word, argsOf_get]; rfl))
  · have h := readSlot 4 (by decide) (by decide)
    have hs : StackWords.slot c (4 : Fin 11) = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 32 := by
      unfold StackWords.slot; rw [rspEq]; rfl
    exact (hs ▸ h).trans ((readSaved_build c _).2.2.2.1.trans (by simp only [c, entryCall, Llama2c.word, argsOf_get]; rfl))
  · have h := readSlot 5 (by decide) (by decide)
    have hs : StackWords.slot c (5 : Fin 11) = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 40 := by
      unfold StackWords.slot; rw [rspEq]; rfl
    exact (hs ▸ h).trans ((readSaved_build c _).2.2.2.2.1.trans (by simp only [c, entryCall, Llama2c.word, argsOf_get]; rfl))
  · have h := readSlot 6 (by decide) (by decide)
    have hs : StackWords.slot c (6 : Fin 11) = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 48 := by
      unfold StackWords.slot; rw [rspEq]; rfl
    exact (hs ▸ h).trans ((readSaved_build c _).2.2.2.2.2.trans (by simp only [c, entryCall, Llama2c.word, argsOf_get]; rfl))

set_option maxHeartbeats 2000000 in
/-- **B1 entry bridge.** Package the block-0 endpoint (`EntryPos` at `0x40639d`)
    into the `TableEntry` seam consumed by `vocabThen`. -/
theorem entryPosToTableEntry {l entry H₀ now y th}
    (cut : CutState l .tokenizer entry H₀) (census : FrontBound l now 0)
    (hpos : EntryPos l entry H₀ now y) (ag : Agrees instrs.lifting y)
    (run : Running y l.tid th) (only : OnlyTask y.machine l.tid)
    (pc : Thread.pc image th = some 0x40639d) :
    ∃ w, TableEntry l entry H₀ now y w := by
  let s₀ := atPrefix l entry
  let slot := cut.extra.1
  let c := entryCall s₀
  obtain ⟨⟨p, rfl, outside⟩, state, g, t, j, retimed, walkAt, path, le, active, only'⟩ := hpos
  have same := runningUnique run active.running
  subst same
  obtain ⟨w, e, args, walk, shifted⟩ := walkAt
  rcases Nat.lt_or_ge j 15 with lt | ge
  · exfalso
    have at_ := ripOfPc active.agrees active.running pc
    exact builderNotAtSite active state.symm (entryInside path lt).1 0x40639d (by decide) (state ▸ at_)
  obtain rfl : j = 15 := by omega
  cases entryEnd path walk
  obtain ⟨k, times, rfl⟩ := shifted
  have store : y.machine.external = k := active.relation.store.symm
  have backing : y.machine.external = {g.external with backing := y.machine.external.backing} := by
    rw [←active.relation.store]; exact stepsN_store walk
  have nextPg : y.machine.external.backing.nextPage = g.external.backing.nextPage := by
    rw [←active.relation.store]; exact stepsN_nextPage walk
  have filesG : Files g.external y.machine.external := by
    rw [←active.relation.store]
    exact blockEndFiles walk Build.lookup
      (by change 0 + 15 = ((Fn.build_tokenizer.ir place_build_tokenizer).counts 0).length; decide +kernel)
      frontBodies.1 ⟨retimed.kernel.filesApart, rfl, fun _ _ _ _ => rfl⟩
  have kernelY : KernelFacts l y.machine := kernelOnMain retimed.kernel backing nextPg
  have safeY : Spec.Llama2c.Safe l.initial y.machine l.tid l.ports :=
    safeBacking retimed.safe backing filesG.2.2
  have pipeY : PipeFrame l y.machine := pipeFrameBacking retimed.files.endpoints backing
  have physY : AllocatorReplies.PhysicalFacts l y.machine :=
    AllocatorReplies.PhysicalFacts.entry safeY pipeY kernelY.toKernelStore run.current
  have target : TableEntryTarget l entry H₀ (entry ++ p) y w ((tableTarget s₀ w).withStore k) :=
    ⟨p, k, g, rfl, outside, state, args, times, store, rfl, active, only, retimed, backing⟩
  have account0 : FrontAccount l H₀ 0 :=
    ⟨by have hb : Budget.Ordinary (firstHeap l) H₀ throughState.reverse 0 := cut.budget
        simpa only [frontPrefix, List.take_zero, List.append_nil] using hb,
     cut.heap.base ▸ firstHeap_dataBase_le l⟩
  have rdi : reg s₀ .rdi = reg s₀ .rsp + 8 + 368 := (tokenizerArgsAt cut).1
  have frFirst : KeptBytes s₀.external (Build.firstMem c) (firstMemRanges c) := firstMemFrame c
  have w0 : Window s₀.external (reg s₀ .rsp + 8 + 968) 32712 56 := slot.heap.window
  have low0 : 32712 ≤ (reg s₀ .rsp + 8 + 968).toNat := w0.low
  have floor0 : 0x419000 ≤ (reg s₀ .rsp + 8 + 968).toNat - 32712 := slot.layout.stackBase
  have staticFirst {a : BitVec 64} {bits : Nat} (ha : a.toNat + bits / 8 ≤ 0x419000) :
      memLoad (Build.firstMem c) a bits = memLoad s₀.external a bits := by
    have lim : (0x419000 : Nat) ≤ Memory.userLimit := by decide
    have ha' : a.toNat + bits / 8 ≤ Memory.userLimit := by omega
    apply frFirst.load ha'
    intro x hx
    obtain ⟨_, xhi, h1 | h2 | h3⟩ := firstRangeGeometry w0 rdi hx <;>
      exact w0.injective.apart ha' xhi (.inl (by dsimp only; omega))
  have loadT (a : BitVec 64) (bits : Nat) :
      memLoad y.machine.external a bits = memLoad (Build.firstMem c) a bits := by
    rw [store]; exact Musl.memLoad_of_memory times.memory.1 times.memory.2.1 a bits
  have staticY {a : BitVec 64} {bits : Nat} (ha : a.toNat + bits / 8 ≤ 0x419000) :
      memLoad y.machine.external a bits = memLoad s₀.external a bits :=
    (loadT a bits).trans (staticFirst ha)
  have readY {a : BitVec 64} {n : Nat} (rd : Readable s₀.external a n) : Readable y.machine.external a n := by
    rw [store]; exact readableTimers (frFirst.readable rd) times
  -- HeapHere over `frameKeep s₀` at `y.machine.external`
  have heapSmall0 : Llama2c.Calls.HeapHere (heapEnv l) H₀ 0x418078 (frameKeep s₀) s₀.external
      (reg s₀ .rsp + 8 + 968) 32712 56 :=
    tableHeapCovered slot.heap (tableFrameCovers s₀ (fun _ h => h))
  have heapFirst : Llama2c.Calls.HeapHere (heapEnv l) H₀ 0x418078 (frameKeep s₀) (Build.firstMem c)
      (reg s₀ .rsp + 8 + 968) 32712 56 :=
    heapSmall0.kept frFirst (fun x hx => (firstRangeGeometry w0 rdi hx).1)
  have heapHereY : Llama2c.Calls.HeapHere (heapEnv l) H₀ 0x418078 (frameKeep s₀) y.machine.external
      (reg s₀ .rsp + 8 + 968) 32712 56 := by
    rw [store]; exact tableHeapAfterTimers heapFirst times
  have gap := OrdinaryTravel.noReturn outside.noEntry cut.closed.noCrossing
  have heapY : HeapAt l (entry ++ p) H₀ := heapOnMain cut.heap gap (by rw [state]; exact heapHereY.inv)
  -- Registers at `y.machine`
  have yv (i : Nat) (hi : i < Reg.count) (m : i ∈ ([4, 5, 22, 53] : List Nat)) :=
    mallocVal active i hi m
  have rspY : reg y.machine .rsp = reg s₀ .rsp - BitVec.ofNat 64 80 := by
    have e := (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (yv 4 (by decide) (by decide)))
    exact e.trans (args.sp.trans (by rw [entryCall_rsp]; rfl))
  have rbpY : reg y.machine .rbp = reg s₀ .rsp + 8 + 368 := by
    have e := (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (yv 5 (by decide) (by decide)))
    have di : Llama2c.word c.args 7 = reg s₀ .rdi := by simp only [c, entryCall, Llama2c.word, argsOf_get]; rfl
    exact e.trans (args.object.trans (di.trans rdi))
  have fsY : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 = 0x418078 := by
    have e : (argsOf (Machine.ThreadContext.capture y.machine))[53].get 64 = w[53].get 64 :=
      congrArg (Value.get 64) (yv 53 (by decide) (by decide))
    have c53 := congrArg Prod.fst args.controls
    simp only [savedControls] at c53
    have hfs : c.args[53].get 64 = 0x418078 := slot.fs
    exact e.trans (c53.trans hfs)
  have dfY : (argsOf (Machine.ThreadContext.capture y.machine))[22].get 1 = 0 := by
    rw [yv 22 (by decide) (by decide)]
    have hdf : w[22] = c.args[22] := args.df
    rw [hdf]
    exact slot.df
  -- Saved words & return word
  have top0 : (reg s₀ .rsp + 8 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit := slot.top
  have savedY : ∀ save ∈ builderSaves,
      Composition.Word y.machine (reg s₀ .rsp - BitVec.ofNat 64 save.2) 8 (reg s₀ save.1).toNat := by
    intro save member
    have dLe : save.2 ≤ 48 := by revert save member; decide
    have addr : reg s₀ .rsp - BitVec.ofNat 64 save.2 = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 (976 + save.2) := by
      rw [BitVec.ofNat_add]; bv_omega
    have pos := w0.at_ (k := 976 + save.2) (by omega)
    rw [←addr] at pos
    have rd : Readable y.machine.external (reg s₀ .rsp - BitVec.ofNat 64 save.2) 8 :=
      readY (addr ▸ w0.readAt (k := 976 + save.2) (by omega) (by omega))
    have ld : memLoad y.machine.external (reg s₀ .rsp - BitVec.ofNat 64 save.2) 64 = reg s₀ save.1 :=
      (loadT _ 64).trans (savedAfterFirst cut slot rfl save member)
    exact Llama2c.Main.BuildTokenizerSampler.wordOfLoad rd (by decide) (by omega) ld
  have retY : Composition.Word y.machine (reg s₀ .rsp) 8 0x401220 := by
    have addr : reg s₀ .rsp = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 976 := by bv_omega
    have pos := w0.at_ (k := 976) (by decide)
    rw [←addr] at pos
    have rd0 : Readable s₀.external (reg s₀ .rsp) 8 := addr ▸ w0.readAt (k := 976) (by decide) (by decide)
    have ldFirst : memLoad (Build.firstMem c) (reg s₀ .rsp) 64 = memLoad s₀.external (reg s₀ .rsp) 64 := by
      apply frFirst.load rd0.1
      intro x hx
      obtain ⟨_, xhi, h1 | h2 | h3⟩ := firstRangeGeometry w0 rdi hx <;>
        exact w0.injective.apart rd0.1 xhi (by unfold NumDisjoint; dsimp only; rw [pos]; omega)
    exact keepPhysicalWord (by decide) rd0 (readY rd0) (by omega) ((loadT _ 64).trans ldFirst) slot.ret
  -- Kept bank, TransformerMem, initDone, Reentry
  have bankFirst : BytesKept s₀.external (Build.firstMem c) (frameKeep s₀) := frameKeepFirst slot rdi
  have bankY : BytesKept s₀.external y.machine.external (frameKeep s₀) := by
    intro r hr i hi
    have hbyte : memByte y.machine.external (r.1 + BitVec.ofNat 64 i) =
        memByte (Build.firstMem c) (r.1 + BitVec.ofNat 64 i) := by
      have read (q : Nat) : Machine.Platform.readByte k q = Machine.Platform.readByte (Build.firstMem c) q := by
        simp only [Machine.Platform.readByte, times.memory.1, times.memory.2.1]; rfl
      rw [store]
      simp only [memByte, X86.Machine.PhysicalMemory.read, read]
    exact hbyte.trans (bankFirst r hr i hi)
  have builtFirst : TransformerMem l H₀ (Build.firstMem c) (reg s₀ .rsp + 8) :=
    slot.transformerMem.stored bankFirst frFirst
  have builtY : TransformerMem l H₀ y.machine.external (reg s₀ .rsp + 8) := by
    rw [store]; exact transformerMemTimers builtFirst times
  have init0 : H₀.ctx.initDone ≠ 0 := by
    obtain ⟨n, owned⟩ := (slot.built.owns 9 (by decide)).resolve_left slot.built.classifier
    exact initOfAlloc slot.heap.inv owned
  have reY : Reentry y.machine := mallocReentry ag run (ripOfPc ag run pc)
  have frameY : TokFrame l entry H₀ (entry ++ p) H₀ y.machine 80 :=
    ⟨rspY, rbpY, savedY, retY, fsY, dfY, heapHereY, slot.layout, bankY, builtY,
     fun _ mem notMem => (notMem mem).elim,
     List.prefix_append entry p, outsideGap outside, kernelY, reY,
     ⟨⟨readY cut.shutdown.fini.1, (staticY (by decide)).trans cut.shutdown.fini.2⟩,
      ⟨readY cut.shutdown.weak.1, (staticY (by decide)).trans cut.shutdown.weak.2⟩,
      ⟨readY cut.shutdown.lock.1, (staticY (by decide)).trans cut.shutdown.lock.2⟩,
      readY cut.shutdown.tid, readY cut.shutdown.flag⟩,
     (staticY (by decide)).trans (cut.tid (by decide)),
     fun z => absurd z init0,
     slot.beforeChat.ofFields (by unfold Musl.Stdio.field; exact staticY (by decide))
       (by unfold Musl.Stdio.field; exact staticY (by decide))
       (by unfold Musl.Stdio.field; exact staticY (by decide))⟩
  -- BeforeFopen
  have restT := timers_rest times
  obtain ⟨bFirst, eqFirst⟩ := frFirst.eq
  have eqFirstBack : Build.firstMem c = {s₀.external with backing := (Build.firstMem c).backing} := by
    rw [eqFirst]
  have streamsFirst : Concrete.StdioInv l {s₀ with external := Build.firstMem c} H₀ :=
    streamsOnMain cut.files cut.files.noFiles eqFirstBack (fun a bits ha => staticFirst ha)
  have streamsY : Concrete.StdioInv l y.machine H₀ :=
    concreteStdioSameStore (concreteStdioTimers streamsFirst times) store
  have pipesY : y.machine.external.pipes = (atPrefix l entry).external.pipes := by
    have h1 : k.pipes = (Build.firstMem c).pipes := by have h := congrArg KernelData.pipes restT; exact h
    have h2 : (Build.firstMem c).pipes = s₀.external.pipes := by have h := congrArg KernelData.pipes eqFirst; exact h
    rw [store]; exact h1.trans h2
  have pristineY : Pristine l y.machine :=
    slot.pristine.ofFields
      (by simp only [Llama2c.pipeBytes, KernelData.pipe?, pipesY])
      (by simp only [Llama2c.pipeBytes, KernelData.pipe?, pipesY])
      (by unfold Musl.Stdio.field; rw [staticY (by decide), staticY (by decide)]; exact slot.pristine.empty)
      (fun f hf off ho => by
        unfold Musl.Stdio.field
        apply staticY
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ho
        rcases hf with rfl | rfl <;> rcases ho with rfl | rfl <;> decide)
  have pathY : ParsedPath H₀ y.machine.external (reg s₀ .rsp + 8) (reg s₀ .rsi) 116 := by
    obtain ⟨rdP, b0, b1, b2, loP, hiP, offP⟩ := slot.path
    have rdP' : Readable s₀.external (reg s₀ .rsi) 8 := rdP
    have loP' : (reg s₀ .rsp + 8 + 968).toNat ≤ (reg s₀ .rsi).toNat := loP
    have byteAt (off : Nat) (hoff : off < 8) :
        memLoad y.machine.external (reg s₀ .rsi + BitVec.ofNat 64 off) 8 =
          memLoad s₀.external (reg s₀ .rsi + BitVec.ofNat 64 off) 8 := by
      have pos := toNat_add_ofNat rdP'.1 hoff
      rw [loadT]
      apply frFirst.load (by rw [pos]; have := rdP'.1; omega)
      intro x hx
      obtain ⟨_, xhi, h1 | h2 | h3⟩ := firstRangeGeometry w0 rdi hx <;>
        exact w0.injective.apart (by rw [pos]; have := rdP'.1; omega) xhi
          (.inr (by dsimp only; rw [pos]; omega))
    have b0' : memLoad y.machine.external (reg s₀ .rsi) 8 = 47 := by
      have h := byteAt 0 (by decide)
      rw [BitVec.add_zero] at h
      exact h.trans b0
    exact ⟨readY rdP, b0', (byteAt 1 (by decide)).trans b1, (byteAt 2 (by decide)).trans b2,
      loP, hiP, offP⟩
  have openRoomY : Nonempty (OpenEntry.KernelRoom y.machine.external (reg s₀ .rsi) true) := by
    have cur0 : s₀.external.current = some l.tid := by
      have h1 : k.current = (Build.firstMem c).current := by have h := congrArg KernelData.current restT; exact h
      have h2 : (Build.firstMem c).current = s₀.external.current := by have h := congrArg KernelData.current eqFirst; exact h
      rw [←h2, ←h1, ←store]; exact run.current
    obtain ⟨room0⟩ := slot.openKernelRoom cut.kernel cut.files.endpoints cur0 slot.path.pathHigh
    have loP : (reg s₀ .rsp + 8 + 968).toNat ≤ (reg s₀ .rsi).toNat := slot.path.2.2.2.2.1
    have rdP : Readable s₀.external (reg s₀ .rsi) 8 := slot.path.1
    have room0' : OpenEntry.KernelRoom s₀.external (reg s₀ .rsi) true := room0
    obtain ⟨room1⟩ := Llama2c.ReadCheckpoint.kernelRoomKept room0' frFirst (fun x hx => by
      obtain ⟨_, xhi, h1 | h2 | h3⟩ := firstRangeGeometry w0 rdi hx <;>
        exact w0.injective.apart rdP.1 xhi (.inr (by dsimp only; omega)))
    rw [store]; exact kernelRoomTimers room1 times
  have zeroY : (Memory.space y.machine.external).mappingAt? 0 = none := by
    have sp : Memory.space y.machine.external = Memory.space s₀.external := by
      unfold Memory.space
      rw [store, times.memory.1]
      exact frFirst.space
    rw [sp]; exact slot.zero
  have filesY : BeforeFopen l entry H₀ y.machine :=
    ⟨streamsY, pristineY, pathY, openRoomY, tokenizerUnmapped physY, zeroY⟩
  have bytes := Build.mainAllocationsStack slot.layout slot.heap.inv w0 frFirst
    (fun _ hr => (firstRangeGeometry w0 rdi hr).1)
  have memory : FrontMemory s₀ H₀ y.machine.external := by
    refine ⟨?_, readY slot.compute.gs.1, (staticY (by decide)).trans slot.compute.gs.2⟩
    intro r hr i hi
    rw [store]
    exact (congrArg (fun m : KernelData => memByte m _) (timers_rest times)).trans (bytes r hr i hi)
  exact ⟨w, tableEntryOf target ag run heapY frameY physY account0 census filesY memory⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine

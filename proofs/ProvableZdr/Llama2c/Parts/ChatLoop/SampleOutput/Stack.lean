import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Memory

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior
open Musl.Stdio Llama2c.Calls Llama2c.ChatLoop.Output

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem bv_sub_sub_ps (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

theorem bv_sub_add_ps (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have eq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [eq]; bv_omega

theorem sp_add_toNat_ps {l entry m} (p : ChatPersistent l entry m)
    (off : BitVec 64) (h : off.toNat ≤ 3352) :
    (Alloc.sp (chatCaller entry) + off).toNat = (mainBase entry + 968).toNat - (3352 - off.toNat) := by
  have hEq : Alloc.sp (chatCaller entry) + off = (mainBase entry + 968) - BitVec.ofNat 64 (3352 - off.toNat) := by
    rw [chatCaller_sp_eq, ← bv_sub_add_ps _ 3352 off.toNat h]; simp
  rw [hEq]; exact p.window.at_ (by omega)

theorem sp_sub_toNat_ps {l entry m} (p : ChatPersistent l entry m)
    (off : BitVec 64) (h : 3352 + off.toNat ≤ 32712) :
    (Alloc.sp (chatCaller entry) - off).toNat = (mainBase entry + 968).toNat - (3352 + off.toNat) := by
  have hEq : Alloc.sp (chatCaller entry) - off = (mainBase entry + 968) - BitVec.ofNat 64 (3352 + off.toNat) := by
    rw [chatCaller_sp_eq, ← bv_sub_sub_ps]; simp
  rw [hEq]; exact p.window.at_ h

/-- The scanner and the caller's spill writes stay below chat's frame or in
    scratch bytes at offsets 64..79 and 96. -/
def StackWrites (entry : KernelState) (W : List Range) : Prop :=
  ∀ w ∈ W, ((mainBase entry + 968).toNat - 4472 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3255) ∧
    (w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat ∨
     ((Alloc.sp (chatCaller entry)).toNat + 64 ≤ w.1.toNat ∧
        w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat + 80) ∨
     ((Alloc.sp (chatCaller entry)).toNat + 96 ≤ w.1.toNat ∧
        w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat + 97))

theorem scanWrites {l entry store s out} (p : ChatPersistent l entry store)
    (hV4 : word out 4 = Alloc.sp (chatCaller entry)) :
    StackWrites entry (Decode.lookupWrites s (Decode.Lookup.previous s out == 1) out ++
      Decode.Scan.writes s (Decode.Lookup.previous s out == 1) out) := by
  have hSpNat := p.frameNat.2.1
  have hLow := p.window.low
  have h64 : (word out 4 + 64).toNat = (mainBase entry + 968).toNat - 3288 := by
    rw [hV4]; exact sp_add_toNat_ps p 64 (by decide)
  have h72 : (word out 4 + 72).toNat = (mainBase entry + 968).toNat - 3280 := by
    rw [hV4]; exact sp_add_toNat_ps p 72 (by decide)
  have h96 : (word out 4 + 96).toNat = (mainBase entry + 968).toNat - 3256 := by
    rw [hV4]; exact sp_add_toNat_ps p 96 (by decide)
  have hSub8 : (word out 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hV4]; exact sp_sub_toNat_ps p 8 (by decide)
  have hBot : (Decode.Scan.bottom out).toNat = (mainBase entry + 968).toNat - 4472 := by
    unfold Decode.Scan.bottom; rw [hV4]; exact sp_sub_toNat_ps p 1120 (by decide)
  intro w hw
  rcases List.mem_append.mp hw with hLu | hSc
  · unfold Decode.lookupWrites at hLu
    split at hLu
    · cases s with
      | initial => cases hLu
      | subsequent =>
        simp only [Decode.Bos.writes, List.mem_singleton] at hLu; subst hLu
        exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
    · cases hLu
  · unfold Decode.Scan.writes at hSc
    rcases List.mem_append.mp hSc with hPre | hPost
    · rcases List.mem_append.mp hPre with hSl | hPush
      · generalize (Decode.Lookup.previous s out == 1) = bos at hSl
        cases s with
        | initial =>
          cases bos with
          | false =>
            simp only [Decode.Scan.slots, List.mem_singleton] at hSl; subst hSl
            exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
          | true =>
            simp only [Decode.Scan.slots, List.mem_singleton] at hSl; subst hSl
            exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
        | subsequent =>
          cases bos with
          | true =>
            simp only [Decode.Scan.slots, List.mem_singleton] at hSl; subst hSl
            exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
          | false =>
            simp only [Decode.Scan.slots, List.mem_cons, List.not_mem_nil, or_false] at hSl
            rcases hSl with rfl | rfl <;>
              exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
      · obtain rfl := List.mem_singleton.mp hPush
        exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inl (by dsimp only; omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hPost
      rcases hPost with rfl | rfl
      · exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inr (.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
      · have hSf : Musl.Fmt.sscanfFrame = 1112 := rfl
        exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inl (by dsimp only; omega)⟩

theorem afterStack {l entry} {lc : Loop.Context} {store k W J phase epoch user pos}
    (hCal : lc.caller = chatCaller entry) (hFiles : lc.files = []) (hEnv : lc.env = heapEnv l)
    (hFacts : lc.heapFacts = ChatVisitHeap l entry) (slot : lc.sortedSlot = mainBase entry + 384)
    (p : ChatPersistent l entry store)
    (mem : Loop.ReservedPipeMemoryAt l lc store J phase epoch user pos)
    (fr : KeptBytes store k W) (hWBounds : StackWrites entry W) :
    Loop.ReservedPipeMemoryAt l lc k J phase epoch user pos ∧
    ChatPersistent l entry k ∧ Loop.pipeSpent l k = Loop.pipeSpent l store ∧
    memLoad k (Alloc.sp lc.caller + 92) 32 = memLoad store (Alloc.sp lc.caller + 92) 32 ∧
    memLoad k (mainBase entry + 384) 64 = memLoad store (mainBase entry + 384) 64 := by
  have hSpEq := chatCaller_sp_eq entry
  obtain ⟨_,hSpNat,hLow,hSb,hLim⟩ := p.frameNat
  have hHi := p.window.high
  have hHigh : ∀ w ∈ W,
      0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw; have b := (hWBounds w hw).1; exact ⟨by omega, by omega⟩
  have hDisjSlot {off n : Nat} (h1 : off + n ≤ 2384)
      (hOut : off + n ≤ 64 ∨ (80 ≤ off ∧ off + n ≤ 96) ∨ 97 ≤ off) :
      ∀ w ∈ W,
        NumDisjoint (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off, n) w := by
    have hA : (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (3352 - off) := by
      rw [hSpEq, bv_sub_add_ps _ 3352 off (by omega)]; exact p.window.at_ (by omega)
    intro w hw
    rcases (hWBounds w hw).2 with hB | ⟨h64, h80⟩ | ⟨h96, h97⟩
    · exact .inr (by dsimp only; omega)
    · rcases hOut with hLo | ⟨hM1, hM2⟩ | hHiO
      · exact .inl (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
    · rcases hOut with hLo | ⟨hM1, hM2⟩ | hHiO
      · exact .inl (by dsimp only; omega)
      · exact .inl (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
  have hLocal : ∀ w ∈ W,
      ChatLocalWrite entry w ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w := by
    intro w hw
    have b := (hWBounds w hw).1
    have hInEnd : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    exact ⟨.inl ⟨4472, 3255, by decide, by decide, b.1, b.2, (hDisjSlot (off := 8) (n := 8) (by decide) (.inl (by decide)) w hw).symm⟩,
      .inl (by dsimp only; omega),
      hDisjSlot (off := 1167) (n := 1) (by decide) (.inr (.inr (by decide))) w hw⟩
  have pK : ChatPersistent l entry k :=
    p.afterLocalWrites fr (fun w hw => (hLocal w hw).1) (fun w hw => (hLocal w hw).2.1) (fun w hw => (hLocal w hw).2.2)
  have hCountEq : memLoad k (Alloc.sp lc.caller + 92) 32 = memLoad store (Alloc.sp lc.caller + 92) 32 := by
    rw [hCal]
    have hA : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 :=
      sp_add_toNat_ps p 92 (by decide)
    apply fr.load (by change (Alloc.sp (chatCaller entry) + 92).toNat + 4 ≤ Memory.userLimit; omega)
    intro w hw
    exact p.window.injective.apart (by change (Alloc.sp (chatCaller entry) + 92).toNat + 4 ≤ Memory.userLimit; omega)
      (hHigh w hw).2 (hDisjSlot (off := 92) (n := 4) (by decide) (.inr (.inl ⟨by decide, by decide⟩)) w hw)
  have hSpentEq : Loop.pipeSpent l k = Loop.pipeSpent l store :=
    spentHigh p.window.injective fr hHigh
  have hHeapW : ∀ w ∈ W,
      w.1.toNat + w.2 ≤ Memory.userLimit ∧
      ((0x419000 ≤ w.1.toNat ∧ ∀ r ∈ J.regions, NumDisjoint r.range w) ∨ ∃ a ∈ J.allocs, Within w a) := by
    intro w hw
    have b := (hWBounds w hw).1
    refine ⟨by omega, .inl ⟨by omega, fun r hr => ?_⟩⟩
    obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
    rw [p.window.base] at fxLo fxHi
    have hInFx : Within w fx := ⟨by omega, by omega⟩
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInFx ((hEnv ▸ mem.heap).1.regionsForeign r hr fx hfx)
  have hSlots : ∀ off bits, Loop.liveSlot off bits →
      ∀ w ∈ W,
        NumDisjoint (Alloc.sp lc.caller + BitVec.ofNat 64 off, bits / 8) w := by
    intro off bits hLive w hw
    rw [hCal]
    rcases hLive with hMem | ⟨rfl, hWat⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hDisjSlot (off := 16) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 24) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 32) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 44) (n := 4) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 48) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 56) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 92) (n := 4) (by decide) (.inr (.inl ⟨by decide, by decide⟩)) w hw
    · rcases hWat with rfl | rfl | ⟨i, rfl⟩
      · exact hDisjSlot (off := 8) (n := 8) (by decide) (.inl (by decide)) w hw
      · exact hDisjSlot (off := 2376) (n := 8) (by decide) (.inr (.inr (by decide))) w hw
      · exact hDisjSlot (off := 2328 + 8 * i.val) (n := 8) (by have := i.isLt; omega) (.inr (.inr (by omega))) w hw
  have hText : ∀ w ∈ W,
      NumDisjoint (Alloc.sp lc.caller + 656, user.length + 1) w := by
    rw [hCal]; intro w hw
    exact hDisjSlot (off := 656) (n := user.length + 1) (by have := mem.userFit; omega) (.inr (.inr (by decide))) w hw
  have hTokens : ∀ w ∈ W,
      NumDisjoint (lc.tokens, 4608) w := by
    intro w hw
    obtain ⟨r, hr, _, hLoR, hHiR⟩ := (hEnv ▸ mem.heap).1.allocsGroup _ mem.allocated
    obtain ⟨_, hReg⟩ := (hHeapW w hw).2.resolve_right (by
      rintro ⟨a, ha, hWa⟩
      obtain ⟨r', hr', _, hLoR', hHiR'⟩ := (hEnv ▸ mem.heap).1.allocsGroup a ha
      obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
      rw [p.window.base] at fxLo fxHi
      have b := (hWBounds w hw).1
      have hDisjFx := (hEnv ▸ mem.heap).1.regionsForeign r' hr' fx hfx
      have hW1 := hWa.1; have hW2 := hWa.2
      rcases hDisjFx with h1 | h2
      · change r'.base.toNat + r'.len ≤ fx.1.toNat at h1; omega
      · change fx.1.toNat + fx.2 ≤ r'.base.toNat at h2; omega)
    exact NumDisjoint.within ⟨hLoR, hHiR⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩ (hReg r hr)
  have hStorageK := (mem.toStorage.afterWritesAt fr hHeapW hSlots hText hTokens (mem.quiet.afterWrites fr)).1
  have hKsK : { ({ l.initial with external := store }) with external := k } = { l.initial with external := k } := rfl
  have hStdioK : PipeStdioInv l (FileHeap.owns J) lc.files { l.initial with external := k } := by
    rw [hFiles]
    exact hKsK ▸ Prompt.stackWindow (s := { l.initial with external := store }) (hFiles ▸ mem.stdio) fr
      (p.stackApart hHigh)
      (fun i hi w hw => p.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hHigh w hw))
  have hInputK : ChatInputAt l { l.initial with external := k } phase :=
    hKsK ▸ Prompt.inputAfterStack (s := { l.initial with external := store }) mem.input (hFiles ▸ mem.stdio).staticIn fr
      (p.stackApart hHigh)
      (fun i hi w hw => p.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hHigh w hw))

  have visit : ChatVisitHeap l entry store J := hFacts ▸ mem.facts
  obtain ⟨visit',sorted⟩ := visit.afterKept p fr (fun w hw => (hLocal w hw).1)
  have task : CallsTaskEntry k lc.tid := by
    obtain ⟨_,he⟩ := fr.eq
    exact mem.task.of_tasks (by rw [he]) (by rw [he])
  exact ⟨⟨⟨hStorageK,hStdioK,hInputK,mem.userFit,task⟩,hFacts ▸ visit',
    mem.reserve.transport (p.sameProcess pK) (slot ▸ sorted)⟩, pK,hSpentEq,hCountEq,sorted⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput

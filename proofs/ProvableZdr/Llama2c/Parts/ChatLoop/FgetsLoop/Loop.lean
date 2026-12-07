import ProvableZdr.Llama2c.Parts.ChatLoop.FgetsLoop.Timers

namespace ProvableZdr.Llama2c.Parts.ChatLoop.FgetsLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Musl.Stdio
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior Parts.Chat Parts.Chat.NativePrompt

attribute [local irreducible] X86Proofs.memStore

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

/-! ### 1. Small arithmetic, frame, and write-footprint helpers -/

private theorem bv_sub_sub_l (x : Ptr) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv_sub_add_l (x : Ptr) (a b : Nat) (h : b ≤ a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have h1 : BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b = BitVec.ofNat 64 a := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  bv_omega

private theorem bv_add_add_l (x : Ptr) (a b : Nat) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem idxOf_eq_length_of_not_mem_l {α : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {xs : List α}, a ∉ xs → xs.idxOf a = xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have hne : (x == a) = false := beq_eq_false_iff_ne.mpr (fun he => h (he ▸ List.mem_cons_self))
    simp [List.idxOf_cons, hne, idxOf_eq_length_of_not_mem_l (fun hm => h (List.mem_cons_of_mem x hm))]

private theorem taskEntry_of_kept_l {m k : KernelData} {W : List Range} {tid : Tid}
    (fr : KeptBytes m k W) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_, eq⟩ := fr.eq
  exact ⟨by rw [eq]; exact h.current, fun t' tk ht' => h.alone t' tk (by rw [eq] at ht'; exact ht')⟩

private theorem pipeFrame_of_kept {l m m' W} (k : KeptBytes m m' W)
    (h : PipeFrame l { l.initial with external := m }) :
    PipeFrame l { l.initial with external := m' } := by
  obtain ⟨_, eq⟩ := k.eq
  rw [eq]
  exact ⟨h.stdin, h.stdout, h.stderr, h.identities, h.source, h.closed, h.sink, h.reader⟩

private theorem userSentinelAfter {l entry} {t : Turn} {g : Gate} {m m'}
    (geom : FgetsGeom entry g.c (guideDestOff t.site))
    (pM : ChatPersistent l entry m)
    (hFbk : FgetsBytesKept entry (g.c.rsp - 48) (Fgets.dest g.c) m m')
    (hSent : Prompt.Sentinel m' (Fgets.dest g.c)) :
    memLoad m' (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
  by_cases hSame : Fgets.dest g.c + 511 = Alloc.sp (chatCaller entry) + 1167
  · exact hSame ▸ hSent
  · have hSpB := geom.sp48_bounds pM
    have hDLo := geom.hDstLo; have hDHi := geom.hDstHi
    have hHi := pM.window.high
    have hDN : (Fgets.dest g.c).toNat = (mainBase entry + 968).toNat - guideDestOff t.site := by
      rw [geom.hDst]; exact pM.window.at_ (by omega)
    have hU : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
      rw [chatCaller_sp_eq]; exact bv_sub_add_l _ 3352 1167 (by decide)
    have hUNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      rw [hU]; exact pM.window.at_ (by decide : 2185 ≤ 32712)
    have hD511 : Fgets.dest g.c + 511 = (mainBase entry + 968) - BitVec.ofNat 64 (guideDestOff t.site - 511) := by
      rw [geom.hDst]; exact bv_sub_add_l _ (guideDestOff t.site) 511 (by omega)
    have hNot2696 : guideDestOff t.site ≠ 2696 := fun hEq => hSame (by rw [hD511, hEq, hU])
    exact (hFbk.loadAboveOutsideDest pM hSpB.2.1 (by omega) (by change _ + 1 ≤ _; omega)
      (.inr (by omega))).trans pM.userSentinel

/-- Classification of every memory write performed by pure `fgets` loop transitions. -/
private inductive FgetsWrite (g : Gate) (allowCursor : Bool) (P : Nat → Nat → Prop) : Range → Prop
  | scratch : FgetsWrite g allowCursor P (Fgets.scratch g.c, 8)
  | scratch8 : FgetsWrite g allowCursor P (Fgets.scratch g.c - 8, 8)
  | cursor (h : allowCursor = true) : FgetsWrite g allowCursor P (stdin + 8, 8)
  | dest (off len : Nat) (hFit : off + len ≤ 512) (hP : P off len) :
      FgetsWrite g allowCursor P (Fgets.dest g.c + BitVec.ofNat 64 off, len)

private theorem destAdd_toNat {l entry} {t : Turn} {g : Gate} {m}
    (geom : FgetsGeom entry g.c (guideDestOff t.site))
    (pM : ChatPersistent l entry m) {off : Nat} (hOff : off ≤ 512) :
    (Fgets.dest g.c + BitVec.ofNat 64 off).toNat = (Fgets.dest g.c).toNat + off := by
  have hB := (geom.dest_bounds pM).2.2; have hLim : Memory.userLimit < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem FgetsWrite.scratch_bounds {l entry} {t : Turn} {g : Gate} {m}
    (geom : FgetsGeom entry g.c (guideDestOff t.site)) (pM : ChatPersistent l entry m) :
    (Fgets.scratch g.c = (mainBase entry + 968) - BitVec.ofNat 64 3440) ∧
    (Fgets.scratch g.c - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448) ∧
    ((Fgets.scratch g.c).toNat = (mainBase entry + 968).toNat - 3440) ∧
    ((Fgets.scratch g.c - 8).toNat = (mainBase entry + 968).toNat - 3448) := by
  have h1 : Fgets.scratch g.c = (mainBase entry + 968) - BitVec.ofNat 64 3440 := by
    unfold Fgets.scratch; rw [geom.hRsp]; change _ - BitVec.ofNat 64 80 = _; rw [bv_sub_sub_l]
  have h2 : Fgets.scratch g.c - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
    rw [h1]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_l]
  exact ⟨h1, h2, by rw [h1]; exact pM.window.at_ (by decide : 3440 ≤ 32712),
    by rw [h2]; exact pM.window.at_ (by decide : 3448 ≤ 32712)⟩

private theorem FgetsWrite.localAndKept {l entry} {t : Turn} {g : Gate} {m allowCursor P r}
    (geom : FgetsGeom entry g.c (guideDestOff t.site))
    (pM : ChatPersistent l entry m) (hw : FgetsWrite g allowCursor P r) :
    ChatLocalWrite entry r ∧
      (((mainBase entry + 968).toNat - 32712 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (g.c.rsp - 48).toNat) ∨
        Within r (Fgets.dest g.c, 512) ∨ Within r (stdin, Musl.Stdio.fileBytes) ∨
        Within r (0x4177e0, 1032) ∨ Within r (0x4180ac, 4)) := by
  have hSpB := geom.sp48_bounds pM
  have ⟨hScrEq, hScr8Eq, hScrN, hScr8N⟩ := FgetsWrite.scratch_bounds geom pM
  cases hw with
  | scratch =>
    have sf := pM.belowChatSp_facts (w := (Fgets.scratch g.c, 8)) (k := 3440) (by decide) (by decide) (by dsimp only; decide) hScrEq
    exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  | scratch8 =>
    have sf := pM.belowChatSp_facts (w := (Fgets.scratch g.c - 8, 8)) (k := 3448) (by decide) (by decide) (by dsimp only; decide) hScr8Eq
    exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  | cursor _ =>
    exact ⟨.inr (.inl (by unfold Within; decide)), .inr (.inr (.inl (by unfold Within; decide)))⟩
  | dest off len hFit _ =>
    have aEq := destAdd_toNat geom pM (show off ≤ 512 by omega)
    exact ⟨geom.destSub_localWrite pM hFit, .inr (.inl (by unfold Within; dsimp only; rw [aEq]; omega))⟩

private theorem FgetsWrite.apartSlot {l entry} {t : Turn} {g : Gate} {m allowCursor P r}
    (geom : FgetsGeom entry g.c (guideDestOff t.site))
    (pM : ChatPersistent l entry m) (hw : FgetsWrite g allowCursor P r)
    {i : Fgets.Slot} (hi : i.val ≤ 6) :
    Apart m (StackWords.slot g.c i) 8 r.1 r.2 := by
  have hDstB := geom.dest_bounds pM
  have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hDLo := geom.hDstLo; have hDHi := geom.hDstHi
  have hDN : (Fgets.dest g.c).toNat = (mainBase entry + 968).toNat - guideDestOff t.site := by
    rw [geom.hDst]; exact pM.window.at_ (by omega)
  have sNat : (StackWords.slot g.c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
    rw [geom.slot_eq i]; exact pM.window.at_ (by omega)
  have ⟨_, _, hScrN, hScr8N⟩ := FgetsWrite.scratch_bounds geom pM
  cases hw with
  | scratch => exact pM.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
  | scratch8 => exact pM.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
  | cursor _ =>
    have hIn8 : (stdin + 8 : Ptr).toNat + 8 ≤ 0x419000 := by decide
    exact pM.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
  | dest off len hFit _ =>
    have aEq := destAdd_toNat geom pM (show off ≤ 512 by omega)
    exact pM.window.injective.apart (by omega) (by dsimp only; rw [aEq]; omega) (.inl (by dsimp only; rw [aEq]; omega))

private theorem FgetsWrite.apartStdin {l entry} {t : Turn} {g : Gate} {m allowCursor P r}
    (geom : FgetsGeom entry g.c (guideDestOff t.site))
    (pM : ChatPersistent l entry m) (hw : FgetsWrite g allowCursor P r)
    {off bits : Nat} (hPos : 0 < bits / 8) (hFitIn : off + bits / 8 ≤ Musl.Stdio.fileBytes)
    (hCur : allowCursor = true → (off = 0 ∧ bits = 32) ∨ 16 ≤ off) :
    Apart m (stdin + BitVec.ofNat 64 off) (bits / 8) r.1 r.2 := by
  have hDstB := geom.dest_bounds pM
  have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have ⟨_, _, hScrN, hScr8N⟩ := FgetsWrite.scratch_bounds geom pM
  have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
  have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have hInLim : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by decide
  cases hw with
  | scratch => exact pM.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
  | scratch8 => exact pM.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
  | cursor hAllow =>
    have hDisj : NumDisjoint (stdin + BitVec.ofNat 64 off, bits / 8) (stdin + 8, 8) := by
      rcases hCur hAllow with ⟨rfl, rfl⟩ | h16
      · unfold NumDisjoint; decide
      · exact .inr (by dsimp only; rw [addr]; have : (stdin + 8 : Ptr).toNat = stdin.toNat + 8 := (by decide); omega)
    exact pM.window.injective.apart (by rw [addr]; omega) (by decide) hDisj
  | dest dOff len hFit _ =>
    have aEq := destAdd_toNat geom pM (show dOff ≤ 512 by omega)
    exact pM.window.injective.apart (by rw [addr]; omega) (by dsimp only; rw [aEq]; omega) (.inl (by dsimp only; rw [addr, aEq]; omega))

private theorem FgetsWrite.aboveStatic {l entry} {t : Turn} {g : Gate} {m P r}
    (geom : FgetsGeom entry g.c (guideDestOff t.site))
    (pM : ChatPersistent l entry m) (hw : FgetsWrite g false P r) :
    0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit := by
  have hDstB := geom.dest_bounds pM
  have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have ⟨_, _, hScrN, hScr8N⟩ := FgetsWrite.scratch_bounds geom pM
  cases hw with
  | scratch => exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  | scratch8 => exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  | cursor h => cases h
  | dest off len hFit _ =>
    have aEq := destAdd_toNat geom pM (show off ≤ 512 by omega)
    exact ⟨by dsimp only; rw [aEq]; omega, by dsimp only; rw [aEq]; omega⟩

private theorem FgetsWrite.apartDestAt {l entry} {t : Turn} {g : Gate} {m allowCursor P r}
    (geom : FgetsGeom entry g.c (guideDestOff t.site))
    (pM : ChatPersistent l entry m) (hw : FgetsWrite g allowCursor P r)
    {idx : Nat} (hIdx : idx < 512) (hDisj : ∀ off len, P off len → idx < off ∨ off + len ≤ idx) :
    Apart m (Fgets.dest g.c + BitVec.ofNat 64 idx) 1 r.1 r.2 := by
  have hDstB := geom.dest_bounds pM
  have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hDLo := geom.hDstLo; have hDHi := geom.hDstHi
  have hDN : (Fgets.dest g.c).toNat = (mainBase entry + 968).toNat - guideDestOff t.site := by
    rw [geom.hDst]; exact pM.window.at_ (by omega)
  have iEq := toNat_add_ofNat hDstB.2.2 hIdx
  have ⟨_, _, hScrN, hScr8N⟩ := FgetsWrite.scratch_bounds geom pM
  cases hw with
  | scratch => exact pM.window.injective.apart (by rw [iEq]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [iEq]; omega))
  | scratch8 => exact pM.window.injective.apart (by rw [iEq]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [iEq]; omega))
  | cursor _ =>
    have hIn8 : (stdin + 8 : Ptr).toNat + 8 ≤ 0x419000 := by decide
    exact pM.window.injective.apart (by rw [iEq]; omega) (by decide) (.inr (by dsimp only; rw [iEq]; omega))
  | dest off len hFit hP =>
    have aEq := destAdd_toNat geom pM (show off ≤ 512 by omega)
    exact pM.window.injective.apart (by rw [iEq]; omega) (by dsimp only; rw [aEq]; omega)
      (match hDisj off len hP with
       | .inl h => .inl (by dsimp only; rw [iEq, aEq]; omega)
       | .inr h => .inr (by dsimp only; rw [iEq, aEq]; omega))

private theorem block_ne_of_label {b1 b2 f1 f2 v1 v2 m1 m2 s1 s2} (hne : b1 ≠ b2) :
    Fgets.block b1 f1 v1 m1 s1 ≠ Fgets.block b2 f2 v2 m2 s2 :=
  fun h => hne (congrArg Thread.label h)

private theorem loadStdin_of_writes {l entry} {t : Turn} {g : Gate} {m m' allowCursor P W}
    (geom : FgetsGeom entry g.c (guideDestOff t.site))
    (pM : ChatPersistent l entry m) (k : KeptBytes m m' W)
    (hW : ∀ r ∈ W, FgetsWrite g allowCursor P r)
    {off bits : Nat} (hPos : 0 < bits / 8) (hFitIn : off + bits / 8 ≤ Musl.Stdio.fileBytes)
    (hCur : allowCursor = true → (off = 0 ∧ bits = 32) ∨ 16 ≤ off) :
    field m' stdin off bits = field m stdin off bits := by
  have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
  have hInLim : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by decide
  exact k.load (by rw [addr]; omega) fun r hr => (hW r hr).apartStdin geom pM hPos hFitIn hCur

private theorem loadDestAt_of_writes {l entry} {t : Turn} {g : Gate} {m m' allowCursor P W}
    (geom : FgetsGeom entry g.c (guideDestOff t.site))
    (pM : ChatPersistent l entry m) (k : KeptBytes m m' W)
    (hW : ∀ r ∈ W, FgetsWrite g allowCursor P r)
    {idx : Nat} (hIdx : idx < 512) (hDisj : ∀ off len, P off len → idx < off ∨ off + len ≤ idx) :
    memLoad m' (Fgets.dest g.c + BitVec.ofNat 64 idx) 8 = memLoad m (Fgets.dest g.c + BitVec.ofNat 64 idx) 8 := by
  have iEq := toNat_add_ofNat (geom.dest_bounds pM).2.2 hIdx
  exact k.load (by change _ + 1 ≤ _; rw [iEq]; have := (geom.dest_bounds pM).2.2; omega)
    fun r hr => (hW r hr).apartDestAt geom pM hIdx hDisj

private theorem afterNoCursorWrites {l entry} {t : Turn} {g : Gate} {m m' P W rem lost} {phase : ChatInputPhase}
    (geom : FgetsGeom entry g.c (guideDestOff t.site))
    (pM : ChatPersistent l entry m)
    (hStdio : PipeStdioInv l (FileHeap.owns t.J) [] { l.initial with external := m })
    (hWin : PipeInputWindow l { l.initial with external := m } rem)
    (hSplit : phase.remaining l = lost ++ rem)
    (k : KeptBytes m m' W) (hW : ∀ r ∈ W, FgetsWrite g false P r)
    (hSent : Prompt.Sentinel m' (Fgets.dest g.c)) :
    FgetsBytesKept entry (g.c.rsp - 48) (Fgets.dest g.c) m m' ∧
    ChatPersistent l entry m' ∧
    PipeInputWindow l { l.initial with external := m' } rem ∧
    PipeStdioInv l (FileHeap.owns t.J) [] { l.initial with external := m' } ∧
    Loop.pipeSpent l m' = Loop.pipeSpent l m := by
  have hSpB := geom.sp48_bounds pM
  have hDstB := geom.dest_bounds pM
  have hFbk : FgetsBytesKept entry (g.c.rsp - 48) (Fgets.dest g.c) m m' :=
    FgetsBytesKept.of_kept pM k (fun r hr => ((hW r hr).localAndKept geom pM).2) hSpB.2.2 hDstB.2.2
  have hLoadIn {off bits} (hp : 0 < bits / 8) (hf : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field m' stdin off bits = field m stdin off bits :=
    loadStdin_of_writes geom pM k hW hp hf (fun h => by cases h)
  obtain ⟨_, eq⟩ := k.eq
  have hEof : (field m' stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.source = [] ∧
      field m' stdin 8 64 = field m' stdin 16 64 := by
    rw [hLoadIn (by decide) (by decide), hLoadIn (by decide) (by decide), hLoadIn (by decide) (by decide)]
    simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, eq] using pM.stdinEof
  have p' : ChatPersistent l entry m' :=
    pM.afterLocalWritesWith k (fun r hr => ((hW r hr).localAndKept geom pM).1)
      hEof (userSentinelAfter geom pM hFbk hSent)
  have hWin' : PipeInputWindow l { l.initial with external := m' } rem :=
    hWin.afterWrites k (hLoadIn (by decide) (by decide)) (hLoadIn (by decide) (by decide))
      fun _ hi r hr => pM.apartFromStatic (ChatPersistent.stdinLiveByteBound hStdio.staticIn hi)
        ((hW r hr).aboveStatic geom pM)
  have hRep' : FileRep m' stdin .stdin :=
    hStdio.staticIn.words (k.readable hStdio.staticIn.readable) (k.writable hStdio.staticIn.writable)
      (k.readable hStdio.staticIn.bufRead) (k.writable hStdio.staticIn.bufWrite)
      fun _ _ hm => hLoadIn (repWordsFit _ hm).1 (repWordsFit _ hm).2
  obtain ⟨stdio', hSpent'⟩ := stdioInv_of_fgetsKept pM hStdio hFbk hDstB.1 k.space
    (pipeFrame_of_kept k hStdio.pipes) (by simp [KernelData.pipe?, eq]) hRep'
    (stdinWindow_of_suffix hSplit hWin')
  exact ⟨hFbk, p', hWin', stdio', hSpent'⟩

/-! ### 2. Loop invariants at `block 17`, drained `block 28`, and post-refill `block 29` -/

/-- Shared loop state across `block 17`, drained `block 28`, and post-refill `block 29`. -/
structure LoopBase (l : Launch) (ds : List Decision) (t : Turn) (g : Gate)
    (filled : Nat) (prefix_ : List UInt8) (v : Regs) (m : KernelData)
    (p : List Decision) (x : State Img.image) : Prop where
  prefLen : prefix_.length = filled
  copied : ∀ i (hi : i < filled),
    memLoad m (Fgets.dest g.c + BitVec.ofNat 64 i) 8 = (prefix_[i]'(by rw [prefLen]; exact hi)).toBitVec
  mark : Mark l ds t.J t.visits p x
  stdio : PipeStdioInv l (FileHeap.owns t.J) [] { l.initial with external := m }
  task : CallsTaskEntry m l.tid
  frame : Fgets.ExitFrame g.c m
  regs : Fgets.Registers g.c v
  df : v[22] = g.regs[22]
  pos : word v 12 = Fgets.dest g.c + BitVec.ofNat 64 filled
  left : word v 15 = BitVec.ofNat 64 (511 - filled)
  sent : Prompt.Sentinel m (Fgets.dest g.c)
  fbk : FgetsBytesKept (atPrefix l ds) (g.c.rsp - 48) (Fgets.dest g.c) (Fgets.pushed g.c) m
  space : m.currentSpace? = (Fgets.pushed g.c).currentSpace?
  fs : m.fileSystem = (Fgets.pushed g.c).fileSystem
  spent : Loop.pipeSpent l m = Loop.pipeSpent l (Fgets.pushed g.c)

/-- Invariant at `Fgets.block 17` during a non-empty LF-terminated line read. -/
structure LoopInv (l : Launch) (ds : List Decision) (t : Turn) (g : Gate)
    (nextPhase : ChatInputPhase) (filled : Nat) (prefix_ restBody : List UInt8)
    (v : Regs) (m : KernelData) (p : List Decision) (x : State Img.image)
    : Prop extends LoopBase l ds t g filled prefix_ v m p x where
  fit : filled + restBody.length ≤ 510
  split : t.phase.remaining l = prefix_ ++ ((restBody ++ [10]) ++ nextPhase.remaining l)
  no0 : (0 : UInt8) ∉ prefix_ ++ restBody
  no10 : (10 : UInt8) ∉ restBody
  run : Running x l.tid (Fgets.block 17 Img.Fn.fgets.b17 v m (Guide.readFrames t.site mainCaller))
  win : PipeInputWindow l { l.initial with external := m } ((restBody ++ [10]) ++ nextPhase.remaining l)

theorem LoopInv.persistent {l ds t g nextPhase filled prefix_ restBody v m p x}
    (h : LoopInv l ds t g nextPhase filled prefix_ restBody v m p x) :
    ChatPersistent l (atPrefix l ds) m :=
  by
  have hm : m = x.machine.external := (running_relation h.mark.agrees h.run).store
  exact hm.symm ▸ h.mark.persistent

/-- Invariant at drained `Fgets.block 28` ready for `refill`. -/
structure DrainedInv (l : Launch) (ds : List Decision) (t : Turn) (g : Gate)
    (nextPhase : ChatInputPhase) (filled : Nat) (prefix_ restBody : List UInt8)
    (v : Regs) (m : KernelData) (p : List Decision) (x : State Img.image)
    : Prop extends LoopBase l ds t g filled prefix_ v m p x where
  fit : filled + restBody.length ≤ 510
  split : t.phase.remaining l = prefix_ ++ ((restBody ++ [10]) ++ nextPhase.remaining l)
  no0 : (0 : UInt8) ∉ prefix_ ++ restBody
  no10 : (10 : UInt8) ∉ restBody
  run : Running x l.tid (Fgets.block 28 Img.Fn.fgets.b28 v m (Guide.readFrames t.site mainCaller))
  drained : field m Musl.Stdio.stdin 8 64 = field m Musl.Stdio.stdin 16 64
  win : PipeInputWindow l { l.initial with external := m } ((restBody ++ [10]) ++ nextPhase.remaining l)

/-! ### 3. Case 0: Empty remaining input (`t.phase.remaining l = []`) -/

theorem emptyCase {l ds t g p x}
    (pure : PureTransport l ds) (refill : Refill l ds) (root : GatewayRoot l ds t g)
    (mark : Mark l ds t.J t.visits p x)
    (run : Running x l.tid (Fgets.block 17 Img.Fn.fgets.b17 g.regs (Fgets.pushed g.c) (Guide.readFrames t.site mainCaller)))
    (hEmpty : t.phase.remaining l = []) :
    Chunk .input l ds t.J t.visits (ReadBackOf l ds t g) p x := by
  let k0 := Fgets.pushed g.c
  have hWin0 : PipeInputWindow l { l.initial with external := k0 } [] :=
    hEmpty ▸ pipeInputWindow_of_ext rfl root.gw.gateway.window
  obtain ⟨hDrained, _⟩ := PipeInputWindow.drained hWin0
  obtain ⟨w28, path17, regs28, pos28, left28, df28⟩ :=
    fgetsEmptyToB28 (filled := 0) (s := [])
      (root.gw.memory.stdio.staticIn.readable.sub (by decide) (by decide))
      (root.gw.memory.stdio.staticIn.readable.sub (by decide) (by decide))
      hDrained root.gw.gateway.regs (by simpa using root.gw.gateway.dest) (by simpa using root.gw.gateway.capacity)
  apply bind (pureStep pure mark rfl rfl (block_ne_of_label (by decide)) run path17)
  rintro q y ⟨cur, run28, el⟩
  have hFbk := timers_fgetsBytesKept el (FgetsBytesKept.refl (atPrefix l ds) (g.c.rsp - 48) (Fgets.dest g.c) k0)
  have hMark28 := root.mark cur (root.p0.afterTimers el) hFbk (timers_space el) (timers_fs el)
  have hDr28 : field y.machine.external Musl.Stdio.stdin 8 64 = field y.machine.external Musl.Stdio.stdin 16 64 := by
    unfold field; rw [timers_memLoad el, timers_memLoad el]; exact hDrained
  have hRef := refill (filled := 0) (lost := []) (rem := []) root.gw hMark28 run28
    (by decide) (by simpa using hEmpty) (fun _ => ⟨rfl, rfl⟩)
    (Loop.stdioAfterTimers root.gw.memory.stdio el) (timers_taskEntry el root.gw.memory.task)
    (timers_exitFrame el (exitFrame0 root.gw)) regs28 df28 pos28 left28 hDr28
    (Guide.windowAfterTimers el hWin0) (timers_sentinel el root.gw.sentinel)
    hFbk (timers_space el) (timers_fs el) (Guide.spentAfterTimers l el)
  exact mapSlice hRef fun
    | .inl done => done
    | .inr ⟨_, _, hSome, _⟩ => by simp at hSome

/-! ### 4. Drained `b17 → b28` inside the non-empty line loop -/

theorem drainedB17ToB28 {l ds t g nextPhase filled prefix_ restBody v m p x}
    (pure : PureTransport l ds) (hInv : LoopInv l ds t g nextPhase filled prefix_ restBody v m p x)
    (root : GatewayRoot l ds t g)
    (hDrained : field m Musl.Stdio.stdin 8 64 = field m Musl.Stdio.stdin 16 64) :
    Chunk .input l ds t.J t.visits (fun q y => ∃ w28,
      DrainedInv l ds t g nextPhase filled prefix_ restBody w28 y.machine.external q y) p x := by
  obtain ⟨w28, path17, regs28, pos28, left28, df28⟩ :=
    fgetsEmptyToB28 (s := [])
      (hInv.stdio.staticIn.readable.sub (by decide) (by decide))
      (hInv.stdio.staticIn.readable.sub (by decide) (by decide))
      hDrained hInv.regs hInv.pos hInv.left
  refine mapSlice (pureStep pure hInv.mark rfl rfl (block_ne_of_label (by decide)) hInv.run path17) ?_
  rintro q y ⟨cur, run28, el⟩
  have hFbk' := timers_fgetsBytesKept el hInv.fbk
  have hSp' := (timers_space el).trans hInv.space
  have hFs' := (timers_fs el).trans hInv.fs
  refine ⟨w28, ⟨hInv.prefLen, fun i hi => (timers_memLoad el _ _).trans (hInv.copied i hi),
    root.mark cur (hInv.persistent.afterTimers el) hFbk' hSp' hFs',
    Loop.stdioAfterTimers hInv.stdio el, timers_taskEntry el hInv.task,
    timers_exitFrame el hInv.frame, regs28, df28.trans hInv.df, pos28, left28,
    timers_sentinel el hInv.sent, hFbk', hSp', hFs', (Guide.spentAfterTimers l el).trans hInv.spent⟩,
    hInv.fit, hInv.split, hInv.no0, hInv.no10, run28,
    by unfold field; rw [timers_memLoad el, timers_memLoad el]; exact hDrained,
    Guide.windowAfterTimers el hInv.win⟩

/-! ### 5. Post-refill `b29` branches: LF termination and non-LF continuation -/

theorem b29LfReturn {l ds t g} {nextPhase : ChatInputPhase} {filled prefix_ v m q y}
    (pure : PureTransport l ds) (root : GatewayRoot l ds t g)
    (hB : LoopBase l ds t g filled prefix_ v m q y) (hFit : filled ≤ 510)
    (hSplit : t.phase.remaining l = prefix_ ++ ([10] ++ nextPhase.remaining l))
    (hNo0 : (0 : UInt8) ∉ prefix_)
    (hVal : word v 0 = (10 : UInt8).toBitVec.setWidth 64)
    (hWin : PipeInputWindow l { l.initial with external := m } (nextPhase.remaining l))
    (hRun : Running y l.tid (Fgets.block 29 Img.Fn.fgets.b29 v m (Guide.readFrames t.site mainCaller))) :
    Chunk .input l ds t.J t.visits (ReadBackOf l ds t g) q y := by
  let entry := atPrefix l ds
  have pU : ChatPersistent l entry m := by
    have hm : m = y.machine.external := (running_relation hB.mark.agrees hRun).store
    exact hm.symm ▸ hB.mark.persistent
  have hRegU := root.gw.geom.dest_region pU
  obtain ⟨w22, pathH, regs22, pos22, _, df22⟩ :=
    fgetsHeadAt (s := []) (byte := 10) hB.regs hB.pos hB.left hFit (fun h => (h rfl).elim) hVal
      (hRegU.writeAt filled 1 (by omega) (by decide))
  simp only [↓reduceIte] at pathH
  let mLF := memStore m (Fgets.dest g.c + BitVec.ofNat 64 filled) (10 : UInt8).toBitVec
  have kLF : KeptBytes m mLF [(Fgets.dest g.c + BitVec.ofNat 64 filled, 1)] := KeptBytes.store ..
  have hFrameLF : Fgets.ExitFrame g.c mLF :=
    hB.frame.kept kLF fun i hi r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact (FgetsWrite.dest (allowCursor := false) (P := fun _ _ => True) filled 1 (by omega) (show True from trivial)).apartSlot root.gw.geom pU hi
  have hApartNul : ∀ i : Fgets.Slot, i.val ≤ 6 →
      Apart mLF (StackWords.slot g.c i) 8 (Fgets.dest g.c + BitVec.ofNat 64 (filled + 1)) 1 := fun i hi =>
    Apart.of_space' kLF.space
      ((FgetsWrite.dest (allowCursor := false) (P := fun _ _ => True) (filled + 1) 1 (by omega) (show True from trivial)).apartSlot root.gw.geom pU hi)
  obtain ⟨outF, runF, abiF, retDestF, storeF⟩ :=
    Fgets.terminate regs22 hFrameLF (root.gw.geom.dest_ne_zero pU) _ pos22
      ((hRegU.ofSpace kLF.space).writeAt (filled + 1) 1 (by omega) (by decide)) hApartNul
  have kNul : KeptBytes mLF outF.store [(Fgets.dest g.c + BitVec.ofNat 64 (filled + 1), 1)] :=
    storeF ▸ KeptBytes.store ..
  have kTwo := kLF.trans kNul
  have hWTwo : ∀ r ∈ [(Fgets.dest g.c + BitVec.ofNat 64 filled, 1),
      (Fgets.dest g.c + BitVec.ofNat 64 (filled + 1), 1)],
      FgetsWrite g false (fun off len => filled ≤ off ∧ off + len ≤ filled + 2) r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .dest filled 1 (by omega) ⟨by omega, by omega⟩
    · exact .dest (filled + 1) 1 (by omega) ⟨by omega, by omega⟩
  have hSentF : Prompt.Sentinel outF.store (Fgets.dest g.c) := by
    unfold Prompt.Sentinel
    by_cases h510 : filled = 510
    · rw [storeF, h510]
      exact (hRegU.ofSpace kLF.space).load_store_self 511 (by decide) (by decide) (by decide) (by decide) (0 : BitVec 8)
    · exact (loadDestAt_of_writes root.gw.geom pU kTwo hWTwo (idx := 511) (by decide)
        (fun _ _ h => .inr (by omega))).trans hB.sent
  obtain ⟨hFbkTwo, pF, hWinF, stdioF, hSpentF⟩ :=
    afterNoCursorWrites root.gw.geom pU hB.stdio hWin (phase := nextPhase) (lost := []) (by simp) kTwo hWTwo hSentF
  obtain ⟨_, eqTwo⟩ := kTwo.eq
  have hPL := hB.prefLen
  have hLineF : Prompt.Line outF.store (Fgets.dest g.c) prefix_ := by
    refine ⟨⟨by omega, hNo0⟩, root.gw.geom.dest_region pF, fun i hi => ?_⟩
    have hRegLF := hRegU.ofSpace kLF.space
    by_cases hlt : i < filled
    · rw [loadDestAt_of_writes root.gw.geom pU kTwo hWTwo (by omega) (fun _ _ h => .inl (by omega)),
        hB.copied i hlt, List.getElem_append_left (by omega)]
    · by_cases hEqF : i = filled
      · subst i
        rw [storeF, hRegLF.load_store_apart filled (filled + 1) (r := 8) (0 : BitVec 8) (by omega) (by omega) (by decide) (by decide) (.inl (by omega)),
          hRegU.load_store_self filled (by decide) (by decide) (by omega) (by decide) (10 : UInt8).toBitVec]
        simp [hPL]
      · have hEqN : i = filled + 1 := by simp [hPL] at hi; omega
        subst i
        rw [storeF, hRegLF.load_store_self (filled + 1) (by decide) (by decide) (by omega) (by decide) (0 : BitVec 8)]
        simp [hPL]
  have hResF : Guide.PipeReadResult l { l.initial with external := g.c.mem } { l.initial with external := outF.store }
      (Fgets.dest g.c) (word outF.values 0) (t.phase.remaining l) nextPhase :=
    .line (pipeInputWindow_of_ext rfl root.gw.gateway.entryWindow) (by simpa [List.append_assoc] using hSplit) hLineF retDestF hWinF
  have hDfF : outF.values[22] = w22[22] :=
    Musl.Stdio.Direction.within (f := "fgets") (b := 22) (by decide) (by rw [Thread.enter_of_func Fgets.lookup]; rfl) runF
  refine mapSlice (pureExec pure root.gw hB.mark rfl hRun (pathH.exec runF) abiF) ?_
  rintro q2 y2 ⟨cur2, run2, el2⟩
  exact root.readBackOf cur2 run2 el2 abiF (hDfF.trans (df22.trans hB.df)) hResF pF stdioF
    (taskEntry_of_kept_l kTwo hB.task) hSentF (hB.fbk.trans hFbkTwo)
    ((by rw [eqTwo]; rfl : outF.store.currentSpace? = m.currentSpace?).trans hB.space)
    ((by rw [eqTwo] : outF.store.fileSystem = m.fileSystem).trans hB.fs) (hSpentF.trans hB.spent)

theorem b29NonLfToB17 {l ds t g} {nextPhase : ChatInputPhase} {filled prefix_ tl v m q y} {byte : UInt8}
    (pure : PureTransport l ds) (root : GatewayRoot l ds t g)
    (hB : LoopBase l ds t g filled prefix_ v m q y) (hFit : filled + (byte :: tl).length ≤ 510)
    (hSplit : t.phase.remaining l = prefix_ ++ (((byte :: tl) ++ [10]) ++ nextPhase.remaining l))
    (hNo0 : (0 : UInt8) ∉ prefix_ ++ (byte :: tl)) (hNo10 : (10 : UInt8) ∉ byte :: tl)
    (hVal : word v 0 = byte.toBitVec.setWidth 64)
    (hWin : PipeInputWindow l { l.initial with external := m } ((tl ++ [10]) ++ nextPhase.remaining l))
    (hRun : Running y l.tid (Fgets.block 29 Img.Fn.fgets.b29 v m (Guide.readFrames t.site mainCaller))) :
    Chunk .input l ds t.J t.visits (fun q2 y2 => ∃ w17,
      LoopInv l ds t g nextPhase (filled + 1) (prefix_ ++ [byte]) tl w17 y2.machine.external q2 y2) q y := by
  let entry := atPrefix l ds
  have pU : ChatPersistent l entry m := by
    have hm : m = y.machine.external := (running_relation hB.mark.agrees hRun).store
    exact hm.symm ▸ hB.mark.persistent
  have hRegU := root.gw.geom.dest_region pU
  have hNe10 : byte ≠ 10 := fun h10 => hNo10 (h10 ▸ List.mem_cons_self)
  have hFitB : filled ≤ 509 := by simp at hFit; omega
  obtain ⟨w17, pathH, regs17, pos17, left17, df17⟩ :=
    fgetsHeadAt (s := []) (byte := byte) hB.regs hB.pos hB.left (by omega) (fun _ => hFitB) hVal
      (hRegU.writeAt filled 1 (by omega) (by decide))
  simp only [eq_false hNe10, ↓reduceIte] at pathH
  let mB := memStore m (Fgets.dest g.c + BitVec.ofNat 64 filled) byte.toBitVec
  have kB : KeptBytes m mB [(Fgets.dest g.c + BitVec.ofNat 64 filled, 1)] := KeptBytes.store ..
  have hWB : ∀ r ∈ [(Fgets.dest g.c + BitVec.ofNat 64 filled, 1)],
      FgetsWrite g false (fun off len => off = filled ∧ len = 1) r := fun r hr => by
    obtain rfl := List.mem_singleton.mp hr; exact .dest filled 1 (by omega) ⟨rfl, rfl⟩
  have hFrameB : Fgets.ExitFrame g.c mB := hB.frame.kept kB fun i hi r hr => (hWB r hr).apartSlot root.gw.geom pU hi
  have hSentB : Prompt.Sentinel mB (Fgets.dest g.c) :=
    (loadDestAt_of_writes root.gw.geom pU kB hWB (idx := 511) (by decide) (fun _ _ h => .inr (by omega))).trans hB.sent
  have hSplitNext : t.phase.remaining l = (prefix_ ++ [byte]) ++ ((tl ++ [10]) ++ nextPhase.remaining l) := by
    simpa [List.append_assoc] using hSplit
  obtain ⟨hFbkB, pB, hWinB, stdioB, hSpentB⟩ :=
    afterNoCursorWrites root.gw.geom pU hB.stdio hWin hSplitNext kB hWB hSentB
  obtain ⟨_, eqB⟩ := kB.eq
  have hPL := hB.prefLen
  have hCopB : ∀ i (hi : i < filled + 1),
      memLoad mB (Fgets.dest g.c + BitVec.ofNat 64 i) 8 = ((prefix_ ++ [byte])[i]'(by simp [hPL]; omega)).toBitVec := by
    intro i hi
    by_cases hlt : i < filled
    · rw [loadDestAt_of_writes root.gw.geom pU kB hWB (by omega) (fun _ _ h => .inl (by omega)),
        hB.copied i hlt, List.getElem_append_left (by omega)]
    · have hEqI : i = filled := by omega
      subst i; rw [hRegU.load_store_self filled (by decide) (by decide) (by omega) (by decide) byte.toBitVec]; simp [hPL]
  refine mapSlice (pureStep pure hB.mark rfl rfl (block_ne_of_label (by decide)) hRun pathH) ?_
  rintro q2 y2 ⟨cur2, run2, el2⟩
  have hFbk2 := timers_fgetsBytesKept el2 (hB.fbk.trans hFbkB)
  have hSp2 : y2.machine.external.currentSpace? = (Fgets.pushed g.c).currentSpace? :=
    (timers_space el2).trans ((by rw [eqB]; rfl : mB.currentSpace? = m.currentSpace?).trans hB.space)
  have hFs2 : y2.machine.external.fileSystem = (Fgets.pushed g.c).fileSystem :=
    (timers_fs el2).trans ((by rw [eqB] : mB.fileSystem = m.fileSystem).trans hB.fs)
  refine ⟨w17, ⟨by simp [hPL], fun i hi => (timers_memLoad el2 _ _).trans (hCopB i hi),
    root.mark cur2 (pB.afterTimers el2) hFbk2 hSp2 hFs2,
    Loop.stdioAfterTimers stdioB el2, timers_taskEntry el2 (taskEntry_of_kept_l kB hB.task),
    timers_exitFrame el2 hFrameB, regs17, df17.trans hB.df, pos17, left17,
    timers_sentinel el2 hSentB, hFbk2, hSp2, hFs2, (Guide.spentAfterTimers l el2).trans (hSpentB.trans hB.spent)⟩,
    by simp at hFit; omega, hSplitNext, by simpa [List.append_assoc] using hNo0,
    fun h => hNo10 (List.mem_cons_of_mem _ h), run2, Guide.windowAfterTimers el2 hWinB⟩

/-! ### 6. Buffered hit (`xs` contains LF): `b17 → memchr → memcpy → b21 → RET` -/

theorem bufferedHitReturn {l ds t g nextPhase filled prefix_ restBody v m p x} {xs : List UInt8}
    (pure : PureTransport l ds) (root : GatewayRoot l ds t g)
    (hInv : LoopInv l ds t g nextPhase filled prefix_ restBody v m p x)
    (hBuf : BufferedBytes m xs)
    (hBufEq : xs ++ Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source =
      (restBody ++ [10]) ++ nextPhase.remaining l)
    (hHit : restBody.length < xs.length) :
    Chunk .input l ds t.J t.visits (ReadBackOf l ds t g) p x := by
  let entry := atPrefix l ds
  have pM : ChatPersistent l entry m := hInv.persistent
  have hSpB := root.gw.geom.sp48_bounds pM
  have hDstB := root.gw.geom.dest_bounds pM
  have hRepM : FileRep m stdin .stdin := hInv.stdio.staticIn
  have hBufExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBuf.extent
  have hPrefixEq : xs.take (restBody.length + 1) = restBody ++ [10] := by
    have h1 := congrArg (List.take (restBody.length + 1)) hBufEq
    have hL : (restBody ++ [10]).length = restBody.length + 1 := by simp
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
      ← hL, List.take_length] at h1
    simpa [hL] using h1
  let tail := xs.drop (restBody.length + 1)
  have hXsSplit : xs = (restBody ++ [10]) ++ tail := by rw [← hPrefixEq, List.take_append_drop]
  have hTailEq : tail ++ Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source =
      nextPhase.remaining l := by
    rw [hXsSplit, List.append_assoc] at hBufEq; exact List.append_cancel_left hBufEq
  have hIdx : xs.idxOf 10 = restBody.length := by
    rw [hXsSplit]; simp [List.append_assoc, List.idxOf_append, hInv.no10]
  have hIdxLt : xs.idxOf 10 < xs.length := by rw [hIdx]; omega
  have hFit := hInv.fit
  have hCap : (BitVec.ofNat 64 (511 - filled)).toNat = 511 - filled := Nat.mod_eq_of_lt (by omega)
  have hScan := fgetsScanRoom root.gw.geom pM hRepM hBuf
  have hCopy := fgetsCopyRoom root.gw.geom pM hRepM hBuf (filled := filled) (n := restBody.length + 1)
    (by omega) (by omega) (by omega)
  have hWScan : ∀ r ∈ Fgets.scanWrites g.c, FgetsWrite g false (fun _ _ => False) r := fun r hr => by
    simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exact .scratch; exact .scratch8
  have hCursorAp : ∀ r ∈ Fgets.scanWrites g.c, Apart m (stdin + 8) 8 r.1 r.2 := fun r hr =>
    (hWScan r hr).apartStdin root.gw.geom pM (off := 8) (bits := 64) (by decide) (by decide) (fun h => by cases h)
  obtain ⟨z21, m21, path21, regs21, pos21, len21, kept21, bytes21⟩ :=
    Fgets.copyWindow hBuf hIdxLt hRepM hScan (hIdx ▸ hCopy) hCursorAp
      (by rw [hIdx, hCap]; omega) (by rw [hCap]; omega) hInv.regs hInv.pos hInv.left (hInv.df ▸ root.df0)
  rw [hIdx] at path21 pos21 len21 kept21
  have hW21 : ∀ r ∈ Fgets.scanWrites g.c ++ [(Fgets.scratch g.c, 8), (Fgets.dest g.c + BitVec.ofNat 64 filled, restBody.length + 1)],
      FgetsWrite g false (fun off len => off = filled ∧ len = restBody.length + 1) r := fun r hr => by
    rcases List.mem_append.mp hr with h1 | h2
    · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl; exact .scratch; exact .scratch8
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl; exact .scratch; exact .dest filled (restBody.length + 1) (by omega) ⟨rfl, rfl⟩
  have hCurEq {off} (ho : off = 8 ∨ off = 16) : field m21 stdin off 64 = field m stdin off 64 :=
    loadStdin_of_writes root.gw.geom pM kept21 hW21 (by decide) (by rcases ho with rfl | rfl <;> decide) (fun h => by cases h)
  have hBuf21 : BufferedBytes m21 ((restBody ++ [10]) ++ tail) :=
    (hXsSplit ▸ hBuf).afterWrites kept21 (hCurEq (.inl rfl)) (hCurEq (.inr rfl)) fun i hi r hr =>
      pM.apartFromStatic (ChatPersistent.stdinLiveByteBound hRepM (i := i) (by rw [hBufExt, hXsSplit]; omega))
        ((hW21 r hr).aboveStatic root.gw.geom pM)
  have hFrame21 : Fgets.ExitFrame g.c m21 := hInv.frame.kept kept21 fun i hi r hr => (hW21 r hr).apartSlot root.gw.geom pM hi
  have hPos21' : word z21 12 = (Fgets.part .dst (filled + restBody.length + 1) 1).ptr g.c := by
    rw [pos21]; unfold Fgets.Slice.ptr Fgets.Area.base; rw [bv_add_add_l]; congr 2
  have hPipeEq21 : Spec.Llama2c.pipeBytes { l.initial with external := m21 } l.ports.source =
      Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source := by
    obtain ⟨_, eq21⟩ := kept21.eq; simp [Spec.Llama2c.pipeBytes, KernelData.pipe?, eq21]
  have hInput21 : ((restBody ++ [10]) ++ tail) ++
      Spec.Llama2c.pipeBytes { l.initial with external := m21 } l.ports.source =
      (restBody ++ [10]) ++ nextPhase.remaining l := by
    rw [hPipeEq21, List.append_assoc, hTailEq]
  have hSufApart : ∀ i < tail.length,
      ∀ r ∈ Fgets.sliceRanges g.c [Fgets.cursorPos, Fgets.part .dst (filled + restBody.length + 1) 1],
        Apart m21 ((field m21 stdin 8 64 + BitVec.ofNat 64 (restBody ++ [10]).length) + BitVec.ofNat 64 i) 1 r.1 r.2 := by
    intro i hi r hr
    rw [hCurEq (.inl rfl), bv_add_add_l]
    have hLB' := ChatPersistent.stdinLiveByteBound hRepM (i := (restBody ++ [10]).length + i)
      (by rw [hBufExt, hXsSplit]; simp only [List.length_append, List.length_singleton]; omega)
    have hBufLo : (0x4177e8 : Ptr).toNat ≤ (field m stdin 8 64 + BitVec.ofNat 64 ((restBody ++ [10]).length + i)).toNat := by
      rcases hRepM.readBounds with ⟨h0, h1⟩ | ⟨r1, _, r3⟩
      · have := hBufExt; rw [h0, h1, hXsSplit] at this; simp at this
      · have hTop : (FileKind.buffer stdin .stdin).toNat + FileKind.stdin.capacity ≤ 0x419000 := by
          unfold FileKind.buffer FileKind.capacity; decide
        have aEq := toNat_add_ofNat (a := field m stdin 8 64) (n := xs.length) (i := (restBody ++ [10]).length + i)
          (by omega) (by rw [hXsSplit]; simp only [List.length_append, List.length_singleton]; omega)
        rw [aEq]; change (FileKind.buffer stdin .stdin).toNat ≤ _; omega
    simp only [Fgets.sliceRanges, Fgets.Slice.range, Fgets.Slice.ptr, Fgets.Area.base, Fgets.cursorPos,
      Fgets.part, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have hInBuf : (stdin + BitVec.ofNat 64 8).toNat + 8 ≤ (0x4177e8 : Ptr).toNat := by decide
      exact (pM.window.injective.of_space kept21.space).apart (Nat.le_trans hLB' (by decide)) (by decide) (.inr (by dsimp only; omega))
    · have aN := toNat_add_ofNat hDstB.2.2 (show filled + restBody.length + 1 < 512 by omega)
      exact (pM.window.injective.of_space kept21.space).apart (Nat.le_trans hLB' (by decide))
        (by dsimp only; rw [aN]; omega) (.inl (by dsimp only; rw [aN]; omega))
  obtain ⟨outF, runF, abiF, retDestF, nulF, keptF, winF⟩ :=
    Prompt.bufferedLineReturn ((fgetsLineRoom root.gw.geom pM hRepM).ofSpace kept21.space) hFrame21 regs21
      hBuf21 hInput21 hPos21' (by simpa using len21) (by omega) hSufApart
  have kAll := kept21.trans keptF
  have hWF : ∀ r ∈ Fgets.sliceRanges g.c [Fgets.cursorPos, Fgets.part .dst (filled + restBody.length + 1) 1],
      FgetsWrite g true (fun off len => off = filled + restBody.length + 1 ∧ len = 1) r := fun r hr => by
    simp only [Fgets.sliceRanges, Fgets.Slice.range, Fgets.Slice.ptr, Fgets.Area.base, Fgets.cursorPos,
      Fgets.part, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exact .cursor rfl; exact .dest (filled + restBody.length + 1) 1 (by omega) ⟨rfl, rfl⟩
  have hWAll : ∀ r ∈ (Fgets.scanWrites g.c ++ [(Fgets.scratch g.c, 8), (Fgets.dest g.c + BitVec.ofNat 64 filled, restBody.length + 1)]) ++
      Fgets.sliceRanges g.c [Fgets.cursorPos, Fgets.part .dst (filled + restBody.length + 1) 1],
      FgetsWrite g true (fun off len => filled ≤ off ∧ off + len ≤ filled + restBody.length + 2) r := fun r hr => by
    rcases List.mem_append.mp hr with hA | hB
    · cases hW21 r hA with
      | scratch => exact .scratch
      | scratch8 => exact .scratch8
      | cursor h => cases h
      | dest off len hFit hP => exact .dest off len hFit ⟨by omega, by omega⟩
    · cases hWF r hB with
      | scratch => exact .scratch
      | scratch8 => exact .scratch8
      | cursor _ => exact .cursor rfl
      | dest off len hFit hP => exact .dest off len hFit ⟨by omega, by omega⟩
  have hFbkF : FgetsBytesKept entry (g.c.rsp - 48) (Fgets.dest g.c) m outF.store :=
    FgetsBytesKept.of_kept pM kAll (fun r hr => ((hWAll r hr).localAndKept root.gw.geom pM).2) hSpB.2.2 hDstB.2.2
  have hInOther {off bits} (hp : 0 < bits / 8) (hf : off + bits / 8 ≤ Musl.Stdio.fileBytes)
      (hc : (off = 0 ∧ bits = 32) ∨ 16 ≤ off) : field outF.store stdin off bits = field m stdin off bits :=
    loadStdin_of_writes root.gw.geom pM kAll hWAll hp hf (fun _ => hc)
  obtain ⟨_, eqAll⟩ := kAll.eq
  have hRepF : FileRep outF.store stdin .stdin := by
    apply hRepM.ofReadWindow kAll.space (by rw [hInOther (by decide) (by decide) (.inl ⟨rfl, rfl⟩)]; exact hRepM.flags)
    · right
      obtain ⟨tail', bufF, hWinEqF⟩ := winF
      have h16F : field outF.store stdin 16 64 = field m stdin 16 64 := hInOther (by decide) (by decide) (.inr (by decide))
      rcases hRepM.readBounds with ⟨h0, h1⟩ | ⟨r1, _, r3⟩
      · have := hBufExt; rw [h0, h1, hXsSplit] at this; simp at this
      · have h8F : (field outF.store stdin 8 64).toNat = (field m stdin 8 64).toNat + (restBody.length + 1) := by
          have hExtF : (field outF.store stdin 16 64).toNat = (field outF.store stdin 8 64).toNat + tail'.length := bufF.extent
          have hExtM := hBufExt; rw [hXsSplit, List.length_append] at hExtM
          have hPB : Spec.Llama2c.pipeBytes { l.initial with external := outF.store } l.ports.source =
              Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source := by
            simp [Spec.Llama2c.pipeBytes, KernelData.pipe?, eqAll]
          have hTailLen : tail'.length = tail.length :=
            congrArg List.length (List.append_cancel_right ((show tail' ++ Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source = nextPhase.remaining l by rw [← hPB]; exact hWinEqF).trans hTailEq.symm))
          rw [h16F] at hExtF; simp at hExtM; omega
        rw [h16F, h8F]; omega
    · rintro (h | h) <;> cases h
    · intro off bits ⟨h24, hp, hf⟩; exact hInOther hp hf (.inr (by omega))
  have hSentF : Prompt.Sentinel outF.store (Fgets.dest g.c) := by
    unfold Prompt.Sentinel
    by_cases hFull : filled + restBody.length + 1 = 511
    · have hEq : Fgets.dest g.c + 511 = (Fgets.part .dst (filled + restBody.length + 1) 1).ptr g.c := by
        unfold Fgets.Slice.ptr Fgets.Area.base; rw [hFull]; rfl
      rw [hEq]; exact nulF
    · exact (loadDestAt_of_writes root.gw.geom pM kAll hWAll (idx := 511) (by decide)
        (fun _ _ h => .inr (by omega))).trans hInv.sent
  have hEofF : (field outF.store stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := outF.store } l.ports.source = [] ∧
      field outF.store stdin 8 64 = field outF.store stdin 16 64 := by
    rw [hInOther (by decide) (by decide) (.inl ⟨rfl, rfl⟩)]
    intro hNz; have := hBufExt; rw [(pM.stdinEof hNz).2, hXsSplit] at this; simp at this
  have pF : ChatPersistent l entry outF.store :=
    pM.afterLocalWritesWith kAll (fun r hr => ((hWAll r hr).localAndKept root.gw.geom pM).1)
      hEofF (userSentinelAfter root.gw.geom pM hFbkF hSentF)
  have hWinF' : PipeInputWindow l { l.initial with external := outF.store } (nextPhase.remaining l) :=
    pipeInputWindow_of_ext rfl winF
  obtain ⟨stdioF, hSpentF⟩ := stdioInv_of_fgetsKept pM hInv.stdio hFbkF hDstB.1 kAll.space
    (pipeFrame_of_kept kAll hInv.stdio.pipes) (by simp [KernelData.pipe?, eqAll]) hRepF
    (stdinWindow_of_suffix (phase := nextPhase) (lost := []) (by simp) hWinF')
  have hPrefLen := hInv.prefLen
  have hLineF : Prompt.Line outF.store (Fgets.dest g.c) (prefix_ ++ restBody) := by
    refine ⟨⟨by simp [hPrefLen]; omega, hInv.no0⟩, root.gw.geom.dest_region pF, fun i hi => ?_⟩
    by_cases hlt1 : i < filled
    · rw [loadDestAt_of_writes root.gw.geom pM kAll hWAll (by omega) (fun _ _ h => .inl (by omega)),
        hInv.copied i hlt1]
      simp only [List.append_assoc, List.getElem_append_left (by omega : i < prefix_.length)]
    · by_cases hlt2 : i < filled + restBody.length + 1
      · have aEq := toNat_add_ofNat hDstB.2.2 (show i < 512 by omega)
        have hKeepF : memLoad outF.store (Fgets.dest g.c + BitVec.ofNat 64 i) 8 =
            memLoad m21 (Fgets.dest g.c + BitVec.ofNat 64 i) 8 :=
          keptF.load (by change _ + 1 ≤ _; rw [aEq]; omega) fun r hr =>
            Apart.of_space' kept21.space ((hWF r hr).apartDestAt root.gw.geom pM (by omega) (fun _ _ h => .inl (by omega)))
        have hAddr : Fgets.dest g.c + BitVec.ofNat 64 i =
            (Fgets.dest g.c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled) := by
          rw [bv_add_add_l]; congr 2; omega
        rw [hKeepF, hAddr]
        have hLoadByte : memLoad m21 ((Fgets.dest g.c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled)) 8 =
            (memByte m21 ((Fgets.dest g.c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled))).toBitVec := by
          simp [memLoad]
        rw [hLoadByte, bytes21 (i - filled) (by rw [hIdx]; omega)]
        congr 1
        have hEqIdx : xs[i - filled]'(by omega) = (restBody ++ [10])[i - filled]'(by simp; omega) := by
          simp only [hXsSplit, List.getElem_append_left (show i - filled < (restBody ++ [10]).length by simp; omega)]
        rw [hEqIdx]
        have h1 : (prefix_ ++ restBody) ++ [10, 0] = prefix_ ++ ((restBody ++ [10]) ++ [0]) := by simp [List.append_assoc]
        symm
        simp only [h1, List.getElem_append_right (by omega : prefix_.length ≤ i), hPrefLen,
          List.getElem_append_left (by simp; omega : i - filled < (restBody ++ [10]).length)]
      · have hEqN : i = filled + restBody.length + 1 := by simp [hPrefLen] at hi; omega
        subst i
        change memLoad outF.store ((Fgets.part .dst (filled + restBody.length + 1) 1).ptr g.c) 8 = _
        rw [nulF]
        have hLen : (prefix_ ++ restBody).length = filled + restBody.length := by simp [hPrefLen]
        rw [List.getElem_append_right (by omega)]; simp [hLen]
  have hResF : Guide.PipeReadResult l { l.initial with external := g.c.mem } { l.initial with external := outF.store }
      (Fgets.dest g.c) (word outF.values 0) (t.phase.remaining l) nextPhase :=
    .line (pipeInputWindow_of_ext rfl root.gw.gateway.entryWindow)
      (by simpa [List.append_assoc] using hInv.split) hLineF retDestF hWinF'
  have hDf21 : z21[22] = v[22] := ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen Fgets.lookup rfl path21
  have hDfF : outF.values[22] = z21[22] :=
    Musl.Stdio.Direction.within (f := "fgets") (b := 21) (by decide) (by rw [Thread.enter_of_func Fgets.lookup]; rfl) runF
  refine mapSlice (pureExec pure root.gw hInv.mark rfl hInv.run (path21.exec runF) abiF) ?_
  rintro q2 y2 ⟨cur2, run2, el2⟩
  exact root.readBackOf cur2 run2 el2 abiF (hDfF.trans (hDf21.trans hInv.df)) hResF pF stdioF
    (taskEntry_of_kept_l kAll hInv.task) hSentF (hInv.fbk.trans hFbkF)
    ((by rw [eqAll]; rfl : outF.store.currentSpace? = m.currentSpace?).trans hInv.space)
    ((by rw [eqAll] : outF.store.fileSystem = m.fileSystem).trans hInv.fs) (hSpentF.trans hInv.spent)

/-! ### 7. Buffered miss (`xs` has no LF): `b17 → memchr → b19 → memcpy → b12 → b28` -/

theorem bufferedMissToB28 {l ds t g nextPhase filled prefix_ restBody v m p x} {xs : List UInt8}
    (pure : PureTransport l ds) (root : GatewayRoot l ds t g)
    (hInv : LoopInv l ds t g nextPhase filled prefix_ restBody v m p x)
    (hBuf : BufferedBytes m xs)
    (hBufEq : xs ++ Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source =
      (restBody ++ [10]) ++ nextPhase.remaining l)
    (hXsNe : xs ≠ []) (hMiss : xs.length ≤ restBody.length) :
    Chunk .input l ds t.J t.visits (fun q y => ∃ w28,
      DrainedInv l ds t g nextPhase (filled + xs.length) (prefix_ ++ xs) (restBody.drop xs.length)
        w28 y.machine.external q y) p x := by
  let entry := atPrefix l ds
  have pM : ChatPersistent l entry m := hInv.persistent
  have hSpB := root.gw.geom.sp48_bounds pM
  have hDstB := root.gw.geom.dest_bounds pM
  have hRepM : FileRep m stdin .stdin := hInv.stdio.staticIn
  have hBufExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBuf.extent
  let d := xs.length
  have hdPos : 0 < d := List.length_pos_iff.mpr hXsNe
  have hFit := hInv.fit
  let restBody' := restBody.drop d
  have hRbSplit : restBody = xs ++ restBody' := by
    have h1 := congrArg (List.take d) hBufEq
    rw [List.take_left, List.append_assoc, List.take_append_of_le_length (by omega)] at h1
    rw [h1, List.take_append_drop]
  have hIdx : xs.idxOf 10 = d := idxOf_eq_length_of_not_mem_l fun h =>
    hInv.no10 (by rw [hRbSplit]; exact List.mem_append_left _ h)
  have hCap : (BitVec.ofNat 64 (511 - filled)).toNat = 511 - filled := Nat.mod_eq_of_lt (by omega)
  obtain ⟨w19, m19, path19, regs19, pos19, left19, found19, kept19⟩ :=
    Fgets.scanWindow hBuf hXsNe (fgetsScanRoom root.gw.geom pM hRepM hBuf) hInv.regs hInv.pos hInv.left
  have hDf19 : w19[22] = v[22] := ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen Fgets.lookup rfl path19
  have hMiss0 : word w19 0 = 0 := by rw [found19, hIdx]; dsimp only [d]; simp [Memchr.answer]
  have hW19 : ∀ r ∈ Fgets.scanWrites g.c, FgetsWrite g false (fun _ _ => False) r := fun r hr => by
    simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exact .scratch; exact .scratch8
  have hCur19 {off} (ho : off = 8 ∨ off = 16) : field m19 stdin off 64 = field m stdin off 64 :=
    loadStdin_of_writes root.gw.geom pM kept19 hW19 (by decide) (by rcases ho with rfl | rfl <;> decide) (fun h => by cases h)
  have hCopy19 : Fgets.CopyRoom g.c m19 d (field m stdin 8 64) (Fgets.dest g.c + BitVec.ofNat 64 filled) := by
    have hC0 := fgetsCopyRoom root.gw.geom pM hRepM hBuf (filled := filled) (n := d) hdPos (Nat.le_refl d) (by omega)
    exact ⟨hC0.injective.of_space kept19.space, kept19.readable hC0.pos, kept19.readable hC0.read,
      kept19.writable hC0.write, kept19.readable hC0.src, kept19.writable hC0.dst,
      hC0.separate, hC0.returnApart, hC0.sourceApart⟩
  have hEnd19 : field m19 stdin 16 64 = field m stdin 8 64 + BitVec.ofNat 64 d := by
    rw [hCur19 (.inr rfl)]
    simpa only [BitVec.ofNat_toNat, BitVec.ofNat_add, BitVec.setWidth_eq] using congrArg (BitVec.ofNat 64) hBuf.extent
  obtain ⟨w12, m12, path12, regs12, pos12, left12, cnt12, kept12, bytes12⟩ :=
    Fgets.copyMiss hCopy19 hdPos (by rw [hCap]; omega) (by rw [hCap]; omega)
      regs19 pos19 left19 hMiss0 (hCur19 (.inl rfl)) (kept19.readable (hRepM.readable.sub (by decide) (by decide)))
      hEnd19 (hDf19 ▸ hInv.df ▸ root.df0)
  have hDf12 : w12[22] = v[22] :=
    (ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen Fgets.lookup rfl path12).trans hDf19
  have kTo12 := kept19.trans kept12
  have hWTo12 : ∀ r ∈ Fgets.scanWrites g.c ++ [(Fgets.scratch g.c, 8), (Fgets.dest g.c + BitVec.ofNat 64 filled, d)],
      FgetsWrite g false (fun off len => off = filled ∧ len = d) r := fun r hr => by
    rcases List.mem_append.mp hr with h1 | h2
    · cases hW19 r h1 with | scratch => exact .scratch | scratch8 => exact .scratch8 | cursor h => cases h | dest _ _ _ h => cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl; exact .scratch; exact .dest filled d (by omega) ⟨rfl, rfl⟩
  have hCur12 {off} (ho : off = 8 ∨ off = 16) : field m12 stdin off 64 = field m stdin off 64 :=
    loadStdin_of_writes root.gw.geom pM kTo12 hWTo12 (by decide) (by rcases ho with rfl | rfl <;> decide) (fun h => by cases h)
  have hDrainedEnd12 : field m12 stdin 8 64 + BitVec.ofNat 64 d = field m12 stdin 16 64 := by
    rw [hCur12 (.inl rfl), hCur12 (.inr rfl)]
    simpa only [BitVec.ofNat_toNat, BitVec.ofNat_add, BitVec.setWidth_eq] using (congrArg (BitVec.ofNat 64) hBuf.extent).symm
  obtain ⟨w28, path28, regs28, pos28, left28, df28, k28, h8_28, h16_28⟩ :=
    fgetsMissToB28 (s := [])
      (kTo12.readable (hRepM.readable.sub (by decide) (by decide)))
      (kTo12.writable (hRepM.writable.sub (by decide) (by decide)))
      (kTo12.readable (hRepM.readable.sub (by decide) (by decide)))
      ((pM.window.injective.of_space kTo12.space).apart (by decide) (by decide) (by unfold NumDisjoint; decide))
      hDrainedEnd12 (by omega) regs12 pos12 left12 cnt12
  let m28 := memStore m12 (stdin + 8) (field m12 stdin 16 64)
  have kAll := kTo12.trans k28
  have hWAll : ∀ r ∈ (Fgets.scanWrites g.c ++ [(Fgets.scratch g.c, 8), (Fgets.dest g.c + BitVec.ofNat 64 filled, d)]) ++ [(stdin + 8, 8)],
      FgetsWrite g true (fun off len => off = filled ∧ len = d) r := fun r hr => by
    rcases List.mem_append.mp hr with hA | hB
    · cases hWTo12 r hA with
      | scratch => exact .scratch | scratch8 => exact .scratch8 | cursor h => cases h
      | dest off len hFit hP => exact .dest off len hFit hP
    · obtain rfl := List.mem_singleton.mp hB; exact .cursor rfl
  have hFbk28 : FgetsBytesKept entry (g.c.rsp - 48) (Fgets.dest g.c) m m28 :=
    FgetsBytesKept.of_kept pM kAll (fun r hr => ((hWAll r hr).localAndKept root.gw.geom pM).2) hSpB.2.2 hDstB.2.2
  have hInOther {off bits} (hp : 0 < bits / 8) (hf : off + bits / 8 ≤ Musl.Stdio.fileBytes)
      (hc : (off = 0 ∧ bits = 32) ∨ 16 ≤ off) : field m28 stdin off bits = field m stdin off bits :=
    loadStdin_of_writes root.gw.geom pM kAll hWAll hp hf (fun _ => hc)
  have hRep28 : FileRep m28 stdin .stdin := by
    apply hRepM.ofReadWindow kAll.space (by rw [hInOther (by decide) (by decide) (.inl ⟨rfl, rfl⟩)]; exact hRepM.flags)
    · rw [h8_28, h16_28, hCur12 (.inr rfl)]
      rcases hRepM.readBounds with ⟨_, h1⟩ | ⟨r1, r2, r3⟩
      · exact .inl ⟨h1, h1⟩
      · exact .inr ⟨Nat.le_trans r1 r2, Nat.le_refl _, r3⟩
    · rintro (h | h) <;> cases h
    · intro off bits ⟨h24, hp, hf⟩; exact hInOther hp hf (.inr (by omega))
  have hSent28 : Prompt.Sentinel m28 (Fgets.dest g.c) :=
    (loadDestAt_of_writes root.gw.geom pM kAll hWAll (idx := 511) (by decide) (fun _ _ h => .inr (by omega))).trans hInv.sent
  have hEof28 : (field m28 stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := m28 } l.ports.source = [] ∧
      field m28 stdin 8 64 = field m28 stdin 16 64 := by
    rw [hInOther (by decide) (by decide) (.inl ⟨rfl, rfl⟩)]
    intro hNz; have hExt := hBufExt; rw [(pM.stdinEof hNz).2] at hExt; dsimp only [d] at hdPos; omega
  have p28 : ChatPersistent l entry m28 :=
    pM.afterLocalWritesWith kAll (fun r hr => ((hWAll r hr).localAndKept root.gw.geom pM).1)
      hEof28 (userSentinelAfter root.gw.geom pM hFbk28 hSent28)
  have kAll28 : KeptBytes m m28
      ((Fgets.scanWrites g.c ++ [(Fgets.scratch g.c, 8), (Fgets.dest g.c + BitVec.ofNat 64 filled, d)]) ++ [(stdin + 8, 8)]) := kAll
  obtain ⟨_, eqAll28⟩ := kAll28.eq
  have hSplit28 : t.phase.remaining l = (prefix_ ++ xs) ++ ((restBody' ++ [10]) ++ nextPhase.remaining l) := by
    simpa [hRbSplit, List.append_assoc] using hInv.split
  have hWin28 : PipeInputWindow l { l.initial with external := m28 } ((restBody' ++ [10]) ++ nextPhase.remaining l) := by
    refine ⟨[], ⟨by rw [h8_28, h16_28]; simp, by simp, by simp⟩, ?_⟩
    rw [List.nil_append, show Spec.Llama2c.pipeBytes { l.initial with external := m28 } l.ports.source =
      Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source by simp [Spec.Llama2c.pipeBytes, KernelData.pipe?, eqAll28]]
    rw [hRbSplit, List.append_assoc, List.append_assoc] at hBufEq
    simpa [List.append_assoc] using List.append_cancel_left hBufEq
  obtain ⟨stdio28, hSpent28⟩ := stdioInv_of_fgetsKept pM hInv.stdio hFbk28 hDstB.1 kAll.space
    (pipeFrame_of_kept kAll hInv.stdio.pipes) (by simp [KernelData.pipe?, eqAll28]) hRep28
    (stdinWindow_of_suffix hSplit28 hWin28)
  have hFrame28 : Fgets.ExitFrame g.c m28 := hInv.frame.kept kAll fun i hi r hr => (hWAll r hr).apartSlot root.gw.geom pM hi
  have hPrefLen := hInv.prefLen
  have hCop28 : ∀ i (hi : i < filled + d),
      memLoad m28 (Fgets.dest g.c + BitVec.ofNat 64 i) 8 = ((prefix_ ++ xs)[i]'(by simp [hPrefLen]; omega)).toBitVec := by
    intro i hi
    by_cases hlt : i < filled
    · rw [loadDestAt_of_writes root.gw.geom pM kAll hWAll (by omega) (fun _ _ h => .inl (by omega)),
        hInv.copied i hlt, List.getElem_append_left (by omega)]
    · have aEq := toNat_add_ofNat hDstB.2.2 (show i < 512 by omega)
      have hKeep28 : memLoad m28 (Fgets.dest g.c + BitVec.ofNat 64 i) 8 =
          memLoad m12 (Fgets.dest g.c + BitVec.ofNat 64 i) 8 :=
        k28.load (by change _ + 1 ≤ _; rw [aEq]; omega) fun r hr => by
          obtain rfl := List.mem_singleton.mp hr
          exact Apart.of_space' kTo12.space
            ((FgetsWrite.cursor (g := g) (P := fun _ _ => False) rfl).apartDestAt root.gw.geom pM (by omega) (fun _ _ h => False.elim h))
      have hAddr : Fgets.dest g.c + BitVec.ofNat 64 i =
          (Fgets.dest g.c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled) := by
        rw [bv_add_add_l]; congr 2; omega
      have hB19 : memByte m19 (field m stdin 8 64 + BitVec.ofNat 64 (i - filled)) =
          memByte m (field m stdin 8 64 + BitVec.ofNat 64 (i - filled)) := by
        have hLB := ChatPersistent.stdinLiveByteBound hRepM (i := i - filled) (by rw [hBufExt]; omega)
        exact kept19.bytes _ (Nat.lt_of_lt_of_le (by omega) (by decide : 0x419000 ≤ Memory.userLimit))
          fun r hr => pM.apartFromStatic hLB ((hW19 r hr).aboveStatic root.gw.geom pM)
      have hLoadByte : memLoad m12 ((Fgets.dest g.c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled)) 8 =
          (memByte m12 ((Fgets.dest g.c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled))).toBitVec := by
        simp [memLoad]
      have hMByte : (memByte m (field m stdin 8 64 + BitVec.ofNat 64 (i - filled))).toBitVec =
          (xs[i - filled]'(by omega)).toBitVec := by
        simpa [memLoad] using hBuf.bytes (i - filled) (by omega)
      rw [hKeep28, hAddr, hLoadByte, bytes12 (i - filled) (by omega), hB19, hMByte, List.getElem_append_right (by omega)]
      simp [hPrefLen]
  refine mapSlice (pureStep pure hInv.mark rfl rfl (block_ne_of_label (by decide)) hInv.run ((path19.trans path12).trans path28)) ?_
  rintro q y ⟨cur, run28, el⟩
  have hFbk' := timers_fgetsBytesKept el (hInv.fbk.trans hFbk28)
  have hSp' : y.machine.external.currentSpace? = (Fgets.pushed g.c).currentSpace? :=
    (timers_space el).trans ((by rw [eqAll28]; rfl : m28.currentSpace? = m.currentSpace?).trans hInv.space)
  have hFs' : y.machine.external.fileSystem = (Fgets.pushed g.c).fileSystem :=
    (timers_fs el).trans ((by rw [eqAll28] : m28.fileSystem = m.fileSystem).trans hInv.fs)
  refine ⟨w28, ⟨by simp [hPrefLen], fun i hi => (timers_memLoad el _ _).trans (hCop28 i hi),
    root.mark cur (p28.afterTimers el) hFbk' hSp' hFs',
    Loop.stdioAfterTimers stdio28 el, timers_taskEntry el (taskEntry_of_kept_l kAll hInv.task),
    timers_exitFrame el hFrame28, regs28, (df28.trans hDf12).trans hInv.df, pos28, left28,
    timers_sentinel el hSent28, hFbk', hSp', hFs', (Guide.spentAfterTimers l el).trans (hSpent28.trans hInv.spent)⟩,
    by simp; omega, hSplit28, by simpa [hRbSplit, List.append_assoc] using hInv.no0,
    fun h => hInv.no10 (by rw [hRbSplit]; exact List.mem_append_right _ h), run28,
    by unfold field; rw [timers_memLoad el, timers_memLoad el]; exact h8_28.trans h16_28.symm,
    Guide.windowAfterTimers el hWin28⟩

/-! ### 8. Strong-induction main `fgets` read loop -/

theorem fgetsLoop_nonempty {l ds t g nextPhase}
    (pure : PureTransport l ds) (refill : Refill l ds) (root : GatewayRoot l ds t g) (k : Nat) :
    ∀ {filled prefix_} {restBody : List UInt8} {v m p x},
      restBody.length = k →
      LoopInv l ds t g nextPhase filled prefix_ restBody v m p x →
      Chunk .input l ds t.J t.visits (ReadBackOf l ds t g) p x := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro filled prefix_ restBody v m p x hk hInv
    have runDrained :
        ∀ {filled' prefix'} {restBody' : List UInt8} {v' m' q y}, restBody'.length ≤ k →
          DrainedInv l ds t g nextPhase filled' prefix' restBody' v' m' q y →
          Chunk .input l ds t.J t.visits (ReadBackOf l ds t g) q y := by
      intro filled' prefix' restBody' v' m' q y hLe hDr
      have hRef := refill (filled := filled') (lost := prefix')
        (rem := (restBody' ++ [10]) ++ nextPhase.remaining l)
        root.gw hDr.mark hDr.run (by have := hDr.fit; omega) hDr.split (by simp)
        hDr.stdio hDr.task hDr.frame hDr.regs hDr.df hDr.pos hDr.left hDr.drained
        hDr.win hDr.sent hDr.fbk hDr.space hDr.fs hDr.spent
      apply bindOr hRef
      rintro q1 y1 ⟨o, byte, hHead, hVal, hDfO, hFrameO, hRegsO, hPosO, hLeftO, hWinO, hStdioO,
        hTaskO, hSentO, hFbkO, hCopO, hSpO, hFsO, hSpentO, hMarkO, hRunO⟩
      have hB : LoopBase l ds t g filled' prefix' o.values o.store q1 y1 :=
        ⟨hDr.prefLen, fun i hi => (hCopO i hi).trans (hDr.copied i hi), hMarkO, hStdioO, hTaskO,
          hFrameO, hRegsO, hDfO.trans hDr.df, hPosO.trans hDr.pos, hLeftO.trans hDr.left,
          hSentO, hDr.fbk.trans hFbkO, hSpO.trans hDr.space, hFsO.trans hDr.fs, hSpentO.trans hDr.spent⟩
      cases hRB : restBody' with
      | nil =>
        simp only [hRB, List.nil_append, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hHead
        subst hHead
        exact b29LfReturn pure root hB (by have := hDr.fit; omega)
          (by simpa [hRB] using hDr.split) (by simpa [hRB] using hDr.no0) hVal
          (by simpa [hRB] using hWinO) hRunO
      | cons hd tl =>
        simp only [hRB, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hHead
        subst hd
        apply bind (b29NonLfToB17 pure root hB (by simpa only [hRB] using hDr.fit)
          (by simpa [hRB] using hDr.split) (by simpa [hRB] using hDr.no0) (by simpa [hRB] using hDr.no10)
          hVal (by simpa [hRB] using hWinO) hRunO)
        rintro q2 y2 ⟨w17, hLoop2⟩
        exact ih tl.length (by rw [hRB] at hLe; simp at hLe; omega) rfl hLoop2
    obtain ⟨xs, hBuf, hBufEq⟩ := hInv.win
    cases hXs : xs with
    | nil =>
      have hDrained : field m Musl.Stdio.stdin 8 64 = field m Musl.Stdio.stdin 16 64 :=
        BitVec.eq_of_toNat_eq (by simpa [hXs] using hBuf.extent.symm)
      apply bind (drainedB17ToB28 pure hInv root hDrained)
      rintro q y ⟨w28, hDr⟩
      exact runDrained (by omega) hDr
    | cons x0 xsTail =>
      have hXsNe : xs ≠ [] := by rw [hXs]; simp
      by_cases hHit : restBody.length < xs.length
      · exact bufferedHitReturn pure root hInv hBuf hBufEq hHit
      · apply bind (bufferedMissToB28 pure root hInv hBuf hBufEq hXsNe (by omega))
        rintro q y ⟨w28, hDr⟩
        exact runDrained (by simp; omega) hDr

end ProvableZdr.Llama2c.Parts.ChatLoop.FgetsLoop

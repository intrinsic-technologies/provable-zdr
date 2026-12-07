import ProvableZdr.Llama2c.ChatLoop.EncodePremises
import ProvableZdr.Llama2c.ChatLoop.HeapVisitCarry
import ProvableZdr.Llama2c.ChatLoop.EncodeVisitEntry
import ProvableZdr.Llama2c.ChatLoop.PipeFgets
import ProvableZdr.Llama2c.ChatLoop.GuidePrintf
import ProvableZdr.Llama2c.ChatLoop.Prompt.PipeReturn
import ProvableZdr.Llama2c.ChatLoop.Prompt.RouteEncode
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringSprintf
import ProvableZdr.Llama2c.ChatLoop.Public.State

/-! Prompt-turn assembly for the chat part (`PipePaths.first` and
    `PipePaths.again`), composing:
    - `guideToReadLoop` (`GuidePrintf`) for guide `printf` + `fgets` entry;
    - `pipeReadAtGateway` (`PipeFgets`) for pipe-backed `fgets`;
    - `Guide.PipeReadResult.toCaller` (`Prompt/PipeReturn`) for `strlen` + LF strip;
    - `Guide.nextUser` (`Prompt/Route`) and `Guide.userToEncode` (`Prompt/RouteEncode`)
      with `Fmt.Print.sprintfWithin` (`Fmt/Print/StringSprintf`);
    - `ChatEncodePremises.atEncode` at `Prompt.Encode.called`;
    - `assistantToCount` (`GuidePrintf`) for `"Assistant: "` `printf` into
      `Assistant.count`.
-/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Public
open ProvableZdr.Llama2c.ChatLoop.Output (guideBytes)

/-! ### Uniform `sprintf` bound up to 511-byte C strings -/

/-- Uniform upper bound on `Musl.Fmt.Print.sprintfBound` for any rendered chat prompt
    with `sys.length ≤ 511` and `user.length ≤ 511` (`50892 + 180 * 1022`). -/
abbrev sprintfBoundMax : Nat := 234852

private theorem fiveWrites_p (l w : Nat) : Musl.Fmt.Print.replayCost l w 5 = 6 * l + 5 * (w + 1) := by
  simp only [Musl.Fmt.Print.replayCost]; omega

private theorem nineWrites_p (l w : Nat) : Musl.Fmt.Print.replayCost l w 9 = 10 * l + 9 * (w + 1) := by
  simp only [Musl.Fmt.Print.replayCost]; omega

private theorem userCost_p (c : Musl.Fmt.PrintCall) (fmt : c.format = .user) :
    Musl.Fmt.Print.sprintfBound c = 18734 + 104 * c.first.length := by
  have localCost : 24 + Musl.Fmt.Print.itemCost (Musl.Fmt.Print.callItems c) = 2224 + 9 * c.first.length := by
    simp only [Musl.Fmt.Print.callItems, fmt, Musl.Fmt.Print.stringItems, Musl.Fmt.Print.itemCost, Musl.Fmt.Print.Operand.scanCost]
    rw [show (Musl.Stdio.Formats.ascii "[INST] ").length = 7 by decide +kernel,
      show (Musl.Stdio.Formats.ascii " [/INST]").length = 8 by decide +kernel]
    omega
  have chunks : ((Musl.Fmt.Print.callItems c).flatMap Musl.Fmt.Print.Item.chunks).length = 5 := by
    rw [Musl.Fmt.Print.callItems, fmt]; rfl
  have length : (Musl.Fmt.Print.payload c).length = 15 + c.first.length := by
    rw [Musl.Fmt.Print.payload, Musl.Stdio.Formats.rendered_size, fmt]
  unfold Musl.Fmt.Print.sprintfBound Musl.Fmt.Print.stringEmitCost
  rw [localCost, chunks, fiveWrites_p, length]
  omega

private theorem systemCost_p (c : Musl.Fmt.PrintCall) (fmt : c.format = .system) :
    Musl.Fmt.Print.sprintfBound c = 50892 + 180 * (c.first.length + c.second.length) := by
  have localCost : 24 + Musl.Fmt.Print.itemCost (Musl.Fmt.Print.callItems c) =
      4108 + 9 * (c.first.length + c.second.length) := by
    simp only [Musl.Fmt.Print.callItems, fmt, Musl.Fmt.Print.stringItems, Musl.Fmt.Print.itemCost, Musl.Fmt.Print.Operand.scanCost]
    rw [show (Musl.Stdio.Formats.ascii "[INST] <<SYS>>\n").length = 15 by decide +kernel,
      show (Musl.Stdio.Formats.ascii "\n<</SYS>>\n\n").length = 11 by decide +kernel,
      show (Musl.Stdio.Formats.ascii " [/INST]").length = 8 by decide +kernel]
    omega
  have chunks : ((Musl.Fmt.Print.callItems c).flatMap Musl.Fmt.Print.Item.chunks).length = 9 := by
    rw [Musl.Fmt.Print.callItems, fmt]; rfl
  have length : (Musl.Fmt.Print.payload c).length = 34 + c.first.length + c.second.length := by
    rw [Musl.Fmt.Print.payload, Musl.Stdio.Formats.rendered_size, fmt]
  unfold Musl.Fmt.Print.sprintfBound Musl.Fmt.Print.stringEmitCost
  rw [localCost, chunks, nineWrites_p, length]
  omega

/-- Uniform `sprintfBound` upper bound for any prompt site (`first`, `system`,
    or `repeatUser`) when both strings have length `≤ 511` (including strings
    recovered from `Prompt.Sentinel` after a failed `fgets`). -/
theorem sprintfBound_le_max {sys user : List UInt8} (again : Bool) (c : Musl.Fmt.PrintCall)
    (hs : sys.length ≤ 511) (hu : user.length ≤ 511)
    (fmt : c.format = (Guide.template again sys).format)
    (first : c.first = Prompt.firstArg (Guide.template again sys) sys user)
    (second : c.second = user) :
    Musl.Fmt.Print.sprintfBound c ≤ sprintfBoundMax := by
  cases site : Guide.template again sys <;> rw [site] at fmt first
  all_goals first
    | (rw [userCost_p c fmt, first]; change _ + 104 * user.length ≤ 234852; omega)
    | (rw [systemCost_p c fmt, first, second]; change _ + 180 * (sys.length + user.length) ≤ 234852; omega)

/-! ### Uniform prompt-turn step budgets -/

/-- Uniform step budget for one guide `printf` + pipe `fgets` + `strlen`/LF strip. -/
noncomputable def guideReadTrimBudget (l : Launch) : Nat :=
  guideToReadLoopBudget l + fgetsPipeBudget + (5 * 511 + 31)

/-- Uniform step budget for the initial prompt turn (`PipePaths.first`),
    given the launch and the encode budget. -/
noncomputable def initialPromptBudget (l : Launch) (encodeCost : Nat) : Nat :=
  2 * guideReadTrimBudget l + 2 + (sprintfBoundMax + 31) + encodeCost + assistantToCountBudget l

/-- Uniform step budget for each repeated prompt turn (`PipePaths.again`),
    given the launch and the encode budget. -/
noncomputable def laterPromptBudget (l : Launch) (encodeCost : Nat) : Nat :=
  guideReadTrimBudget l + (sprintfBoundMax + 31) + encodeCost + assistantToCountBudget l

/-! ### Private geometry and transport helpers -/

private theorem bv_sub_sub_p (x : BitVec 64) (a b : Nat) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv_sub_add_p (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    x - BitVec.ofNat 64 a + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have eq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [eq]; bv_omega

private theorem taskEntry_of_kept_p {m k : KernelData} {W : List Range} {tid : Tid}
    (fr : KeptBytes m k W) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_, eq⟩ := fr.eq
  exact ⟨by rw [eq]; exact h.current, fun t' tk ht => h.alone t' tk (by rw [eq] at ht; exact ht)⟩

private theorem readable_of_space_p {m n : KernelData} {p : Ptr} {len : Nat}
    (hSp : n.currentSpace? = m.currentSpace?) (r : Readable m p len) : Readable n p len := by
  have view : Memory.space n = Memory.space m := by simp [Memory.space, hSp]
  exact ⟨r.1, Accessible.of_space' view r.2⟩

private theorem pipeSpent_eq_of_highWrites_p {l : Launch} {m k : KernelData} {W : List Range}
    (inj : AllInjective m) (fr : KeptBytes m k W)
    (hHigh : ∀ w ∈ W, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) :
    Loop.pipeSpent l k = Loop.pipeSpent l m := by
  obtain ⟨_, eq⟩ := fr.eq
  have hSink : k.pipe? l.ports.sink = m.pipe? l.ports.sink := by simp [KernelData.pipe?, eq]
  have hField (p : Ptr) (hp : p = stdout ∨ p = stderr) (off : Nat) (ho : off = 40 ∨ off = 56) :
      field k p off 64 = field m p off 64 := by
    have hBound : (p + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by
      rcases hp with rfl | rfl <;> rcases ho with rfl | rfl <;> decide
    apply fr.load (Nat.le_trans hBound (by decide))
    intro w hw
    exact inj.apart (Nat.le_trans hBound (by decide)) (hHigh w hw).2
      (.inl (Nat.le_trans hBound (hHigh w hw).1))
  have hPend (p : Ptr) (hp : p = stdout ∨ p = stderr) : Musl.Stdio.pending k p = Musl.Stdio.pending m p := by
    unfold Musl.Stdio.pending; rw [hField p hp 40 (.inl rfl), hField p hp 56 (.inr rfl)]
  unfold Loop.pipeSpent pipeWritten stdoutPending stderrPending filePending
  simp only [Spec.Llama2c.pipeBytes, hSink]
  change _ + Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
    _ + Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
  rw [hPend stdout (.inl rfl), hPend stderr (.inr rfl)]

private theorem load_from_above_p {m k : KernelData} {lo : Nat}
    (hAbove : ∀ x : Ptr, lo ≤ x.toNat → x.toNat < Memory.userLimit → memByte k x = memByte m x)
    {a : Ptr} {bits : Nat} (hFit : a.toNat + bits / 8 ≤ Memory.userLimit) (hLo : lo ≤ a.toNat) :
    memLoad k a bits = memLoad m a bits := by
  apply memLoad_congr; intro i hi
  have addr := toNat_add_ofNat hFit hi
  exact hAbove _ (by rw [addr]; omega) (by rw [addr]; omega)

private theorem repeated_template (again : Bool) (sys : List UInt8) :
    Prompt.Encode.repeated (Guide.template again sys) = again := by
  cases again with
  | false =>
    unfold Guide.template Guide.formatSite
    by_cases h : sys = [] <;> simp [h, Prompt.Encode.repeated]
  | true => rfl

/-- Local write geometry for every range in `Prompt.Encode.renderWrites s sp len ++ [(sp - 8, 8)]`
    when `sp = Alloc.sp (chatCaller entry) = base - 3352` and `len ≤ 1057`:
    every range stays inside one of three chat-local stack bands strictly below
    `mainBase entry - 159` and disjoint from `[sp, sp + 48)`, `[sp + 656, sp + 1168)`,
    `[sp + 2328, sp + 2384)`, and all static data (`≤ 0x419000`). -/
private theorem renderWrites_geom {l entry m s len} (p : ChatPersistent l entry m)
    (hLen : len ≤ 1057) :
    let sp := Alloc.sp (chatCaller entry)
    let top := (mainBase entry + 968).toNat
    ∀ w ∈ Prompt.Encode.renderWrites s sp len ++ [(sp - 8, 8)],
      (0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) ∧
      ((top - 4680 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top - 3352) ∨
       (top - 3304 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top - 3217) ∨
       (top - 2184 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ top - 1127)) := by
  intro sp top w hw
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpEq : sp = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSubOff (off : Nat) (ho : off ≤ 3352) :
      (sp + BitVec.ofNat 64 off).toNat = top - (3352 - off) := by
    rw [hSpEq, bv_sub_add_p _ 3352 off ho]
    exact p.window.at_ (by omega)
  have h48 : (sp + 48).toNat = top - 3304 := hSubOff 48 (by decide)
  have h56 : (sp + 56).toNat = top - 3296 := hSubOff 56 (by decide)
  have h96 : (sp + 96).toNat = top - 3256 := hSubOff 96 (by decide)
  have h112 : (sp + 112).toNat = top - 3240 := hSubOff 112 (by decide)
  have h127 : (sp + 127).toNat = top - 3225 := hSubOff 127 (by decide)
  have h1168 : (sp + 1168).toNat = top - 2184 := hSubOff 1168 (by decide)
  have hSp8 : (sp - 8).toNat = top - 3360 := by
    change (sp - BitVec.ofNat 64 8).toNat = _
    rw [hSpEq, bv_sub_sub_p]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  have hBase : (Prompt.base sp).toNat = top - 4680 := by
    unfold Prompt.base; change (sp - BitVec.ofNat 64 1328).toNat = _
    rw [hSpEq, bv_sub_sub_p]; exact p.window.at_ (by decide : 4680 ≤ 32712)
  rcases List.mem_append.mp hw with hR | hRet
  · unfold Prompt.Encode.renderWrites at hR
    rcases List.mem_append.mp hR with hPre | hPost
    · rcases List.mem_append.mp hPre with hSlot | hRet1
      · cases s <;> simp only [Prompt.slots, List.mem_cons, List.not_mem_nil, or_false] at hSlot
        · rcases hSlot with rfl | rfl | rfl | rfl <;> (refine ⟨by dsimp only; omega, .inr (.inl (by dsimp only; omega))⟩)
        · rcases hSlot with rfl | rfl <;> (refine ⟨by dsimp only; omega, .inr (.inl (by dsimp only; omega))⟩)
        · rcases hSlot with rfl | rfl | rfl | rfl | rfl <;> (refine ⟨by dsimp only; omega, .inr (.inl (by dsimp only; omega))⟩)
      · obtain rfl := List.mem_singleton.mp hRet1
        exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hPost
      rcases hPost with rfl | rfl
      · exact ⟨by dsimp only; omega, .inr (.inr (by dsimp only; omega))⟩
      · exact ⟨by dsimp only [Musl.Fmt.sprintfFrame]; omega, .inl (by dsimp only [Musl.Fmt.sprintfFrame]; omega)⟩
  · obtain rfl := List.mem_singleton.mp hRet
    exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩

private theorem renderWrites_high {l entry m s len} (p : ChatPersistent l entry m)
    (hLen : len ≤ 1057) :
    let sp := Alloc.sp (chatCaller entry)
    ∀ w ∈ Prompt.Encode.renderWrites s sp len ++ [(sp - 8, 8)],
      0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit :=
  fun w hw => (renderWrites_geom p hLen w hw).1

private theorem render_head_bracket (s : Prompt.Site) (sys user : List UInt8) :
    ∃ bs, s.format.render (Prompt.firstArg s sys user) user = 91 :: bs := by
  have h1 : Musl.Stdio.Formats.ascii "[INST] " = 91 :: (Musl.Stdio.Formats.ascii "[INST] ").tail := by decide +kernel
  have h2 : Musl.Stdio.Formats.ascii "[INST] <<SYS>>\n" = 91 :: (Musl.Stdio.Formats.ascii "[INST] <<SYS>>\n").tail := by decide +kernel
  cases s <;> simp only [Prompt.Site.format, Musl.Stdio.Formats.StringFormat.render]
  · rw [h1]; exact ⟨_, rfl⟩
  · rw [h1]; exact ⟨_, rfl⟩
  · rw [h2]; exact ⟨_, rfl⟩

/-! ### Unified guide-print + pipe-`fgets` + strip segment -/

/-- Destination buffer offset below `mainBase entry + 968` for a guide site:
    `3208` (`sp + 144`, system prompt) or `2696` (`sp + 656`, user prompt). -/
def guideDestOff (site : Guide.Site) : Nat :=
  if site = .system then 3208 else 2696

/-- Destination buffer address for a guide site: `sp + 144` or `sp + 656`. -/
def guideDestPtr (entry : KernelState) (site : Guide.Site) : Ptr :=
  if site = .system then Alloc.sp (chatCaller entry) + 144 else Alloc.sp (chatCaller entry) + 656

/-- Byte offset of the destination buffer above `Alloc.sp (chatCaller entry)`. -/
def guideDestFrameOff (site : Guide.Site) : Nat :=
  if site = .system then 144 else 656

private theorem guideDestPtr_eq (entry : KernelState) (site : Guide.Site) :
    guideDestPtr entry site = (mainBase entry + 968) - BitVec.ofNat 64 (guideDestOff site) := by
  cases site <;> simp only [guideDestPtr, guideDestOff, ↓reduceIte, reduceCtorEq] <;>
    rw [chatCaller_sp_eq]
  · exact bv_sub_add_p _ 3352 144 (by decide)
  · exact bv_sub_add_p _ 3352 656 (by decide)
  · exact bv_sub_add_p _ 3352 656 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Execute one full prompt-read cycle (`Guide.start site` → `printf` → `fgets` → `strlen`/LF strip
    → `Guide.Strip.block site .next`) at any of the three guide sites (`.system`, `.first`, `.again`),
    preserving `ChatPersistent`, `PipeStdioInv`, `ChatInputAt`, `CallsTaskEntry`, `Loop.pipeSpent`,
    registers, and every frame slot outside the destination buffer (plus writing `sp + 16 := sp + 656`
    on `.first`). -/
theorem runGuideReadAndTrim {l entry H phase} (site : Guide.Site) {v m}
    {K : Knows} (L : Lifting Img.image K) (st : List (Frame KernelData))
    {α : Type} (obs : KernelState → Decision → List α)
    {Q : List α → Thread KernelData → Prop} {acc : List α} {b : Nat}
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : ChatInputAt l { l.initial with external := m } phase)
    (task : CallsTaskEntry m l.tid)
    (hSent : Prompt.Sentinel m (guideDestPtr entry site))
    (hPrevUser : site = .again → memLoad m (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656)
    (hSp : word v 4 = Alloc.sp (chatCaller entry))
    (hFs : word v 53 = 0x418078)
    (hDf : (v[22]'(by decide)).get 1 = 0)
    (hBudget : Loop.pipeSpent l m + site.bytes.length ≤ Spec.Llama2c.outMax)
    (hCont : ∀ rs w n nextPhase (bytes : List UInt8),
      Public.history.holds rs →
      bytes.length < 512 →
      CString n (guideDestPtr entry site) bytes →
      word w 4 = Alloc.sp (chatCaller entry) →
      w[22] = v[22] →
      word w 5 = word v 5 →
      word w 12 = word v 12 →
      word w 13 = word v 13 →
      word w 15 = word v 15 →
      savedControls w = savedControls v →
      (site = .system → word w 3 = Alloc.sp (chatCaller entry) + 144) →
      (site = .first → word w 3 = word v 3) →
      (site ≠ .first → word w 14 = word v 14) →
      (site = .first → memLoad n (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656) →
      ChatPersistent l entry n →
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := n } →
      ChatInputAt l { l.initial with external := n } nextPhase →
      CallsTaskEntry n l.tid →
      Loop.pipeSpent l n ≤ Loop.pipeSpent l m + site.bytes.length →
      (∀ off bits, off + bits / 8 ≤ 2384 →
        (off + bits / 8 ≤ guideDestFrameOff site ∨ guideDestFrameOff site + 512 ≤ off) →
        (site ≠ .first ∨ off + bits / 8 ≤ 16 ∨ 24 ≤ off) →
        memLoad n (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
          memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits) →
      n.currentSpace? = m.currentSpace? →
      n.fileSystem = m.fileSystem →
      (∀ H', ChatVisitHeap l entry m H' → ChatVisitHeap l entry n H' ∧
        memLoad n (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64) →
      CallsSegment L l.tid obs Q b (acc ++ callsObserved obs rs)
        (Guide.Strip.block site .next w n st)) :
    CallsSegment L l.tid obs Q (guideReadTrimBudget l + b) acc (Guide.start site v m st) := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 :=
    chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have hOffNat (off : Nat) (ho : off ≤ 2384) :
      (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat =
        (mainBase entry + 968).toNat - (3352 - off) := by
    rw [hSpEq, bv_sub_add_p _ 3352 off (by omega)]
    exact p.window.at_ (by omega)
  -- Step 1: guide `printf` + enter `fgets` read loop (`block 17`)
  refine (guideToReadLoop site L st obs (b := fgetsPipeBudget + (5 * 511 + 31) + b)
    p stdio input task hSp hFs hDf hBudget ?_).mono (by
      unfold guideReadTrimBudget
      simp only [Nat.add_assoc, Nat.le_refl])
  intro o1 rs1 c u gw hSaved1 hSp1 hDf1 hDfU hHist1 pPushed stdioPushed taskPushed
    spentPushed sbk1 kRead sp1 fs1 spPushed fsPushed pO localW
  have hSp1Nat : (word o1.values 4).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSp1]; exact hSpNat
  -- Every write in `kRead` is at `sp - 8` (`base - 3360`) or below (`c.rsp - 8*i`), except `(sp + 16, 8)` on `.first`
  have hCRspEq : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [gw.args.rsp, hSp1, hSpEq]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_p]
  have hReadWritesBounds : ∀ w ∈ Guide.readWrites site o1.values ++ StackWords.ranges c (Fgets.spills c),
      (0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) ∧
      ((w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3352) ∨
        (site = .first ∧ w = (Alloc.sp (chatCaller entry) + 16, 8))) := by
    intro w hw
    rcases List.mem_append.mp hw with hR | hS
    · unfold Guide.readWrites at hR
      rcases List.mem_append.mp hR with hF | hP
      · cases site with
        | system | again => simp at hF
        | first =>
          simp only [↓reduceIte, List.mem_singleton] at hF
          subst hF; rw [hSp1]
          refine ⟨⟨?_, ?_⟩, .inr ⟨rfl, rfl⟩⟩
          · dsimp only
            rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]
            exact Nat.le_trans hSb (Nat.sub_le_sub_left (by decide) _)
          · dsimp only
            rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]
            exact Nat.le_trans (Nat.add_le_add_right (Nat.sub_le _ _) 8) (Nat.le_trans (Nat.add_le_add_left (by decide) _) hHi)
      · obtain rfl := List.mem_singleton.mp hP
        have hEq8 : word o1.values 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
          rw [hSp1, hSpEq]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_p]
        have hNat8 : (word o1.values 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
          rw [hEq8]; exact p.window.at_ (by decide : 3360 ≤ 32712)
        exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inl (by dsimp only; omega)⟩
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hS
      have hq := q.1.isLt
      have hEqQ : StackWords.slot c q.1 = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * q.1.val) := by
        unfold StackWords.slot; rw [hCRspEq, bv_sub_sub_p]
      have hNatQ : (StackWords.slot c q.1).toNat = (mainBase entry + 968).toNat - (3360 + 8 * q.1.val) := by
        rw [hEqQ]; exact p.window.at_ (by omega)
      exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, .inl (by dsimp only; omega)⟩
  -- Identify `Fgets.dest c = guideDestPtr entry site`
  have hDestPtr : Fgets.dest c = guideDestPtr entry site := by
    unfold Fgets.dest
    rw [gw.args.buffer]
    cases site with
    | system => simp [Guide.dest, guideDestPtr, hSp1]
    | first => simp [Guide.dest, guideDestPtr, hSp1]
    | again =>
      simp only [Guide.dest, guideDestPtr, reduceCtorEq, ↓reduceIte, hSp1]
      have hAbove1 := sbk1.above p (by omega)
      exact (load_from_above_p hAbove1
        (by change _ + 8 ≤ _; rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
        (by rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)).trans (hPrevUser rfl)
  -- Build `FgetsGeom entry c (guideDestOff site)`
  have hCFs : word c.args 53 = 0x418078 := by
    have h1 := congrArg Prod.fst (gw.args.controls.trans hSaved1.2.2.2.2.2.2)
    simpa [word, savedControls] using h1.trans hFs
  have g : FgetsGeom entry c (guideDestOff site) := {
    hRsp := hCRspEq
    hDst := hDestPtr.trans (guideDestPtr_eq entry site)
    hDstLo := by cases site <;> decide
    hDstHi := by cases site <;> decide
    hFs := hCFs
  }
  -- `Prompt.Sentinel (Fgets.pushed c) (Fgets.dest c)`
  have hSentPushed : Prompt.Sentinel (Fgets.pushed c) (Fgets.dest c) := by
    rw [hDestPtr]
    cases site with
    | first | again =>
      simp only [guideDestPtr, reduceCtorEq, ↓reduceIte]
      unfold Prompt.Sentinel
      have hEq : Alloc.sp (chatCaller entry) + 656 + 511 = Alloc.sp (chatCaller entry) + 1167 := by bv_omega
      rw [hEq]; exact pPushed.userSentinel
    | system =>
      simp only [guideDestPtr, ↓reduceIte]
      unfold Prompt.Sentinel
      have h655Eq : Alloc.sp (chatCaller entry) + 144 + 511 =
          Alloc.sp (chatCaller entry) + BitVec.ofNat 64 655 := by bv_omega
      have h655Nat : (Alloc.sp (chatCaller entry) + 144 + 511).toNat =
          (mainBase entry + 968).toNat - 2697 := by
        rw [h655Eq]; exact hOffNat 655 (by decide)
      have hStep1 : memLoad o1.store (Alloc.sp (chatCaller entry) + 144 + 511) 8 =
          memLoad m (Alloc.sp (chatCaller entry) + 144 + 511) 8 :=
        load_from_above_p (sbk1.above p (by omega)) (by change _ + 1 ≤ _; omega) (by omega)
      have hStep2 : memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + 144 + 511) 8 =
          memLoad o1.store (Alloc.sp (chatCaller entry) + 144 + 511) 8 := by
        apply kRead.load (by change _ + 1 ≤ _; omega)
        intro w hw
        have hb := hReadWritesBounds w hw
        rcases hb.2 with hLoW | ⟨hImp, _⟩
        · exact (p.window.injective.of_space (by simp [Memory.space, sp1])).apart
            (by change _ + 1 ≤ _; omega) hb.1.2 (.inr (by dsimp only; omega))
        · cases hImp
      exact (hStep2.trans hStep1).trans hSent
  -- On `.first`, `Fgets.pushed c` already holds `sp + 656` at `sp + 16`
  have hFirstSlotPushed : site = .first →
      memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656 := by
    intro hSite; subst hSite
    have hLoadC : memLoad c.mem (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656 := by
      rw [gw.args.mem]
      unfold Guide.readStore Guide.savedUser Guide.dest
      rw [hSp1]
      have hDisj8 : Apart (memStore o1.store (Alloc.sp (chatCaller entry) + 16) (Alloc.sp (chatCaller entry) + 656))
          (Alloc.sp (chatCaller entry) + 16) 8 (Alloc.sp (chatCaller entry) - 8) 8 := by
        have hEq8 : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
          rw [hSpEq]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_p]
        have hNat8 : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
          rw [hEq8]; exact p.window.at_ (by decide : 3360 ≤ 32712)
        have hSpStore : Memory.space (memStore o1.store (Alloc.sp (chatCaller entry) + 16) (Alloc.sp (chatCaller entry) + 656)) =
            Memory.space m := by rw [space_memStore]; simp [Memory.space, sp1]
        exact (p.window.injective.of_space hSpStore).apart
          (by rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
          (by rw [hNat8]; omega)
          (.inr (by dsimp only; rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide), hNat8]; omega))
      rw [memLoad_memStore_apart_kernel _ _
        (by rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega) hDisj8]
      have hWr16 : Writable Img.code o1.store (Alloc.sp (chatCaller entry) + 16) 8 := by
        have hEq16 : Alloc.sp (chatCaller entry) + 16 = (mainBase entry + 968) - BitVec.ofNat 64 3336 := by
          rw [hSpEq]; exact bv_sub_add_p _ 3352 16 (by decide)
        rw [hEq16]
        exact (p.window.of_space (by simp [Memory.space, sp1])).writeAt (by decide) (by decide)
      exact memLoad_memStore_kernel Img.code o1.store _ (by decide) (by decide) _ hWr16
    have hKeepSpills : memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + 16) 64 =
        memLoad c.mem (Alloc.sp (chatCaller entry) + 16) 64 := by
      apply (Fgets.pushed_frame c).load
        (by change _ + 8 ≤ _; rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
      intro w hw
      have hSpC : Memory.space c.mem = Memory.space m := by
        rw [gw.args.mem]; exact (Guide.readFrame .first o1.values o1.store).space.trans (by simp [Memory.space, sp1])
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
      have hq := q.1.isLt
      have hEqQ : StackWords.slot c q.1 = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * q.1.val) := by
        unfold StackWords.slot; rw [hCRspEq, bv_sub_sub_p]
      have hNatQ : (StackWords.slot c q.1).toNat = (mainBase entry + 968).toNat - (3360 + 8 * q.1.val) := by
        rw [hEqQ]; exact p.window.at_ (by omega)
      exact (p.window.injective.of_space hSpC).apart
        (by rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
        (by dsimp only; rw [hNatQ]; omega)
        (.inr (by dsimp only; rw [show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide), hNatQ]; omega))
    exact hKeepSpills.trans hLoadC
  -- Frame preservation helper up to `Fgets.pushed c`
  have hKeepToPushed : ∀ off bits, off + bits / 8 ≤ 2384 →
      (site ≠ .first ∨ off + bits / 8 ≤ 16 ∨ 24 ≤ off) →
      memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
        memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
    intro off bits hFit hNot16
    have hONat := hOffNat off (by omega)
    have hStep1 : memLoad o1.store (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
        memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits :=
      load_from_above_p (sbk1.above p (by omega)) (by omega) (by omega)
    have hStep2 : memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
        memLoad o1.store (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
      apply kRead.load (by omega)
      intro w hw
      have hb := hReadWritesBounds w hw
      rcases hb.2 with hLoW | ⟨hSiteF, rfl⟩
      · exact (p.window.injective.of_space (by simp [Memory.space, sp1])).apart
          (by omega) hb.1.2 (.inr (by dsimp only; omega))
      · have hDisj : NumDisjoint (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off, bits / 8)
            (Alloc.sp (chatCaller entry) + 16, 8) := by
          rcases hNot16 with hNe | hLt | hGe
          · exact (hNe hSiteF).elim
          · exact .inl (by dsimp only; rw [hONat, show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
          · exact .inr (by dsimp only; rw [hONat, show (Alloc.sp (chatCaller entry) + 16).toNat = (mainBase entry + 968).toNat - 3336 from hOffNat 16 (by decide)]; omega)
        exact (p.window.injective.of_space (by simp [Memory.space, sp1])).apart
          (by omega) hb.1.2 hDisj
    exact hStep2.trans hStep1
  -- Step 2: run `pipeReadAtGateway` from `Fgets.block 17` to `Guide.LineCall.result`
  refine (pipeReadAtGateway L obs (b := 5 * 511 + 31 + b) g gw pPushed stdioPushed taskPushed
    hSentPushed (hDfU ▸ hDf) ?_).mono (by omega)
  intro rs2 out nextPhase hHist2 abiF hDfF hRes pOut stdioOut taskOut spentOut sentOut fbkOut spOut fsOut
  -- Step 3: run `hRes.toCaller` (`strlen` + LF strip) to `Guide.Strip.block site .next`
  have hSpOut : word out.values 4 = Alloc.sp (chatCaller entry) := by
    have h1 : word out.values 4 = c.rsp + 8 := abiF.2.1
    rw [h1, gw.args.rsp, hSp1]; generalize Alloc.sp (chatCaller entry) = x; bv_omega
  have hSavedOut : CalleeSavedKept c.args out.values := abiF.2.2
  have hSpOutEq : word out.values 4 = (mainBase entry + 968) - BitVec.ofNat 64 3352 :=
    hSpOut.trans hSpEq
  have hOut8Eq : word out.values 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [hSpOutEq]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_p]
  have hOut8Nat : (word out.values 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hOut8Eq]; exact pOut.window.at_ (by decide : 3360 ≤ 32712)
  have hSp48B := g.sp48_bounds pPushed
  have hDstB := g.dest_bounds pOut
  have hDstNat : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - guideDestOff site := by
    rw [g.hDst]; exact pOut.window.at_ (by have := g.hDstHi; omega)
  have hKeepFrameOut : ∀ off bits, off + bits / 8 ≤ 2384 →
      (off + bits / 8 ≤ guideDestFrameOff site ∨ guideDestFrameOff site + 512 ≤ off) →
      memLoad out.store (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
        memLoad (Fgets.pushed c) (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
    intro off bits hFit hOutDst
    have hONat := hOffNat off (by omega)
    have hDisj : (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat + bits / 8 ≤ (Fgets.dest c).toNat ∨
        (Fgets.dest c).toNat + 512 ≤ (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat := by
      cases site <;> simp only [guideDestOff, guideDestFrameOff, ↓reduceIte, reduceCtorEq] at hDstNat hOutDst
      all_goals
        rcases hOutDst with h1 | h2
        · left; omega
        · right; omega
    exact fbkOut.loadAboveOutsideDest pPushed hSp48B.2.1 (by omega) (by omega) hDisj
  have hPtrOut : Guide.LineCall.pointer site out.values out.store = Fgets.dest c := by
    unfold Guide.LineCall.pointer
    cases site with
    | system =>
      simp only [↓reduceIte]
      have hBx : word out.values 3 = word c.args 3 := hSavedOut.1
      rw [hBx, gw.args.bx]; simp only [↓reduceIte]; rw [← gw.args.buffer]
    | first =>
      simp only [reduceCtorEq, ↓reduceIte, hSpOut]
      have h16 := hKeepFrameOut 16 64 (by decide) (.inl (by decide))
      exact h16.trans ((hFirstSlotPushed rfl).trans (by rw [hDestPtr]; rfl))
    | again =>
      simp only [reduceCtorEq, ↓reduceIte, hSpOut]
      have h16 := hKeepFrameOut 16 64 (by decide) (.inl (by decide))
      have h16P := hKeepToPushed 16 64 (by decide) (.inl (by decide))
      exact (h16.trans (h16P.trans (hPrevUser rfl))).trans (by rw [hDestPtr]; rfl)
  have hSlotOut : Musl.Fmt.Region out.store (word out.values 4 - 8) 8 := by
    rw [hOut8Eq]; exact pOut.regionAt (off := 3360) (len := 8) (by decide) (by decide)
  have hLocal16Out : Readable out.store (word out.values 4 + 16) 8 := by
    have hEq16 : word out.values 4 + 16 = (mainBase entry + 968) - BitVec.ofNat 64 3336 := by
      rw [hSpOutEq]; generalize mainBase entry + 968 = x; bv_omega
    rw [hEq16]
    exact pOut.window.readAt (by decide) (by decide)
  have hApartOut : Apart out.store (Fgets.dest c) 512 (word out.values 4 - 8) 8 := by
    have := g.hDstHi
    exact pOut.window.injective.apart hDstB.2.2 (by omega) (.inr (by dsimp only; omega))
  have hFileApartOut : ∀ j < 512, ∀ off ∈ ([8, 16] : List Nat),
      ∀ w ∈ ([(word out.values 4 - 8, 8), (Fgets.dest c + BitVec.ofNat 64 j, 1)] : List Range),
        Apart out.store (stdin + BitVec.ofNat 64 off) 8 w.1 w.2 := by
    intro j hj off hoff w hw
    have hOffVal : off = 8 ∨ off = 16 := by simp at hoff; exact hoff
    have hOffHi : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases hOffVal with rfl | rfl <;> decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact pOut.apartFromStatic hOffHi ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have aEq := toNat_add_ofNat hDstB.2.2 hj
      exact pOut.apartFromStatic hOffHi ⟨by dsimp only; rw [aEq]; omega, by dsimp only; rw [aEq]; omega⟩
  have hBufApartOut : ∀ j < 512, ∀ i,
      (field out.store stdin 8 64).toNat + i < (field out.store stdin 16 64).toNat →
      ∀ w ∈ ([(word out.values 4 - 8, 8), (Fgets.dest c + BitVec.ofNat 64 j, 1)] : List Range),
        Apart out.store (field out.store stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2 := by
    intro j hj i hi w hw
    have hRepOut : FileRep out.store stdin .stdin := stdioOut.staticIn
    have hLB := ChatPersistent.stdinLiveByteBound hRepOut hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact pOut.apartFromStatic hLB ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have aEq := toNat_add_ofNat hDstB.2.2 hj
      exact pOut.apartFromStatic hLB ⟨by dsimp only; rw [aEq]; omega, by dsimp only; rw [aEq]; omega⟩
  obtain ⟨w, n, bytes, stepsTrim, hLen, hStr, _, hSpW, hDfW, hTrim, hInputN⟩ :=
    hRes.toCaller site out.values st (g.dest_ne_zero pOut) hPtrOut hSlotOut hLocal16Out
      hApartOut hFileApartOut hBufApartOut (g.dest_region pOut).read (fun _ => sentOut)
  -- Transport `ChatPersistent`, `PipeStdioInv`, `CallsTaskEntry`, `Loop.pipeSpent`, registers, and frame slots across `hTrim`
  have hTrimFacts :
      ChatPersistent l entry n ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := n } ∧
      CallsTaskEntry n l.tid ∧
      Loop.pipeSpent l n = Loop.pipeSpent l out.store ∧
      (∀ off bits, off + bits / 8 ≤ 2384 →
        (off + bits / 8 ≤ guideDestFrameOff site ∨ guideDestFrameOff site + 512 ≤ off) →
        memLoad n (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
          memLoad out.store (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits) ∧
      n.currentSpace? = out.store.currentSpace? ∧
      n.fileSystem = out.store.fileSystem ∧
      word w 5 = word out.values 5 ∧ word w 12 = word out.values 12 ∧
      word w 13 = word out.values 13 ∧ word w 15 = word out.values 15 ∧
      savedControls w = savedControls out.values ∧
      (site = .system → word w 3 = word out.values 3) ∧
      (site = .first → word w 3 = word out.values 3) ∧
      (site ≠ .first → word w 14 = word out.values 14) ∧
      (∀ H', ChatVisitHeap l entry out.store H' → ChatVisitHeap l entry n H' ∧
        memLoad n (mainBase entry + 384) 64 = memLoad out.store (mainBase entry + 384) 64) := by
    cases hTrim with
    | failed hKeep hEqN =>
      subst hEqN
      exact ⟨pOut, stdioOut, taskOut, rfl, fun _ _ _ _ => rfl, rfl, rfl,
        congrArg (Value.get 64) hKeep.2.2.1,
        congrArg (Value.get 64) hKeep.2.2.2.1,
        congrArg (Value.get 64) hKeep.2.2.2.2.1,
        congrArg (Value.get 64) hKeep.2.2.2.2.2.2.1,
        hKeep.2.2.2.2.2.2.2,
        fun _ => congrArg (Value.get 64) hKeep.1,
        fun _ => congrArg (Value.get 64) hKeep.1,
        fun _ => congrArg (Value.get 64) hKeep.2.2.2.2.2.1,
        fun _ visit => ⟨visit, rfl⟩⟩
    | line hRegsT kTrim =>
      have hBAddr := toNat_add_ofNat hDstB.2.2 hLen
      have hTrimHi : ∀ r ∈ ([(word out.values 4 - 8, 8), (Fgets.dest c + BitVec.ofNat 64 bytes.length, 1)] : List Range),
          0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · exact ⟨by dsimp only; rw [hBAddr]; omega, by dsimp only; rw [hBAddr]; omega⟩
      have hTrimLocal : ∀ r ∈ ([(word out.values 4 - 8, 8), (Fgets.dest c + BitVec.ofNat 64 bytes.length, 1)] : List Range),
          ChatLocalWrite entry r := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact (pOut.belowChatSp_facts (w := (word out.values 4 - 8, 8)) (k := 3360)
            (by decide) (by decide) (by dsimp only; decide) hOut8Eq).1
        · exact g.destSub_localWrite pOut (by omega)
      have hUsrSentN : memLoad n (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
        by_cases hHit : Fgets.dest c + BitVec.ofNat 64 bytes.length = Alloc.sp (chatCaller entry) + 1167
        · rw [← hHit]
          have hNul := hStr.2.2 bytes.length (by simp)
          have hEnd : (bytes ++ [0])[bytes.length]'(by simp) = 0 := by simp
          rw [hEnd] at hNul; exact hNul
        · have hEqU : memLoad n (Alloc.sp (chatCaller entry) + 1167) 8 =
              memLoad out.store (Alloc.sp (chatCaller entry) + 1167) 8 := by
            apply kTrim.load
              (by change _ + 1 ≤ _; rw [show (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 from hOffNat 1167 (by decide)]; omega)
            intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact pOut.window.injective.apart
                (by rw [show (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 from hOffNat 1167 (by decide)]; omega)
                (by dsimp only; omega)
                (.inr (by dsimp only; rw [show (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 from hOffNat 1167 (by decide)]; omega))
            · have hNeNat : (Fgets.dest c + BitVec.ofNat 64 bytes.length).toNat ≠
                  (Alloc.sp (chatCaller entry) + 1167).toNat := fun he => hHit (BitVec.eq_of_toNat_eq he)
              exact pOut.window.injective.apart
                (by rw [show (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 from hOffNat 1167 (by decide)]; omega)
                (by dsimp only; rw [hBAddr]; omega)
                (by unfold NumDisjoint; dsimp only; omega)
          exact hEqU.trans pOut.userSentinel
      have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      have hLoadInT {off bits : Nat} (hb : 0 < bits / 8) (hf : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
          field n stdin off bits = field out.store stdin off bits := by
        have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
        apply kTrim.load (by rw [addr]; have : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := (by decide); omega)
        intro r hr
        exact pOut.apartFromStatic (by rw [addr]; omega) (hTrimHi r hr)
      obtain ⟨_, eqT⟩ := kTrim.eq
      have hEofN : (field n stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
          Spec.Llama2c.pipeBytes { l.initial with external := n } l.ports.source = [] ∧
          field n stdin 8 64 = field n stdin 16 64 := by
        rw [hLoadInT (by decide) (by decide), hLoadInT (by decide) (by decide), hLoadInT (by decide) (by decide)]
        simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, eqT] using pOut.stdinEof
      have pN : ChatPersistent l entry n := pOut.afterLocalWritesWith kTrim hTrimLocal hEofN hUsrSentN
      have hRepOut : FileRep out.store stdin .stdin := stdioOut.staticIn
      have hKsN : { ({ l.initial with external := out.store }) with external := n } =
          { l.initial with external := n } := rfl
      have stdioN : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := n } :=
        hKsN ▸ Prompt.stackWindow (s := { l.initial with external := out.store }) stdioOut kTrim (pOut.stackApart hTrimHi)
          (fun i hi r hr => pOut.apartFromStatic (ChatPersistent.stdinLiveByteBound hRepOut hi) (hTrimHi r hr))
      have hKeepT : ∀ off bits, off + bits / 8 ≤ 2384 →
          (off + bits / 8 ≤ guideDestFrameOff site ∨ guideDestFrameOff site + 512 ≤ off) →
          memLoad n (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
            memLoad out.store (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
        intro off bits hFit hOutDst
        have hONat := hOffNat off (by omega)
        apply kTrim.load (by omega)
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact pOut.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
        · have hDisj : NumDisjoint (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off, bits / 8)
              (Fgets.dest c + BitVec.ofNat 64 bytes.length, 1) := by
            cases site <;> simp only [guideDestOff, guideDestFrameOff, ↓reduceIte, reduceCtorEq] at hDstNat hOutDst
            all_goals
              rcases hOutDst with h1 | h2
              · left; dsimp only; rw [hBAddr]; omega
              · right; dsimp only; rw [hBAddr]; omega
          exact pOut.window.injective.apart (by omega) (by dsimp only; rw [hBAddr]; omega) hDisj
      exact ⟨pN, stdioN, taskEntry_of_kept_p kTrim taskOut,
        pipeSpent_eq_of_highWrites_p pOut.window.injective kTrim hTrimHi,
        hKeepT, by rw [eqT]; rfl, by rw [eqT],
        hRegsT.bp, hRegsT.r12, hRegsT.r13, hRegsT.r15, hRegsT.controls,
        fun h => by simpa [h] using hRegsT.bx,
        fun h => by simpa [h] using hRegsT.bx,
        fun h => by simpa [h] using hRegsT.r14,
        fun _ visit => visit.afterKept pOut kTrim hTrimLocal⟩
  obtain ⟨pN, stdioN, taskN, spentN, hKeepT, spN, fsN,
    hW5, hW12, hW13, hW15, hWCtrl, hW3Sys, hW3First, hW14, visitT⟩ := hTrimFacts
  have visitN : ∀ H', ChatVisitHeap l entry m H' → ChatVisitHeap l entry n H' ∧
      memLoad n (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 := by
    intro H' v0
    obtain ⟨hMainN, -, -, -, -⟩ := p.frameNat
    have := g.hDstHi
    obtain ⟨v1, e1⟩ := v0.afterStdout p sp1 fs1 sbk1
    obtain ⟨v2, e2⟩ := v1.afterKept pO kRead localW
    obtain ⟨v3, e3⟩ := v2.afterFgets pPushed spOut fsOut fbkOut hSp48B.2.1
      (by omega) (by omega) (by omega)
      (hKeepFrameOut 8 64 (by decide) (.inl (by cases site <;> decide)))
    obtain ⟨v4, e4⟩ := visitT H' v3
    exact ⟨v4, e4.trans (e3.trans (e2.trans e1))⟩
  have hHistAll : Public.history.holds (rs1 ++ rs2) := Public.history.append hHist1 hHist2
  have hObsAll : (acc ++ callsObserved obs rs1) ++ callsObserved obs rs2 =
      acc ++ callsObserved obs (rs1 ++ rs2) := by
    simp [callsObserved, List.append_assoc]
  have hDfAll : w[22] = v[22] := hDfW.trans (hDfF.trans hDfU)
  have hRegs1 : word out.values 5 = word v 5 ∧ word out.values 12 = word v 12 ∧
      word out.values 13 = word v 13 ∧ word out.values 14 = word v 14 ∧
      word out.values 15 = word v 15 ∧ savedControls out.values = savedControls v :=
    ⟨hSavedOut.2.1.trans ((congrArg (Value.get 64) gw.args.bp).trans hSaved1.2.1),
     hSavedOut.2.2.1.trans ((congrArg (Value.get 64) gw.args.r12).trans hSaved1.2.2.1),
     hSavedOut.2.2.2.1.trans ((congrArg (Value.get 64) gw.args.r13).trans hSaved1.2.2.2.1),
     hSavedOut.2.2.2.2.1.trans ((congrArg (Value.get 64) gw.args.r14).trans hSaved1.2.2.2.2.1),
     hSavedOut.2.2.2.2.2.1.trans ((congrArg (Value.get 64) gw.args.r15).trans hSaved1.2.2.2.2.2.1),
     hSavedOut.2.2.2.2.2.2.trans (gw.args.controls.trans hSaved1.2.2.2.2.2.2)⟩
  have hContN := hCont (rs1 ++ rs2) w n nextPhase bytes hHistAll hLen (hDestPtr ▸ hStr)
    (hSpW.trans hSpOut) hDfAll
    (hW5.trans hRegs1.1) (hW12.trans hRegs1.2.1) (hW13.trans hRegs1.2.2.1)
    (hW15.trans hRegs1.2.2.2.2.1) (hWCtrl.trans hRegs1.2.2.2.2.2)
    (fun h => by
      have h1 := (hW3Sys h).trans hSavedOut.1
      rw [h1, gw.args.bx, h]; simp [Guide.dest, hSp1])
    (fun h => by
      have h1 := (hW3First h).trans hSavedOut.1
      rw [h1, gw.args.bx, h]; exact hSaved1.1)
    (fun h => (hW14 h).trans hRegs1.2.2.2.1)
    (fun h => (hKeepT 16 64 (by decide) (by rw [h]; exact .inl (by decide))).trans
      ((hKeepFrameOut 16 64 (by decide) (by rw [h]; exact .inl (by decide))).trans (hFirstSlotPushed h)))
    pN stdioN hInputN taskN
    (by rw [spentN, spentOut]; exact spentPushed)
    (fun off bits hFit hOutDst hNot16 =>
      (hKeepT off bits hFit hOutDst).trans ((hKeepFrameOut off bits hFit hOutDst).trans
        (hKeepToPushed off bits hFit hNot16)))
    (spN.trans (spOut.trans spPushed))
    (fsN.trans (fsOut.trans fsPushed))
    visitN
  rw [← hObsAll] at hContN
  obtain ⟨jT, hjT, stT⟩ := stepsTrim
  exact (CallsInvariant.steps (fun loc => loc "chat" _ site.readBack _ ForwardSite.lookup (by cases site <;> rfl))
    stT hContN).mono (by omega)

/-! ### Shared format → `encode` → `"Assistant: "` tail -/

private theorem fs_of_savedControls {v w : Regs} (h : savedControls v = savedControls w)
    (hw : word w 53 = 0x418078) : word v 53 = 0x418078 :=
  (congrArg Prod.fst h).trans hw

private theorem allocGuide_eq (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :
    Alloc.guide v m st = Guide.start .system v m st := rfl

private theorem chatActivation_caller (l s H p e f) :
    (chatHeapActivation l s H p e f).caller = chatCaller s := rfl

private theorem chatLoop_caller (l s H p e f tok) :
    ((chatHeapActivation l s H p e f).loop tok).caller = chatCaller s := rfl

private theorem chatLoop_env (l s H p e f tok) :
    ((chatHeapActivation l s H p e f).loop tok).env = heapEnv l := rfl

private theorem chatLoop_files (l s H p e f tok) :
    ((chatHeapActivation l s H p e f).loop tok).files = [] := rfl

private theorem chatLoop_tid (l s H p e f tok) :
    ((chatHeapActivation l s H p e f).loop tok).tid = l.tid := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Execute `Guide.userToEncode` (`sprintf`) → `enc.atEncode` (`encode`) →
    `assistantToCount` (`printf("Assistant: ")`) from `Guide.Strip.block (Guide.userSite again) .next`
    into `Assistant.count again`. -/
theorem runFormatEncodeAssistant {l ds H exit fault}
    (cut : CutState l .chat ds H)
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (tokens : BitVec 64) (again : Bool) (pos : Nat)
    {H' phase acc v m b} {sys user : List UInt8}
    (enc : ChatEncodePremises (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault))
    (p : ChatPersistent l (atPrefix l ds) m)
    (stdio : PipeStdioInv l (FileHeap.owns H') [] { l.initial with external := m })
    (input : ChatInputAt l { l.initial with external := m } phase)
    (task : CallsTaskEntry m l.tid)
    (logged : Public.Logged obs base acc)
    (hSysLen : sys.length ≤ 511)
    (hUserLen : user.length ≤ 511)
    (hSysText : again = false → CString m (Alloc.sp (chatCaller (atPrefix l ds)) + 144) sys)
    (hUserText : CString m (Alloc.sp (chatCaller (atPrefix l ds)) + 656) user)
    (hSp : word v 4 = Alloc.sp (chatCaller (atPrefix l ds)))
    (hDf : (v[22]'(by decide)).get 1 = 0)
    (hPosLt : pos < 512)
    (visit : ChatVisitHeap l (atPrefix l ds) m H')
    (reserve : encodeReserve (atPrefix l ds) pos m H')
    (hPosReg : (if again then ((word v 5).setWidth 32).toNat else 0) = pos)
    (hSampler : word v 13 = word (chatCaller (atPrefix l ds)).args 2)
    (hControls : savedControls v = savedControls (chatCaller (atPrefix l ds)).args)
    (hTokSlot : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 8) 64 = tokens)
    (hUserSlot : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 16) 64 = Alloc.sp (chatCaller (atPrefix l ds)) + 656)
    (hTrSlot : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 24) 64 = word (chatCaller (atPrefix l ds)).args 7)
    (hTkSlot : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 32) 64 = word (chatCaller (atPrefix l ds)).args 6)
    (hStepsSlot : memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 44) 32 = 512)
    (hSaves : Output.Epilogue.Saved (chatCaller (atPrefix l ds)) m)
    (hRepDst : again = true → memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 48) 64 = Alloc.sp (chatCaller (atPrefix l ds)) + 1168)
    (hRepFmt : again = true → memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 56) 64 = Alloc.sp (chatCaller (atPrefix l ds)) + 96)
    (hSysReg : again = false → word v 3 = Alloc.sp (chatCaller (atPrefix l ds)) + 144)
    (hBudget : Loop.pipeSpent l m + 11 ≤ Spec.Llama2c.outMax)
    (hNext : ∀ a' w k H'' phase'' epoch'' user'',
      Loop.CountEntry ((chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens) again pos w k →
      Loop.ReservedPipeMemoryAt l ((chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens) k H'' phase'' epoch'' user'' (pos + 1) →
      ChatPersistent l (atPrefix l ds) k →
      Public.Logged obs base a' →
      Loop.pipeSpent l k ≤ Loop.pipeSpent l m + 11 →
      CallsSegment L l.tid obs
        (CallsEnd Img.image Public.outcomes
          (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault) st l.tid obs base · · K)
        b a' (Assistant.count again w k st)) :
    CallsSegment L l.tid obs
      (CallsEnd Img.image Public.outcomes
        (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault) st l.tid obs base · · K)
      ((sprintfBoundMax + 31) + enc.encodeCost + assistantToCountBudget l + b) acc
      (Guide.Strip.block (Guide.userSite again) .next v m st) := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller (atPrefix l ds)) = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3352 :=
    chatCaller_sp_eq (atPrefix l ds)
  have hAligned : (word v 4).toNat.mod 16 = 0 := by
    have hAbi : (mainBase (atPrefix l ds) + 968).toNat % 16 = 8 := cut.extra.locals.abi
    have hNat : (word v 4).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3352 := by
      rw [hSp, hSpEq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
    change (word v 4).toNat % 16 = 0
    omega
  have hBaseNat : (Prompt.base (word v 4)).toNat = (mainBase (atPrefix l ds) + 968).toNat - 4680 := by
    unfold Prompt.base; rw [hSp, hSpEq]
    change (_ - BitVec.ofNat 64 1328).toNat = _
    rw [bv_sub_sub_p]; exact p.window.at_ (by decide : 4680 ≤ 32712)
  have hBaseRange : 0x419000 ≤ (Prompt.base (word v 4)).toNat ∧
      (Prompt.base (word v 4)).toNat + 3648 ≤ Memory.userLimit := by omega
  have hPromptEntry : Prompt.Entry (Guide.template again sys) v m := {
    room := hSp ▸ p.promptRoom
    aligned := hAligned
    literals := Prompt.literalsOfImage p.rodata
    separate := p.apartFromStatic (w := (Prompt.base (word v 4), 3648))
      (by unfold Prompt.literal; decide) hBaseRange
    user := by rw [hSp]; exact hUserSlot
    repeatDst := fun h => by
      cases again with
      | true => rw [hSp]; exact hRepDst rfl
      | false =>
        unfold Guide.template Guide.formatSite at h
        by_cases hNil : sys = [] <;> simp [hNil] at h
    repeatFmt := fun h => by
      cases again with
      | true => rw [hSp]; exact hRepFmt rfl
      | false =>
        unfold Guide.template Guide.formatSite at h
        by_cases hNil : sys = [] <;> simp [hNil] at h
    system := fun h => by
      cases again with
      | false => rw [hSp]; exact hSysReg rfl
      | true => cases h
  }
  have hPromptSources : Prompt.Sources (Guide.template again sys) v m sys user := {
    sysLen := hSysLen
    userLen := hUserLen
    sysText := fun h => by
      cases again with
      | false => rw [hSp]; exact hSysText rfl
      | true => cases h
    userText := by rw [hSp]; exact hUserText
    table := fun tw htw => by
      have hB : tw.addr.toNat + tw.size ≤ 0x419000 := by
        simp only [Prompt.tables, List.mem_cons, List.not_mem_nil, or_false] at htw
        rcases htw with rfl | rfl | rfl | rfl <;> decide +kernel
      exact ⟨Prompt.tablesOfImage p.rodata tw htw,
        p.apartFromStatic (w := (Prompt.base (word v 4), 3648)) hB hBaseRange⟩
    df := hDf
  }
  obtain ⟨fa, cArgs, cMem, _, stepsEnc, handoff, kRender⟩ :=
    Guide.userToEncode Musl.Fmt.Print.sprintfWithin again v m st
      (fun h => hSp ▸ hSysText h) hPromptEntry hPromptSources
  have hSprintfBound : Musl.Fmt.Print.sprintfBound (Prompt.activation (Guide.template again sys) v fa m sys user) ≤
      sprintfBoundMax :=
    sprintfBound_le_max again _ hSysLen hUserLen rfl rfl rfl
  have hRenderedLen : ((Guide.template again sys).format.render
      (Prompt.firstArg (Guide.template again sys) sys user) user).length + 1 ≤ 1057 := by
    cases hS : Guide.template again sys <;>
      simp only [Prompt.Site.format, Prompt.firstArg, Musl.Stdio.Formats.rendered_size] <;>
      simp <;> omega
  have hRenderGeom := renderWrites_geom (s := Guide.template again sys) p hRenderedLen
  have hRenderHigh : ∀ w ∈ Prompt.Encode.renderWrites (Guide.template again sys) (Alloc.sp (chatCaller (atPrefix l ds)))
      (((Guide.template again sys).format.render
        (Prompt.firstArg (Guide.template again sys) sys user) user).length + 1) ++
      [(Alloc.sp (chatCaller (atPrefix l ds)) - 8, 8)],
      0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit :=
    fun w hw => (hRenderGeom w hw).1
  have hOffNat (off : Nat) (ho : off ≤ 2384) :
      (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off).toNat =
        (mainBase (atPrefix l ds) + 968).toNat - (3352 - off) := by
    rw [hSpEq, bv_sub_add_p _ 3352 off (by omega)]
    exact p.window.at_ (by omega)
  have hTokNat : (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3344 :=
    hOffNat 8 (by decide)
  have hSentNat : (Alloc.sp (chatCaller (atPrefix l ds)) + 1167).toNat = (mainBase (atPrefix l ds) + 968).toNat - 2185 :=
    hOffNat 1167 (by decide)
  have hStdinHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have pC : ChatPersistent l (atPrefix l ds) cMem := by
    apply p.afterLocalWrites (hSp ▸ kRender)
    · intro w hw
      have hg := hRenderGeom w hw
      refine .inl ⟨4680, 968, by decide, by decide, ?_, ?_, ?_⟩
      · rcases hg.2 with h1 | h2 | h3 <;> omega
      · rcases hg.2 with h1 | h2 | h3 <;> omega
      · rcases hg.2 with h1 | h2 | h3
        · exact .inl (by change w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat; omega)
        · exact .inr (by change (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat + 8 ≤ w.1.toNat; omega)
        · exact .inr (by change (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat + 8 ≤ w.1.toNat; omega)
    · intro w hw
      have hg := (hRenderGeom w hw).1
      exact .inl (by dsimp only; omega)
    · intro w hw
      have hg := (hRenderGeom w hw).2
      rcases hg with h1 | h2 | h3
      · exact .inr (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
      · exact .inl (by dsimp only; omega)
  have kRenderSp : KeptBytes m cMem
      (Prompt.Encode.renderWrites (Guide.template again sys) (Alloc.sp (chatCaller (atPrefix l ds)))
        (((Guide.template again sys).format.render
          (Prompt.firstArg (Guide.template again sys) sys user) user).length + 1) ++
        [(Alloc.sp (chatCaller (atPrefix l ds)) - 8, 8)]) := hSp ▸ kRender
  obtain ⟨visitC, slotC⟩ := visit.afterKept p kRenderSp (by
    intro w hw
    have hg := hRenderGeom w hw
    refine .inl ⟨4680, 968, by decide, by decide, ?_, ?_, ?_⟩
    · rcases hg.2 with h1 | h2 | h3 <;> omega
    · rcases hg.2 with h1 | h2 | h3 <;> omega
    · rcases hg.2 with h1 | h2 | h3
      · exact .inl (by change w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat; omega)
      · exact .inr (by change (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat + 8 ≤ w.1.toNat; omega)
      · exact .inr (by change (Alloc.sp (chatCaller (atPrefix l ds)) + 8).toNat + 8 ≤ w.1.toNat; omega))
  have reserveC : encodeReserveAt
      ((chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens).sortedSlot
      pos cMem H' := by
    rw [chatHeapActivation_loop_sortedSlot]
    exact encodeReserveAt.transport reserve (p.sameProcess pC) slotC
  have hKeepOutsideRender {off bits : Nat} (hFit : off + bits / 8 ≤ 2384)
      (hBand : off + bits / 8 ≤ 48 ∨ (656 ≤ off ∧ off + bits / 8 ≤ 1168) ∨ 2328 ≤ off) :
      memLoad cMem (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) bits =
        memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) bits := by
    have hNat := hOffNat off (by omega)
    apply (hSp ▸ kRender).load (a := Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 off) (n := bits) (by omega)
    intro w hw
    have hg := hRenderGeom w hw
    refine p.window.injective.apart (by omega) hg.1.2 ?_
    rcases hBand with hLo | ⟨hU1, hU2⟩ | hHiB <;> rcases hg.2 with h1 | h2 | h3
    · exact .inr (by dsimp only; omega)
    · exact .inl (by dsimp only; omega)
    · exact .inl (by dsimp only; omega)
    · exact .inr (by dsimp only; omega)
    · exact .inr (by dsimp only; omega)
    · exact .inl (by dsimp only; omega)
    · exact .inr (by dsimp only; omega)
    · exact .inr (by dsimp only; omega)
    · exact .inr (by dsimp only; omega)
  have hSavesC : Output.Epilogue.Saved (chatCaller (atPrefix l ds)) cMem := by
    refine ⟨fun i => ?_, ?_⟩
    · exact (hKeepOutsideRender (off := 2328 + 8 * i.val) (bits := 64)
        (by have := i.isLt; omega) (.inr (.inr (by omega)))).trans (hSaves.bank i)
    · have hRspEq : (chatCaller (atPrefix l ds)).rsp = Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 2376 := by
        unfold Alloc.sp Alloc.bottom; bv_omega
      rw [hRspEq]
      exact (hKeepOutsideRender (off := 2376) (bits := 64) (by decide) (.inr (.inr (by decide)))).trans
        (hRspEq ▸ hSaves.ret)
  have hUserTextC : CString cMem (Alloc.sp (chatCaller (atPrefix l ds)) + 656) user := by
    refine ⟨hUserText.1, (hSp ▸ kRender).readable hUserText.2.1, ?_⟩
    intro i hi
    have hILt : i < user.length + 1 := by simpa using hi
    have hAddr : Alloc.sp (chatCaller (atPrefix l ds)) + 656 + BitVec.ofNat 64 i =
        Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 (656 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [hAddr]
    exact (hKeepOutsideRender (off := 656 + i) (bits := 8) (by omega) (.inr (.inl (by omega)))).trans
      (by rw [← hAddr]; exact hUserText.2.2 i hi)
  have hRepM : FileRep m stdin .stdin := stdio.staticIn
  have hKsC : { ({ l.initial with external := m }) with external := cMem } =
      { l.initial with external := cMem } := rfl
  have stdioC : PipeStdioInv l (FileHeap.owns H') [] { l.initial with external := cMem } :=
    hKsC ▸ Prompt.stackWindow (s := { l.initial with external := m }) stdio (hSp ▸ kRender)
      (p.stackApart hRenderHigh)
      (fun i hi w hw => p.apartFromStatic (ChatPersistent.stdinLiveByteBound hRepM hi) (hRenderHigh w hw))
  have inputC : ChatInputAt l { l.initial with external := cMem } phase :=
    hKsC ▸ Prompt.inputAfterStack (s := { l.initial with external := m }) input hRepM (hSp ▸ kRender)
      (p.stackApart hRenderHigh)
      (fun i hi w hw => p.apartFromStatic (ChatPersistent.stdinLiveByteBound hRepM hi) (hRenderHigh w hw))
  have taskC : CallsTaskEntry cMem l.tid := taskEntry_of_kept_p kRender task
  have spentC : Loop.pipeSpent l cMem = Loop.pipeSpent l m :=
    pipeSpent_eq_of_highWrites_p p.window.injective (hSp ▸ kRender) hRenderHigh
  have hRepEq : Prompt.Encode.repeated (Guide.template again sys) = again :=
    repeated_template again sys
  have hHeadBracket : ∃ bs,
      ((Guide.template again sys).format.render
        (Prompt.firstArg (Guide.template again sys) sys user) user) = 91 :: bs ∧
      ((Guide.template again sys).format.render
        (Prompt.firstArg (Guide.template again sys) sys user) user).length + 2 ≤ 1152 := by
    obtain ⟨bs, hbs⟩ := render_head_bracket (Guide.template again sys) sys user
    exact ⟨bs, hbs, by omega⟩
  have hEncSeg := enc.atEncode L st obs base tokens (Guide.template again sys) pos
    (b := assistantToCountBudget l + b) handoff stdioC inputC taskC logged pC visitC reserveC
    hPosLt (by rw [hRepEq]; exact hPosReg) hSp hSampler hControls hDf
    (by rw [hSp]; exact hTokSlot) (by rw [hSp]; exact hTkSlot) kRender
    hSavesC
    ((hKeepOutsideRender (off := 8) (bits := 64) (by decide) (.inl (by decide))).trans hTokSlot)
    ((hKeepOutsideRender (off := 16) (bits := 64) (by decide) (.inl (by decide))).trans hUserSlot)
    ((hKeepOutsideRender (off := 24) (bits := 64) (by decide) (.inl (by decide))).trans hTrSlot)
    ((hKeepOutsideRender (off := 32) (bits := 64) (by decide) (.inl (by decide))).trans hTkSlot)
    ((hKeepOutsideRender (off := 44) (bits := 32) (by decide) (.inl (by decide))).trans hStepsSlot)
    hHeadBracket ⟨user, by omega, hUserTextC⟩ (by
      intro oE rsE _ hHistE hSpentE hCountE _ _ _ hMemAlive
      obtain ⟨H'', pipePhase'', epoch'', user'', hMemE, pE⟩ := hMemAlive
      rw [hRepEq] at hCountE ⊢
      have hFsE : word oE.values 53 = 0x418078 :=
        fs_of_savedControls (by have h := hCountE.controls; rw [chatLoop_caller] at h; exact h) cut.extra.locals.fs
      have hSpentLE : Loop.pipeSpent l oE.store ≤ Loop.pipeSpent l m := by
        rw [← spentC]; exact hSpentE
      exact assistantToCount again pos L st obs
        (chatLoop_caller l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault tokens)
        (chatLoop_env l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault tokens)
        (chatLoop_files l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault tokens)
        (chatLoop_tid l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault tokens)
        hCountE hMemE.toPipeMemoryAt pE hFsE (by omega)
        (fun oA rsA hCountA hMemA pA sortedA spA fsA sbkA hHistA hSpentA => by
          have hLoggedAll : Public.Logged obs base ((acc ++ callsObserved obs rsE) ++ callsObserved obs rsA) :=
            (logged.append hHistE).append hHistA
          have hResA : Loop.ReservedPipeMemoryAt l
              ((chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens)
              oA.store H'' pipePhase'' oA.store user'' (pos + 1) :=
            { hMemA with
              facts := (ChatVisitHeap.afterStdout pE hMemE.facts spA fsA sbkA).1
              reserve := by
                have r := hMemE.reserve
                rw [chatHeapActivation_loop_sortedSlot] at r ⊢
                exact encodeReserveAt.transport r (pE.sameProcess pA) sortedA }
          exact hNext _ oA.values oA.store H'' pipePhase'' oA.store user''
            hCountA hResA pA hLoggedAll (by omega)))
  obtain ⟨jE, hjE, stE⟩ := stepsEnc
  refine (CallsInvariant.steps (fun loc => loc "chat" _ (Guide.Strip.label (Guide.userSite again) .next) _
    ForwardSite.lookup (by cases again <;> rfl)) stE hEncSeg).mono ?_
  omega

/-! ### Initial prompt turn (`PipePaths.first`) and repeated prompt turn (`PipePaths.again`) -/

private theorem allocationRegs_p {a : Public.Activation} {o H' rs v}
    (arrived : Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep a.tid o H' rs v replyRule) :
    word v 4 = Alloc.sp a.caller ∧ word v 12 = word a.caller.args 1 ∧
      word v 13 = word a.caller.args 2 ∧
      savedControls v = savedControls a.caller.args := by
  obtain ⟨_, sp, _, cli, sam, _, _, ctrl⟩ := arrived.kept
  obtain ⟨_, rsp, _, _, user, sampler, _, _, controls⟩ := arrived.heap.returns
  have stack : word o.values 4 = Alloc.sp a.caller := by
    apply rsp.trans
    change Alloc.bottom a.caller + 1024 + 8 = Alloc.sp a.caller
    unfold Alloc.sp; bv_omega
  exact ⟨(congrArg (Value.get 64) sp).trans stack,
    (congrArg (Value.get 64) cli).trans user,
    (congrArg (Value.get 64) sam).trans sampler,
    ctrl.trans controls⟩

private theorem allocationTask_p {a : Public.Activation} {o H' rs v}
    (entry : CallsTaskEntry a.caller.mem a.tid)
    (arrived : Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep a.tid o H' rs v replyRule) :
    CallsTaskEntry (Alloc.bufferSaved a.caller o) a.tid := by
  obtain ⟨_, eq⟩ := (Alloc.frame a.caller).eq
  have before : CallsTaskEntry (Alloc.stored a.caller) a.tid :=
    entry.of_tasks (by rw [eq]) (by rw [eq])
  have after_ : CallsTaskEntry o.store a.tid :=
    ⟨arrived.heap.frame.current.trans before.current, arrived.heap.frame.taskAlone before.alone⟩
  obtain ⟨_, stored⟩ := (KeptBytes.store o.store (Alloc.sp a.caller + 8) (word o.values 0)).eq
  exact after_.of_tasks (by unfold Alloc.bufferSaved; rw [stored]) (by unfold Alloc.bufferSaved; rw [stored])

private theorem chatCaller_arg1_zero {l ds H} (cut : CutState l .chat ds H) :
    word (chatCaller (atPrefix l ds)).args 1 = 0 := by
  have hRegs := chatEntryRegs cut
  have hArg1 : word (chatCaller (atPrefix l ds)).args 1 = reg (atPrefix l ds) .rcx := by
    simp only [chatCaller, word, argsOf_get]; rfl
  exact hArg1.trans hRegs.2.2.2.1

private theorem chatCaller_arg9_512 {l ds H} (cut : CutState l .chat ds H) :
    (word (chatCaller (atPrefix l ds)).args 9).setWidth 32 = 512 := by
  have hRegs := chatEntryRegs cut
  have hArg9 : word (chatCaller (atPrefix l ds)).args 9 = reg (atPrefix l ds) .r9 := by
    simp only [chatCaller, word, argsOf_get]; rfl
  rw [hArg9, hRegs.2.2.2.2.2]; decide

private theorem chatCaller_rsp_eq_sp_add_2376 (entry : KernelState) :
    (chatCaller entry).rsp = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 2376 := by
  unfold Alloc.sp Alloc.bottom; bv_omega

private theorem epilogueSaved_of_keep {entry m m'} {site : Guide.Site}
    (hOld : Output.Epilogue.Saved (chatCaller entry) m)
    (hKeep : ∀ off bits, off + bits / 8 ≤ 2384 →
      (off + bits / 8 ≤ guideDestFrameOff site ∨ guideDestFrameOff site + 512 ≤ off) →
      (site ≠ .first ∨ off + bits / 8 ≤ 16 ∨ 24 ≤ off) →
      memLoad m' (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
        memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits) :
    Output.Epilogue.Saved (chatCaller entry) m' := by
  have hDestLe : guideDestFrameOff site + 512 ≤ 2328 := by
    cases site <;> simp [guideDestFrameOff]
  refine ⟨fun i => ?_, ?_⟩
  · have hi := i.isLt
    exact (hKeep (2328 + 8 * i.val) 64 (by omega) (.inr (by omega)) (.inr (.inr (by omega)))).trans (hOld.bank i)
  · rw [chatCaller_rsp_eq_sp_add_2376 entry]
    exact (hKeep 2376 64 (by decide) (.inr (by omega)) (.inr (.inr (by decide)))).trans
      (chatCaller_rsp_eq_sp_add_2376 entry ▸ hOld.ret)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Discharge `Public.PipePaths.first` at every reached `.chat` cut from
    `ChatPersistent.afterAlloc`, `runGuideReadAndTrim` (`.system`, `.first`),
    `Guide.nextUser`, and `runFormatEncodeAssistant` (with `enc`). -/
theorem promptTurnFirst {l ds H exit fault}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (enc : ChatEncodePremises (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault))
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (task : CallsTaskEntry (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).caller.mem l.tid)
    {o H' rs v}
    (arrived : Alloc.AtGuide (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).caller
      (heapEnv l) H 0x418078 (chatCheckpoint (atPrefix l ds)) (chatAllocationKeep (atPrefix l ds))
      l.tid o H' rs v replyRule)
    (b : Nat)
    (next : ∀ acc w k H'' phase'' epoch'' user'',
      Loop.CountEntry ((chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).loop (word o.values 0)) false 0 w k →
      Loop.ReservedPipeMemoryAt l ((chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).loop (word o.values 0)) k H'' phase'' epoch'' user'' 1 →
      ChatPersistent l (atPrefix l ds) k →
      Public.Logged obs base acc →
      Loop.pipeSpent l k ≤ Loop.pipeSpent l (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).caller.mem + guideBytes 0 true →
      CallsSegment L l.tid obs
        (CallsEnd Img.image Public.outcomes
          (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault) st l.tid obs base · · K)
        b acc (Assistant.count false w k st)) :
    CallsSegment L l.tid obs
      (CallsEnd Img.image Public.outcomes
        (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault) st l.tid obs base · · K)
      (initialPromptBudget l enc.encodeCost + b) (base ++ callsObserved obs rs)
      (Alloc.guide v (Alloc.bufferSaved (chatCaller (atPrefix l ds)) o) st) := by
  let Q := (CallsEnd Img.image Public.outcomes
    (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault) st l.tid obs base · · K)
  have arrived' : Alloc.AtGuide (chatCaller (atPrefix l ds))
      (heapEnv l) H 0x418078 (chatCheckpoint (atPrefix l ds)) (chatAllocationKeep (atPrefix l ds))
      l.tid o H' rs v replyRule := by
    rw [chatActivation_caller] at arrived; exact arrived
  have task' : CallsTaskEntry (chatCaller (atPrefix l ds)).mem l.tid := by
    rw [chatActivation_caller] at task; exact task
  obtain ⟨p0, stdio0, input0, sysSent0, spent0⟩ :=
    ChatPersistent.afterAlloc cut here arrived'
  obtain ⟨main0, slot0⟩ := ChatPersistent.afterAlloc_mainHeap cut here arrived'
  have visit0 : ChatVisitHeap l (atPrefix l ds) (Alloc.bufferSaved (chatCaller (atPrefix l ds)) o) H' :=
    ⟨main0, fun _ _ _ slot nz => (nz (slot.symm.trans slot0)).elim⟩
  have reserve0 : encodeReserve (atPrefix l ds) 0 (Alloc.bufferSaved (chatCaller (atPrefix l ds)) o) H' :=
    encodeReserve.atFirstGuide cut rfl arrived'
  have task0 : CallsTaskEntry (Alloc.bufferSaved (chatCaller (atPrefix l ds)) o) l.tid :=
    allocationTask_p (a := chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault) task arrived
  obtain ⟨hSp0, hCli0, hSam0, hCtrl0⟩ := allocationRegs_p (a := chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault) arrived
  rw [chatActivation_caller] at hSp0 hCli0 hSam0 hCtrl0
  have hFs0 : word v 53 = 0x418078 :=
    fs_of_savedControls hCtrl0 cut.extra.locals.fs
  have hCliZero : word v 12 = 0 :=
    hCli0.trans (chatCaller_arg1_zero cut)
  have hSteps0 : memLoad (Alloc.bufferSaved (chatCaller (atPrefix l ds)) o)
      (Alloc.sp (chatCaller (atPrefix l ds)) + 44) 32 = 512 :=
    arrived'.caller.steps.trans (chatCaller_arg9_512 cut)
  have hSaves0 : Output.Epilogue.Saved (chatCaller (atPrefix l ds))
      (Alloc.bufferSaved (chatCaller (atPrefix l ds)) o) :=
    Output.Epilogue.fromLocals arrived'.caller
  have hSpentEntry : Loop.pipeSpent l (atPrefix l ds).external = 0 := by
    have hZero := cut.extra.locals.pristine.output
    simp only [Loop.pipeSpent, pipeWritten, Spec.Llama2c.pipeBytes, stdoutPending, stderrPending, filePending] at hZero ⊢
    exact hZero
  have hSpent0Zero : Loop.pipeSpent l (Alloc.bufferSaved (chatCaller (atPrefix l ds)) o) = 0 :=
    spent0.trans hSpentEntry
  have hLogged0 : Public.Logged obs base (base ++ callsObserved obs rs) :=
    ⟨rs, arrived.calls, rfl⟩
  have hSysBytesLen : Guide.Site.system.bytes.length = 32 := by decide +kernel
  have hFirstBytesLen : Guide.Site.first.bytes.length = 6 := by decide +kernel
  have hGuide0 : guideBytes 0 true = 49 := by decide +kernel
  rw [allocGuide_eq]
  -- 1. System guide `printf` + `fgets` + strip
  refine (runGuideReadAndTrim .system L st obs (Q := Q)
    (b := 2 + guideReadTrimBudget l + (sprintfBoundMax + 31) + enc.encodeCost + assistantToCountBudget l + b)
    p0 stdio0 input0 task0 sysSent0 (fun h => by cases h) hSp0 hFs0 arrived.df
    (by rw [hSpent0Zero, hSysBytesLen]; change 0 + 32 ≤ 13848; omega) ?_).mono
    (by unfold initialPromptBudget; omega)
  intro rs1 w1 m1 phase1 sys hHist1 hSysLen hSysStr hSp1 hDf1 _ hCli1 hSam1 _ hCtrl1
    hBx1 _ _ _ p1 stdio1 input1 task1 spent1 hKeep1 _ _ carry1
  have hLogged1 := hLogged0.append hHist1
  have hTok1 : memLoad m1 (Alloc.sp (chatCaller (atPrefix l ds)) + 8) 64 = word o.values 0 :=
    (hKeep1 8 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans arrived'.tokens
  have hTr1 : memLoad m1 (Alloc.sp (chatCaller (atPrefix l ds)) + 24) 64 = word (chatCaller (atPrefix l ds)).args 7 :=
    (hKeep1 24 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans arrived'.caller.transformer
  have hTk1 : memLoad m1 (Alloc.sp (chatCaller (atPrefix l ds)) + 32) 64 = word (chatCaller (atPrefix l ds)).args 6 :=
    (hKeep1 32 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans arrived'.caller.tokenizer
  have hSteps1 : memLoad m1 (Alloc.sp (chatCaller (atPrefix l ds)) + 44) 32 = 512 :=
    (hKeep1 44 32 (by decide) (.inl (by decide)) (.inl (by decide))).trans hSteps0
  have hSaves1 : Output.Epilogue.Saved (chatCaller (atPrefix l ds)) m1 :=
    epilogueSaved_of_keep hSaves0 hKeep1
  -- 2. `Guide.nextUser`: jump `.system .next` → `Guide.start .first` (`≤ 2` steps)
  obtain ⟨w2, stepsNext, keepNext, dfNext⟩ := Guide.nextUser w1 m1 st (hCli1.trans hCliZero)
  have hSp2 : word w2 4 = Alloc.sp (chatCaller (atPrefix l ds)) :=
    (congrArg (Value.get 64) keepNext.2.1).trans hSp1
  have hBx2 : word w2 3 = Alloc.sp (chatCaller (atPrefix l ds)) + 144 :=
    (congrArg (Value.get 64) keepNext.1).trans (hBx1 rfl)
  have hSam2 : word w2 13 = word (chatCaller (atPrefix l ds)).args 2 :=
    (congrArg (Value.get 64) keepNext.2.2.2.2.1).trans (hSam1.trans hSam0)
  have hCtrl2 : savedControls w2 = savedControls (chatCaller (atPrefix l ds)).args :=
    keepNext.2.2.2.2.2.2.2.trans (hCtrl1.trans hCtrl0)
  have hFs2 : word w2 53 = 0x418078 :=
    fs_of_savedControls hCtrl2 cut.extra.locals.fs
  have hDf2 : (w2[22]'(by decide)).get 1 = 0 := by rw [dfNext, hDf1]; exact arrived.df
  have hUsrSent1 : Prompt.Sentinel m1 (guideDestPtr (atPrefix l ds) .first) := by
    simp only [guideDestPtr, reduceCtorEq, ↓reduceIte]
    unfold Prompt.Sentinel
    have hEq : Alloc.sp (chatCaller (atPrefix l ds)) + 656 + 511 = Alloc.sp (chatCaller (atPrefix l ds)) + 1167 := by bv_omega
    rw [hEq]; exact p1.userSentinel
  have hSpent1Le : Loop.pipeSpent l m1 ≤ 32 := by rw [hSpent0Zero, hSysBytesLen] at spent1; exact spent1
  -- 3. First-user guide `printf` + `fgets` + strip
  have hFirstSeg : CallsSegment L l.tid obs Q
      (guideReadTrimBudget l + ((sprintfBoundMax + 31) + enc.encodeCost + assistantToCountBudget l + b))
      ((base ++ callsObserved obs rs) ++ callsObserved obs rs1)
      (Guide.start .first w2 m1 st) := by
    refine runGuideReadAndTrim .first L st obs (Q := Q)
      (b := (sprintfBoundMax + 31) + enc.encodeCost + assistantToCountBudget l + b)
      p1 stdio1 input1 task1 hUsrSent1 (fun h => by cases h)
      hSp2 hFs2 hDf2 (by rw [hFirstBytesLen]; change _ ≤ 13848; omega) ?_
    intro rs2 w3 m3 phase3 user hHist2 hUserLen hUserStr hSp3 hDf3 _ _ hSam3 _ hCtrl3
      _ hBx3 _ hUserSlot3 p3 stdio3 input3 task3 spent3 hKeep3 sp3 _ carry3
    obtain ⟨visit1, slotEq1⟩ := carry1 H' visit0
    obtain ⟨visit3, slotEq3⟩ := carry3 H' visit1
    have reserve3 : encodeReserve (atPrefix l ds) 0 m3 H' :=
      encodeReserveAt.transport reserve0 (p0.sameProcess p3) (slotEq3.trans slotEq1)
    have hLogged2 := hLogged1.append hHist2
    -- Preserve `CString m3 (sp + 144) sys` across `.first` (writes only `sp + 16` and `sp + 656..1167`)
    have hSysStr3 : CString m3 (Alloc.sp (chatCaller (atPrefix l ds)) + 144) sys := by
      refine ⟨hSysStr.1, readable_of_space_p sp3 hSysStr.2.1, ?_⟩
      intro i hi
      have hILt : i < sys.length + 1 := by simpa using hi
      have hAddr : Alloc.sp (chatCaller (atPrefix l ds)) + 144 + BitVec.ofNat 64 i =
          Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 (144 + i) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [hAddr]
      have hKeepByte := hKeep3 (144 + i) 8 (by omega) (.inl (by simp [guideDestFrameOff]; omega))
        (.inr (.inr (by omega)))
      exact hKeepByte.trans (by rw [← hAddr]; exact hSysStr.2.2 i hi)
    have hUserStr3 : CString m3 (Alloc.sp (chatCaller (atPrefix l ds)) + 656) user := hUserStr
    have hSpent3Le : Loop.pipeSpent l m3 ≤ 38 := by rw [hFirstBytesLen] at spent3; omega
    have hTok3 : memLoad m3 (Alloc.sp (chatCaller (atPrefix l ds)) + 8) 64 = word o.values 0 :=
      (hKeep3 8 64 (by decide) (.inl (by decide)) (.inr (.inl (by decide)))).trans hTok1
    have hTr3 : memLoad m3 (Alloc.sp (chatCaller (atPrefix l ds)) + 24) 64 = word (chatCaller (atPrefix l ds)).args 7 :=
      (hKeep3 24 64 (by decide) (.inl (by decide)) (.inr (.inr (by decide)))).trans hTr1
    have hTk3 : memLoad m3 (Alloc.sp (chatCaller (atPrefix l ds)) + 32) 64 = word (chatCaller (atPrefix l ds)).args 6 :=
      (hKeep3 32 64 (by decide) (.inl (by decide)) (.inr (.inr (by decide)))).trans hTk1
    have hSteps3 : memLoad m3 (Alloc.sp (chatCaller (atPrefix l ds)) + 44) 32 = 512 :=
      (hKeep3 44 32 (by decide) (.inl (by decide)) (.inr (.inr (by decide)))).trans hSteps1
    have hSaves3 : Output.Epilogue.Saved (chatCaller (atPrefix l ds)) m3 :=
      epilogueSaved_of_keep hSaves1 hKeep3
    -- 4. Format (`sprintf`) → `encode` → `"Assistant: "` `printf`
    refine (runFormatEncodeAssistant cut L st obs base (word o.values 0) false 0 (b := b) enc
      p3 stdio3 input3 task3 hLogged2 (by omega) (by omega)
      (fun _ => hSysStr3) hUserStr3
      hSp3 (by rw [hDf3]; exact hDf2) (by decide) visit3 reserve3 rfl (hSam3.trans hSam2) (hCtrl3.trans hCtrl2)
      hTok3 (hUserSlot3 rfl) hTr3 hTk3 hSteps3 hSaves3
      (fun h => by cases h) (fun h => by cases h) (fun _ => (hBx3 rfl).trans hBx2)
      (by change _ ≤ 13848; omega) ?_).mono (by omega)
    intro a' wF kF H'' phase'' epoch'' user'' hCountF hMemF pF hLogF hSpentF
    have hCap : Loop.pipeSpent l kF ≤
        Loop.pipeSpent l (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).caller.mem + guideBytes 0 true := by
      change Loop.pipeSpent l kF ≤ Loop.pipeSpent l (atPrefix l ds).external + guideBytes 0 true
      rw [hGuide0, hSpentEntry]; omega
    exact next a' wF kF H'' phase'' epoch'' user'' hCountF hMemF pF hLogF hCap
  obtain ⟨jN, hjN, stN⟩ := stepsNext
  exact (CallsInvariant.steps (fun loc => loc "chat" _ (Guide.Strip.label .system .next) _ ForwardSite.lookup rfl)
    stN hFirstSeg).mono (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Discharge `Public.PipePaths.again` at every reached `.chat` cut and
    loop position `0 < pos < 512` from `runGuideReadAndTrim .again` and
    `runFormatEncodeAssistant` (with `enc`). -/
theorem promptTurnAgain {l ds H exit fault}
    (cut : CutState l .chat ds H)
    (enc : ChatEncodePremises (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault))
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (tokens : BitVec 64) {pos : Nat} {acc v m}
    (hPos : 0 < pos) (hLt : pos < 512)
    (state : Loop.ReservedPipeState l ((chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens) pos v m)
    (p : ChatPersistent l (atPrefix l ds) m)
    (logged : Public.Logged obs base acc)
    (atPos : (word v 5).setWidth 32 = BitVec.ofNat 32 pos)
    (b : Nat)
    (next : ∀ a' w k H'' phase'' epoch'' user'',
      Loop.CountEntry ((chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens) true pos w k →
      Loop.ReservedPipeMemoryAt l ((chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens) k H'' phase'' epoch'' user'' (pos + 1) →
      ChatPersistent l (atPrefix l ds) k →
      Public.Logged obs base a' →
      Loop.pipeSpent l k ≤ Loop.pipeSpent l m + guideBytes pos true →
      CallsSegment L l.tid obs
        (CallsEnd Img.image Public.outcomes
          (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault) st l.tid obs base · · K)
        b a' (Assistant.count true w k st)) :
    CallsSegment L l.tid obs
      (CallsEnd Img.image Public.outcomes
        (chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds)) exit fault) st l.tid obs base · · K)
      (laterPromptBudget l enc.encodeCost + b) acc (Guide.start .again v m st) := by
  let entry := atPrefix l ds
  obtain ⟨H', phase', epoch', user', mem⟩ := state.memory
  have visit : ChatVisitHeap l entry m H' := mem.facts
  have reserve : encodeReserve entry pos m H' := by
    have r := mem.reserve
    rw [chatHeapActivation_loop_sortedSlot] at r
    exact r
  have hFs : word v 53 = 0x418078 :=
    fs_of_savedControls (by have h := state.controls; rw [chatLoop_caller] at h; exact h) cut.extra.locals.fs
  have hUsrSent : Prompt.Sentinel m (guideDestPtr entry .again) := by
    simp only [guideDestPtr, reduceCtorEq, ↓reduceIte]
    unfold Prompt.Sentinel
    have hEq : Alloc.sp (chatCaller entry) + 656 + 511 = Alloc.sp (chatCaller entry) + 1167 := by bv_omega
    rw [hEq]; exact p.userSentinel
  have hSpentLe : Loop.pipeSpent l m ≤ prefixLimit pos := state.spent
  have hPrefixBound : prefixLimit pos ≤ 13820 := by
    cases pos with
    | zero => omega
    | succ n => change 50 + 27 * n ≤ 13820; omega
  have hAgainBytesLen : Guide.Site.again.bytes.length = 6 := by decide +kernel
  have hGuidePos : guideBytes pos true = 17 := by
    simp only [guideBytes, Nat.ne_of_gt hPos, ↓reduceIte]
    decide +kernel
  -- 1. Repeated-user guide `printf` + `fgets` + strip
  refine (runGuideReadAndTrim .again L st obs
    (b := (sprintfBoundMax + 31) + enc.encodeCost + assistantToCountBudget l + b)
    p mem.stdio mem.input mem.task hUsrSent (fun _ => mem.previousUser)
    state.stack hFs state.df (by rw [hAgainBytesLen]; change _ ≤ 13848; omega) ?_).mono
    (by unfold laterPromptBudget; omega)
  intro rs1 w1 m1 phase1 user1 hHist1 hUserLen1 hUserStr1 hSp1 hDf1 hBp1 _ hSam1 _ hCtrl1 _ _ _ _
    p1 stdio1 input1 task1 spent1 hKeep1 _ _ carry1
  have hLogged1 := logged.append hHist1
  obtain ⟨visit1, slotEq1⟩ := carry1 H' visit
  have reserve1 : encodeReserve entry pos m1 H' :=
    encodeReserveAt.transport reserve (p.sameProcess p1) slotEq1
  have hTok1 : memLoad m1 (Alloc.sp (chatCaller entry) + 8) 64 = tokens :=
    (hKeep1 8 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans mem.array
  have hUserSlot1 : memLoad m1 (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656 :=
    (hKeep1 16 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans mem.previousUser
  have hTr1 : memLoad m1 (Alloc.sp (chatCaller entry) + 24) 64 = word (chatCaller entry).args 7 :=
    (hKeep1 24 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans mem.transformer
  have hTk1 : memLoad m1 (Alloc.sp (chatCaller entry) + 32) 64 = word (chatCaller entry).args 6 :=
    (hKeep1 32 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans mem.tokenizer
  have hSteps1 : memLoad m1 (Alloc.sp (chatCaller entry) + 44) 32 = 512 :=
    (hKeep1 44 32 (by decide) (.inl (by decide)) (.inl (by decide))).trans mem.steps
  have hSaves1 : Output.Epilogue.Saved (chatCaller entry) m1 :=
    epilogueSaved_of_keep mem.saves hKeep1
  have hRepDst1 : memLoad m1 (Alloc.sp (chatCaller entry) + 48) 64 = Alloc.sp (chatCaller entry) + 1168 :=
    (hKeep1 48 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans mem.rendered
  have hRepFmt1 : memLoad m1 (Alloc.sp (chatCaller entry) + 56) 64 = Alloc.sp (chatCaller entry) + 96 :=
    (hKeep1 56 64 (by decide) (.inl (by decide)) (.inl (by decide))).trans mem.format
  have hPosReg1 : ((word w1 5).setWidth 32).toNat = pos := by
    rw [hBp1, atPos, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hUserStr1' : CString m1 (Alloc.sp (chatCaller entry) + 656) user1 := hUserStr1
  -- 2. Format (`sprintf`) → `encode` → `"Assistant: "` `printf`
  refine (runFormatEncodeAssistant cut L st obs base tokens true pos (b := b) (sys := []) (user := user1) enc
    p1 stdio1 input1 task1 hLogged1 (by decide) (by omega)
    (fun h => by cases h) hUserStr1'
    hSp1 (by rw [hDf1]; exact state.df) hLt visit1 reserve1 hPosReg1
    (hSam1.trans state.sampler) (hCtrl1.trans state.controls)
    hTok1 hUserSlot1 hTr1 hTk1 hSteps1 hSaves1
    (fun _ => hRepDst1) (fun _ => hRepFmt1)
    (fun h => by cases h) (by rw [hAgainBytesLen] at spent1; change _ ≤ 13848; omega) ?_).mono (by omega)
  intro a' wF kF H'' phase'' epoch'' user'' hCountF hMemF pF hLogF hSpentF
  exact next a' wF kF H'' phase'' epoch'' user'' hCountF hMemF pF hLogF
    (by rw [hGuidePos]; rw [hAgainBytesLen] at spent1; omega)

end ProvableZdr.Llama2c.ChatLoop

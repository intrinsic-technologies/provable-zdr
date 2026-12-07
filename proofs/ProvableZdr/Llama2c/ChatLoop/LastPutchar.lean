import ProvableZdr.Llama2c.ChatLoop.ChatPersistent
import ProvableZdr.Llama2c.ChatLoop.HeapVisitFacts
import ProvableZdr.Llama2c.ChatLoop.StdoutWriter
import ProvableZdr.Llama2c.ChatLoop.Public.PipeFinish
import ProvableZdr.Llama2c.ChatLoop.Output.FirstPutchar
import ProvableZdr.Llama2c.ChatLoop.Output.RegularPutchar
import ProvableZdr.Llama2c.ChatLoop.Output.PureFileTimers
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre
import ProvableZdr.Llama2c.Musl.Stdio.TowriteFields
import ProvableZdr.Mallocng.Public.Contract

/-! Discharge of chat's terminal `putchar('\n')` (`Public.LastPutchar`) and
    `Public.PipePaths.finish` at `pos = 512`.

    At `pos = 512`, `ChatPersistent.heapState` supplies a heap `H` realizing
    `MainHeapState l entry m H`. Because chat has no heap-allocated `FILE`s
    (`a.files = []`), `PipeMemoryAt` lifts cleanly onto `H`, after which
    `chatLastPutcharAt` dispatches on the four reachable `stdout` paths:
    1. fast buffered (`¬ Putchar.line ∧ pos ≠ last`): `Direction.bufferedPutcharWithTimers` (`≤ 13`);
    2. slow buffered (`¬ Putchar.line ∧ field 32 = 0`): `Direction.slowBufferedPutcharWithTimers` (`≤ 57`);
    3. first-use `__stdout_write`: `FirstPutchar.budget` (`≤ 157`);
    4. regular `__stdio_write`: `RegularPutchar.budget` (`≤ 133`).

    Every path establishes `Public.LastPrinted`, including `HeapPre` for the
    tail `free(tokens)` (`freeScratch = 2176`) and `Public.MainData` on the
    returned heap `J`. -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls Public Output
open Main.Cleanup (transformerField)

/-! ### Small bitvector, window, and memory helpers -/

private theorem bv_sub_sub_lp (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv_sub_add_lp (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have eq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [eq]; bv_omega

private theorem chatLoop_caller_lp (l s H p e f tok) :
    ((chatHeapActivation l s H p e f).loop tok).caller = chatCaller s := rfl

private theorem chatCaller_rsp_eq_sp_2376 (entry : KernelState) :
    (chatCaller entry).rsp = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 2376 := by
  unfold Alloc.sp Alloc.bottom; bv_omega

private theorem fs_of_savedControls_lp {v w : Regs} (h : savedControls v = savedControls w)
    (hw : word w 53 = 0x418078) : word v 53 = 0x418078 :=
  (congrArg Prod.fst h).trans hw

private theorem pipeFrame_of_kept {l m m' W} (fr : KeptBytes m m' W)
    (h : PipeFrame l { l.initial with external := m }) :
    PipeFrame l { l.initial with external := m' } := by
  obtain ⟨_, rfl⟩ := fr.eq
  exact ⟨h.stdin, h.stdout, h.stderr, h.identities, h.source, h.closed, h.sink, h.reader⟩

private theorem firstProbeRoom_withEpoch {c l sp e1 e2}
    (h : FirstProbe.Room ⟨c, l, sp, e1⟩) (hTim : VisitTimers e2 c.mem) :
    FirstProbe.Room ⟨c, l, sp, e2⟩ :=
  ⟨h.file, h.access, h.kernel, hTim, h.ret, h.spill, h.apart,
    fun before m io inner ch => h.child before m ⟨io.current, io.entered, io.resumed⟩ inner ch⟩

private theorem subWindow_lp {m : KernelData} {rsp : Ptr} {below above k b a : Nat}
    (w : Llama2c.Calls.Window m rsp below above)
    (hk : k + b ≤ below) (ha : a ≤ k + above) :
    Llama2c.Calls.Window m (rsp - BitVec.ofNat 64 k) b a := by
  have hLow := w.low
  have hHi := w.high
  have baseNat : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := w.at_ (by omega)
  have loEq : (rsp - BitVec.ofNat 64 k) - BitVec.ofNat 64 b = rsp - BitVec.ofNat 64 (k + b) :=
    bv_sub_sub_lp rsp k b
  refine ⟨by omega, by omega, ?_, ?_, w.injective⟩
  · rw [loEq]; exact w.readAt hk (by omega)
  · rw [loEq]; exact w.writeAt hk (by omega)

private theorem memLoad_from_above_lp {m m' : KernelData} {lo : Nat}
    (hAbove : ∀ x : Ptr, lo ≤ x.toNat → x.toNat < Memory.userLimit → memByte m' x = memByte m x)
    {a : Ptr} {bits : Nat} (hFit : a.toNat + bits / 8 ≤ Memory.userLimit) (hLo : lo ≤ a.toNat) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr; intro i hi
  have addr := toNat_add_ofNat hFit hi
  exact hAbove _ (by rw [addr]; omega) (by rw [addr]; omega)

private theorem memLoad_of_bytesKept_sub {m m' : KernelData} {A : List Range}
    (hKept : BytesKept m m' A) {base a : Ptr} {len off bits : Nat}
    (hMem : (base, len) ∈ A) (hAddr : a = base + BitVec.ofNat 64 off)
    (hFit : off + bits / 8 ≤ len) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr; intro i hi
  have eqA : a + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (off + i) := by
    rw [hAddr, BitVec.ofNat_add]; bv_omega
  rw [eqA]
  exact hKept (base, len) hMem (off + i) (by omega)

private theorem readable_of_space_lp {m m' : KernelData} (hSp : m'.currentSpace? = m.currentSpace?)
    {p : Ptr} {n : Nat} (h : Readable m p n) : Readable m' p n :=
  ⟨h.1, Accessible.of_space' (by simp [Memory.space, hSp]) h.2⟩

private theorem region_of_space_lp {m m' : KernelData} (hSp : m'.currentSpace? = m.currentSpace?)
    {p : Ptr} {n : Nat} (h : Musl.Fmt.Region m p n) : Musl.Fmt.Region m' p n :=
  h.ofSpace (by simp [Memory.space, hSp])

private theorem alloc_ne_zero {E m H p n} (inv : HeapInv E m H) (h : (p, n) ∈ H.allocs) :
    p ≠ 0 := by
  obtain ⟨r, hr, _, hLo, _⟩ := inv.1.allocsGroup (p, n) h
  have hAbove := inv.1.regionsAboveZero r hr
  intro hZ; subst hZ
  dsimp only at hLo
  have : BackingStore.pageSize = 4096 := rfl
  have : (0 : BitVec 64).toNat = 0 := rfl
  omega

private theorem fileSystem_afterTimers {m k : KernelData} (el : TimersExpired m k) :
    k.fileSystem = m.fileSystem := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem memByte_afterTimers {m k : KernelData} (el : TimersExpired m k)
    (x : Ptr) (hx : x.toNat < Memory.userLimit) :
    memByte k x = memByte m x := by
  rw [memByte_kernel _ _ hx, memByte_kernel _ _ hx]
  have hs : Memory.space k = Memory.space m := by simp [Memory.space, el.memory.1]
  rw [hs, el.memory.2.1]

private theorem stdoutBytesKept_afterTimers {entry sp m k1 k2}
    (h : StdoutBytesKept entry sp m k1) (el : TimersExpired k1 k2) :
    StdoutBytesKept entry sp m k2 :=
  fun x hx h1 h2 h3 h4 => (memByte_afterTimers el x hx).trans (h x hx h1 h2 h3 h4)

private theorem stdioInvV5_nil_reown {l owns1 owns2 s}
    (h : PipeStdioInv l owns1 [] s) : PipeStdioInv l owns2 [] s :=
  { h with heapFiles := by simp }

private theorem mappingAt?_same_page (sp : AddressSpace) {a b : Nat}
    (h : a / BackingStore.pageSize = b / BackingStore.pageSize) :
    sp.mappingAt? a = sp.mappingAt? b := by
  simp only [AddressSpace.mappingAt?, h]

private theorem taskEntry_of_kept_lp {m k : KernelData} {W : List Range} {tid : Tid}
    (fr : KeptBytes m k W) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_, eq⟩ := fr.eq
  exact h.of_tasks (by rw [eq]) (by rw [eq])

private theorem taskEntry_afterTimers_lp {m k : KernelData} {tid : Tid}
    (el : TimersExpired m k) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid :=
  h.of_tasks el.memory.2.2.1 el.memory.2.2.2

private theorem transformerField_off_le {i : Nat} (hi : i < 26) :
    80 + (if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)) + 8 ≤ 976 := by
  by_cases h1 : i < 2
  · simp [h1]; omega
  · by_cases h2 : i < 9
    · simp [h1, h2]; omega
    · by_cases h3 : i = 9
      · simp [h3]
      · simp [h1, h2, h3]; omega

/-! ### Step 1: Lift `PipeMemoryAt` onto `ChatPersistent.heapState`'s `H` -/

/-- Re-witness `state.memory` at `pos = 512` using the `H` from `alive.heapState`
    so `MainHeapState l entry m H` holds for the exact heap passed to `free(tokens)`. -/
theorem pipeMemory_with_mainHeap {l entry H0 exit fault tokens pos v m}
    (state : Loop.PipeState l ((chatHeapActivation l entry H0 (ChatPersistent l entry) exit fault).loop tokens) pos v m)
    (alive : ChatPersistent l entry m) :
    ∃ H phase epoch user,
      Loop.PipeMemoryAt l ((chatHeapActivation l entry H0 (ChatPersistent l entry) exit fault).loop tokens)
        m H phase epoch user ∧
      MainHeapState l entry m H := by
  obtain ⟨Horig, phase, epoch, user, mem0⟩ := state.memory
  obtain ⟨H, hs⟩ := alive.heapState
  have hNe : tokens ≠ 0 := alloc_ne_zero mem0.heap mem0.allocated
  obtain ⟨t, sorted, _, _, _, _, _, _, _, hTok⟩ := hs.tokenizer
  have hArr : memLoad m (Alloc.sp (chatCaller entry) + 8) 64 = tokens := mem0.array
  have hOwned : (tokens, 4608) ∈ H.allocs := by
    rcases hTok.1 with hZ | hIn
    · rw [hArr] at hZ; exact (hNe hZ).elim
    · rwa [hArr] at hIn
  refine ⟨H, phase, epoch, user, ?_, hs⟩
  refine { mem0 with
    allocated := hOwned
    heap := hs.inv
    stdio := stdioInvV5_nil_reown mem0.stdio }

/-! ### Step 2: Transport `MainHeapState` and `PipeMemoryAt` across `StdoutBytesKept` -/

set_option maxRecDepth 4096 in
/-- Transport `MainHeapState l entry m H` across any same-space, same-filesystem
    `stdout` write step satisfying `StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m m'`. -/
theorem mainHeapState_afterStdout {l entry m m' H}
    (p : ChatPersistent l entry m)
    (hs : MainHeapState l entry m H)
    (hSp : m'.currentSpace? = m.currentSpace?)
    (hFs : m'.fileSystem = m.fileSystem)
    (hKept : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m m') :
    MainHeapState l entry m' H := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hUL : Memory.userLimit < 2^64 := by decide
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 :=
    chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have hAbove := hKept.above p (by omega)
  obtain ⟨inv', keptAllocs⟩ := hKept.heapInv p hs.inv hSp hFs (by omega)
  have hView : Memory.space m' = Memory.space m := by simp [Memory.space, hSp]
  have hBaseNat : (mainBase entry).toNat = (mainBase entry + 968).toNat - 968 := by
    have hAt := p.window.at_ (k := 968) (by decide : 968 ≤ 32712)
    rwa [show (mainBase entry + 968) - BitVec.ofNat 64 968 = mainBase entry by bv_omega] at hAt
  have hFrameLoad {off bits : Nat} (_hPos : 0 < bits / 8) (hFit : off + bits / 8 ≤ 976) :
      memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
        memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
    have hAddr : (mainBase entry + BitVec.ofNat 64 off).toNat = (mainBase entry).toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : off % 2^64 = off := Nat.mod_eq_of_lt (by omega)
      rw [h1]; exact Nat.mod_eq_of_lt (by omega)
    exact memLoad_from_above_lp hAbove (by rw [hAddr]; omega) (by rw [hAddr]; omega)
  have hTokSlotEq : memLoad m' (Alloc.sp (chatCaller entry) + 8) 64 =
      memLoad m (Alloc.sp (chatCaller entry) + 8) 64 := by
    have hAddr : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
      change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 8).toNat = _
      rw [hSpEq, bv_sub_add_lp _ 3352 8 (by decide)]
      exact p.window.at_ (by decide : 3344 ≤ 32712)
    exact memLoad_from_above_lp hAbove (by rw [hAddr]; omega) (by rw [hAddr]; omega)
  have hGsEq : memLoad m' 0x417324 32 = memLoad m 0x417324 32 := by
    have hGsNat : (0x417324 : BitVec 64).toNat = 0x417324 := by decide
    have hOut : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x417324 := by decide
    have hBuf : (0x417c00 : BitVec 64).toNat = 0x417c00 := by decide
    have hErr : (0x4180ac : BitVec 64).toNat = 0x4180ac := by decide
    apply memLoad_congr
    intro i hi
    have hi4 : i < 4 := by omega
    have hAddr : ((0x417324 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x417324 + i := by
      have h := toNat_add_ofNat (a := (0x417324 : BitVec 64)) (n := 4) (by decide) hi4
      rwa [hGsNat] at h
    apply hKept ((0x417324 : BitVec 64) + BitVec.ofNat 64 i)
      (by rw [hAddr]; unfold Memory.userLimit; omega)
      (.inl (by rw [hAddr]; omega))
      (.inr (by change stdout.toNat + Musl.Stdio.fileBytes ≤ ((0x417324 : BitVec 64) + BitVec.ofNat 64 i).toNat; rw [hAddr]; omega))
      (.inl (by change ((0x417324 : BitVec 64) + BitVec.ofNat 64 i).toNat + 1 ≤ (0x417c00 : BitVec 64).toNat; rw [hAddr, hBuf]; omega))
      (.inl (by change ((0x417324 : BitVec 64) + BitVec.ofNat 64 i).toNat + 1 ≤ (0x4180ac : BitVec 64).toNat; rw [hAddr, hErr]; omega))
  exact hs.afterFrame inv' hView keptAllocs hGsEq hFrameLoad hTokSlotEq

set_option maxRecDepth 4096 in
/-- Transport `Loop.PipeMemoryAt` across any same-space, same-filesystem `stdout`
    write step satisfying `StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m m'`. -/
theorem pipeMemory_afterStdout {l entry} {lc : Loop.Context} {m m' H phase epoch epoch' user}
    (hCal : lc.caller = chatCaller entry)
    (hFiles : lc.files = [])
    (hTid : lc.tid = l.tid)
    (hEnv : lc.env = heapEnv l)
    (p : ChatPersistent l entry m)
    (p' : ChatPersistent l entry m')
    (mem : Loop.PipeMemoryAt l lc m H phase epoch user)
    (stdio' : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' })
    (input' : ChatInputAt l { l.initial with external := m' } phase)
    (tim' : VisitTimers epoch' m')
    (task' : CallsTaskEntry m' l.tid)
    (hSp : m'.currentSpace? = m.currentSpace?)
    (hFs : m'.fileSystem = m.fileSystem)
    (hKept : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m m') :
    Loop.PipeMemoryAt l lc m' H phase epoch' user := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 :=
    chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have hAbove := hKept.above p (by omega)
  obtain ⟨inv', keptAllocs⟩ := hKept.heapInv p (hEnv ▸ mem.heap) hSp hFs (by omega)
  have hFrameLoad {off bits : Nat} (hFit : off + bits / 8 ≤ 2384) :
      memLoad m' (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
        memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
    have hAddr : (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat =
        (mainBase entry + 968).toNat - (3352 - off) := by
      rw [hSpEq, bv_sub_add_lp _ 3352 off (by omega)]
      exact p.window.at_ (by omega)
    exact memLoad_from_above_lp hAbove (by rw [hAddr]; omega) (by rw [hAddr]; omega)
  have hLpLoad {off : BitVec 64} {bits : Nat} (hFit : off.toNat + bits / 8 ≤ 2384) :
      memLoad m' (Alloc.sp lc.caller + off) bits =
        memLoad m (Alloc.sp lc.caller + off) bits := by
    have hOff : off = BitVec.ofNat 64 off.toNat := BitVec.eq_of_toNat_eq (by simp)
    rw [hCal, hOff]; exact hFrameLoad hFit
  have hSaves' : Output.Epilogue.Saved lc.caller m' := by
    rw [hCal]
    have hOld : Output.Epilogue.Saved (chatCaller entry) m := hCal ▸ mem.saves
    refine ⟨fun i => ?_, ?_⟩
    · exact (hFrameLoad (off := 2328 + 8 * i.val) (bits := 64) (by have := i.isLt; omega)).trans (hOld.bank i)
    · rw [chatCaller_rsp_eq_sp_2376 entry]
      exact (hFrameLoad (off := 2376) (bits := 64) (by decide)).trans
        (chatCaller_rsp_eq_sp_2376 entry ▸ hOld.ret)
  have hUser' : CString m' (Alloc.sp lc.caller + 656) user := by
    rw [hCal]
    have hOld : CString m (Alloc.sp (chatCaller entry) + 656) user := hCal ▸ mem.userText
    refine ⟨hOld.1, readable_of_space_lp hSp hOld.2.1, ?_⟩
    intro i hi
    have hILt : i < user.length + 1 := by simpa using hi
    have hU := mem.userFit
    have hAddr : Alloc.sp (chatCaller entry) + 656 + BitVec.ofNat 64 i =
        Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (656 + i) := by
      have h656 : (656 : BitVec 64) = BitVec.ofNat 64 656 := rfl
      rw [h656, BitVec.ofNat_add, BitVec.add_assoc]
    rw [hAddr]
    exact (hFrameLoad (off := 656 + i) (bits := 8) (by omega)).trans
      (by rw [← hAddr]; exact hOld.2.2 i hi)
  have hCapEq : memLoad m' (Alloc.sp lc.caller + 92) 32 =
      memLoad m (Alloc.sp lc.caller + 92) 32 :=
    hLpLoad (off := 92) (bits := 32) (by decide)
  have hCapLe : (memLoad m (Alloc.sp lc.caller + 92) 32).toNat ≤ 1152 := mem.capacity
  have hTokensValid' : Assistant.Tokens m' lc.tokens (memLoad m' (Alloc.sp lc.caller + 92) 32).toNat := by
    rw [hCapEq]
    have hTV := mem.tokensValid
    refine ⟨hTV.length, fun i hi => readable_of_space_lp hSp (hTV.read i hi), ?_⟩
    intro i hi
    have hEq : memLoad m' (Assistant.cell lc.tokens i) 32 = memLoad m (Assistant.cell lc.tokens i) 32 := by
      unfold Assistant.cell
      exact memLoad_of_bytesKept_sub keptAllocs mem.allocated rfl (by omega)
    rw [hEq]; exact hTV.vocab i hi
  exact {
    room := region_of_space_lp hSp mem.room
    steps := (hLpLoad (off := 44) (bits := 32) (by decide)).trans mem.steps
    saves := hSaves'
    array := (hLpLoad (off := 8) (bits := 64) (by decide)).trans mem.array
    transformer := (hLpLoad (off := 24) (bits := 64) (by decide)).trans mem.transformer
    tokenizer := (hLpLoad (off := 32) (bits := 64) (by decide)).trans mem.tokenizer
    previousUser := (hLpLoad (off := 16) (bits := 64) (by decide)).trans mem.previousUser
    rendered := (hLpLoad (off := 48) (bits := 64) (by decide)).trans mem.rendered
    format := (hLpLoad (off := 56) (bits := 64) (by decide)).trans mem.format
    allocated := mem.allocated
    heap := hEnv.symm ▸ inv'
    sys := p'.sys
    injective := p'.window.injective
    quiet := tim'
    userText := hUser'
    arrayRead := readable_of_space_lp hSp mem.arrayRead
    capacity := by rw [hCapEq]; exact mem.capacity
    tokensValid := hTokensValid'
    stdio := hFiles.symm ▸ stdio'
    input := input'
    userFit := mem.userFit
    task := hTid.symm ▸ task'
  }

/-! ### Step 3: Tail `free(tokens)` `HeapPre` and post-free `Public.MainData` -/

private theorem numDisjoint_sub_lp {a b c : Range} (disj : NumDisjoint a b)
    (lo : b.1.toNat ≤ c.1.toNat) (hi : c.1.toNat + c.2 ≤ b.1.toNat + b.2) :
    NumDisjoint a c := by
  rcases disj with h | h
  · exact Or.inl (Nat.le_trans h lo)
  · exact Or.inr (Nat.le_trans hi h)

private theorem staticRanges_off_and_readable {l entry H m}
    (p : ChatPersistent l entry m) (inv : HeapInv (heapEnv l) m H)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    {k : Range} (hk : k ∈ FileHeap.staticRanges) :
    ((∀ r ∈ H.regions, NumDisjoint (keepRange k) r.range) ∧
      NumDisjoint k (ctxAddr, ctxSize) ∧ NumDisjoint k (errnoAddr 0x418078, 4)) ∧
    Readable m k.1 (max 1 k.2) := by
  have hMeta : Within (keepRange k) (0x416fa0, 0x1220) ∧
      NumDisjoint k (ctxAddr, ctxSize) ∧ NumDisjoint k (errnoAddr 0x418078, 4) := by
    simp only [FileHeap.staticRanges, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by unfold Within keepRange; decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩
  have hOff : (∀ r ∈ H.regions, NumDisjoint (keepRange k) r.range) ∧
      NumDisjoint k (ctxAddr, ctxSize) ∧ NumDisjoint k (errnoAddr 0x418078, 4) :=
    ⟨fun r hr => NumDisjoint.within hMeta.1 ⟨Nat.le_refl _, Nat.le_refl _⟩
      (inv.1.regionsForeign r hr _ p.layout.dataSeg).symm, hMeta.2⟩
  refine ⟨hOff, ?_⟩
  simp only [FileHeap.staticRanges, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stdio.staticIn.readable
  · exact stdio.staticOut.readable
  · exact stdio.staticErr.readable
  · -- `(0x4177c8, 8)`: same page `0x417` as `listHead` (`0x4177c0`)
    have hHead := stdio.listHead.1
    refine ⟨by decide, fun i hi => ?_⟩
    have hMap := mappingAt?_same_page (Memory.space m) (a := (0x4177c0 : BitVec 64).toNat + 0)
      (b := (0x4177c8 : BitVec 64).toNat + i)
      (by change 0x4177c0 / 4096 = (0x4177c8 + i) / 4096; omega)
    have h0 := hHead.2 0 (by decide)
    rwa [← hMap]
  · -- `(0x4177e0, 1032)`: bytes 0..7 share page `0x417` with `stdin.bufRead` (`0x4177e8`), bytes 8..1031 are `stdin.bufRead`
    have hBuf := stdio.staticIn.bufRead
    refine ⟨by decide, fun i hi => ?_⟩
    by_cases h8 : i < 8
    · have hMap := mappingAt?_same_page (Memory.space m) (a := (FileKind.stdin.buffer stdin).toNat + 0)
        (b := (0x4177e0 : BitVec 64).toNat + i)
        (by unfold FileKind.buffer; change 0x4177e8 / 4096 = (0x4177e0 + i) / 4096; omega)
      have h0 := hBuf.2 0 (by unfold FileKind.capacity; decide)
      rwa [← hMap]
    · have hEq : (0x4177e0 : BitVec 64).toNat + i = (FileKind.stdin.buffer stdin).toNat + (i - 8) := by
        unfold FileKind.buffer; change 0x4177e0 + i = 0x4177e8 + (i - 8); omega
      rw [hEq]; exact hBuf.2 (i - 8) (by change i - 8 < 1024; omega)
  · -- `(0x417c00, 1032)`: bytes 0..7 share page `0x417` with `stdout.bufRead` (`0x417c08`), bytes 8..1031 are `stdout.bufRead`
    have hBuf := stdio.staticOut.bufRead
    refine ⟨by decide, fun i hi => ?_⟩
    by_cases h8 : i < 8
    · have hMap := mappingAt?_same_page (Memory.space m) (a := (FileKind.stdout.buffer stdout).toNat + 0)
        (b := (0x417c00 : BitVec 64).toNat + i)
        (by unfold FileKind.buffer; change 0x417c08 / 4096 = (0x417c00 + i) / 4096; omega)
      have h0 := hBuf.2 0 (by unfold FileKind.capacity; decide)
      rwa [← hMap]
    · have hEq : (0x417c00 : BitVec 64).toNat + i = (FileKind.stdout.buffer stdout).toNat + (i - 8) := by
        unfold FileKind.buffer; change 0x417c00 + i = 0x417c08 + (i - 8); omega
      rw [hEq]; exact hBuf.2 (i - 8) (by change i - 8 < 1024; omega)
  · -- `(0x416fc0, 24)`: covered by the three 8-byte references at `0x416fc0`, `0x416fc8`, `0x416fd0`
    have r0 := (stdio.references (0x416fc0, stderr) (by simp)).1
    have r1 := (stdio.references (0x416fc8, stdin) (by simp)).1
    have r2 := (stdio.references (0x416fd0, stdout) (by simp)).1
    refine ⟨by decide, fun i hi => ?_⟩
    by_cases h1 : i < 8
    · exact r0.2 i h1
    · by_cases h2 : i < 16
      · have eq : (0x416fc0 : BitVec 64).toNat + i = (0x416fc8 : BitVec 64).toNat + (i - 8) := by
          change 0x416fc0 + i = 0x416fc8 + (i - 8); omega
        rw [eq]; exact r1.2 (i - 8) (by omega)
      · have eq : (0x416fc0 : BitVec 64).toNat + i = (0x416fd0 : BitVec 64).toNat + (i - 16) := by
          change 0x416fc0 + i = 0x416fd0 + (i - 16); omega
        rw [eq]; exact r2.2 (i - 16) (by omega)
  · exact (stdio.references (0x417008, stderr) (by simp)).1
  · exact (stdio.references (0x417108, stdin) (by simp)).1
  · exact (stdio.references (0x417208, stdout) (by simp)).1
  · exact stdio.noThreads.1
  · exact stdio.needLocks.1
  · exact stdio.listLock.1
  · exact stdio.listHead.1

private theorem rodata_global_disj_tp :
    ∀ g ∈ rodataFields ++ globalFields, NumDisjoint g.range (0x418078, 8) := by
  unfold NumDisjoint; decide +kernel

private theorem rodata_global_disj_errno :
    ∀ g ∈ rodataFields ++ globalFields, NumDisjoint g.range (errnoAddr 0x418078, 4) := by
  unfold NumDisjoint; decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Build `HeapPre` for chat's terminal tail-call `free(tokens)` (`freeScratch = 2176`). -/
theorem freeHeapPre_of_mainHeap {l ds H0 H m' v' tokens} {c : Call}
    (cut : CutState l .chat ds H0) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (p' : ChatPersistent l (atPrefix l ds) m')
    (hs' : MainHeapState l (atPrefix l ds) m' H)
    (stdio' : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' })
    (tail : Output.Epilogue.Tail (chatCaller (atPrefix l ds)) c v' m' tokens)
    (hDf : c.args[22].get 1 = 0) :
    HeapPre ⟨c, heapEnv l, H, 0x418078, chatFinalKeep (atPrefix l ds)⟩ c.args c.mem freeScratch none := by
  have hLow := p'.window.low; have hHi := p'.window.high; have hSb := p'.layout.stackBase
  have hBaseWin := p'.window.base
  obtain ⟨fx, hfx, fxLo, fxHi⟩ := p'.layout.stackForeign
  rw [hBaseWin] at fxLo fxHi
  have hWinOff : OffHeapRange H (windowRange (mainBase (atPrefix l ds) + 968) 32712 56) := by
    have hLowW : (windowRange (mainBase (atPrefix l ds) + 968) 32712 56).1.toNat +
        (windowRange (mainBase (atPrefix l ds) + 968) 32712 56).2 ≤ Memory.userLimit := by
      dsimp only [windowRange]; rw [hBaseWin]; omega
    refine ⟨hLowW, fun r hr => ?_, ?_, fun f hf => ?_⟩
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
        (by unfold Within windowRange; dsimp only; rw [hBaseWin]; exact ⟨fxLo, fxHi⟩)
        (hs'.inv.1.regionsForeign r hr fx hfx)
    · exact .inl (by dsimp only [windowRange]; rw [hBaseWin]
                     have : ctxAddr.toNat + ctxSize ≤ 0x419000 := by decide
                     omega)
    · have hFHi : f.range.1.toNat + f.range.2 ≤ 0x419000 := by
        have hAll : ∀ g ∈ rodataFields ++ globalFields, g.range.1.toNat + g.range.2 ≤ 0x419000 := by decide +kernel
        exact hAll f hf
      exact .inl (by dsimp only [windowRange]; rw [hBaseWin]; omega)
  have hDataOff (w : Range) (hw : Within w (0x416fa0, 0x1220))
      (hwCtx : NumDisjoint (ctxAddr, ctxSize) w)
      (hwStat : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range w) :
      OffHeapRange H w :=
    ⟨Nat.le_trans hw.2 (by decide),
     fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw (hs'.inv.1.regionsForeign r hr _ p'.layout.dataSeg),
     hwCtx, hwStat⟩
  have hTpOff : OffHeapRange H (0x418078, 8) :=
    hDataOff _ (by unfold Within; decide) (by unfold NumDisjoint; decide) rodata_global_disj_tp
  have hErrOff : OffHeapRange H (errnoAddr 0x418078, 4) :=
    hDataOff _ (by unfold Within; decide) (by unfold NumDisjoint; decide) rodata_global_disj_errno
  have hMainIn : InWindow (mainBase (atPrefix l ds) + 968) 32712 56 (mainBase (atPrefix l ds), 976) :=
    ⟨968, by decide, by dsimp only; decide, by bv_omega⟩
  have hMap := hs'.mapping
  have hCkEq : chatCheckpoint (atPrefix l ds) = (memLoad m' (mainBase (atPrefix l ds) + 80 + 272) 64, 7160352768) :=
    Prod.ext hMap.1.symm rfl
  have hCkData : NumDisjoint (chatCheckpoint (atPrefix l ds)) (0x416fa0, 0x1220) := by
    rw [hCkEq]; exact hMap.2.2.2.1 _ p'.layout.dataSeg
  have hHere : HeapHere (heapEnv l) H 0x418078 (chatFinalKeep (atPrefix l ds)) m'
      (mainBase (atPrefix l ds) + 968) 32712 56 := by
    refine {
      window := p'.window
      inv := hs'.inv
      sys := p'.sys
      errno := p'.errno
      tpOut := ⟨by decide, .inl (Nat.le_trans (by decide : (0x418078 : Ptr).toNat + 8 ≤ 0x419000) hSb)⟩
      stackOff := hWinOff
      tpOff := hTpOff
      errnoOff := hErrOff
      auxv := fun hZ => (hs'.initDone_ne_zero hZ).elim
      keepOff := fun k hk => by
        unfold chatFinalKeep at hk
        rcases List.mem_cons.mp hk with rfl | h1
        · have hKr : keepRange (chatCheckpoint (atPrefix l ds)) = chatCheckpoint (atPrefix l ds) := rfl
          rw [hKr]
          exact ⟨fun r hr => by rw [hCkEq]; exact hMap.2.2.2.2.1 r hr,
            numDisjoint_sub_lp hCkData (by decide) (by decide),
            numDisjoint_sub_lp hCkData (by decide) (by decide)⟩
        · rcases List.mem_cons.mp h1 with rfl | h2
          · have hKr : keepRange (mainBase (atPrefix l ds), 976) = (mainBase (atPrefix l ds), 976) := rfl
            have hOff := HeapHere.offWindow hWinOff p'.window hMainIn
            rw [hKr]
            have hSub := HeapHere.within p'.window hMainIn
            unfold Within at hSub; simp only [hBaseWin] at hSub
            have hEO := p'.layout.errnoOut
            exact ⟨fun r hr => (hOff.regions r hr).symm, hOff.ctx.symm,
              by rcases hEO.2 with lo | hi <;> unfold NumDisjoint <;> dsimp only <;> omega⟩
          · rcases List.mem_append.mp h2 with hStatic | hExit
            · exact (staticRanges_off_and_readable p' hs'.inv stdio' hStatic).1
            · exact chatExitRanges_off hs'.inv p'.layout.dataSeg hExit
      keepMapped := fun k hk => by
        unfold chatFinalKeep at hk
        rcases List.mem_cons.mp hk with rfl | h1
        · change Readable m' (chatCheckpoint (atPrefix l ds)).1 7160352768
          rw [hCkEq]; exact hMap.2.2.2.2.2
        · rcases List.mem_cons.mp h1 with rfl | h2
          · change Readable m' (mainBase (atPrefix l ds)) 976
            rw [show mainBase (atPrefix l ds) = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 968 by bv_omega]
            exact p'.window.readAt (by decide) (by decide)
          · rcases List.mem_append.mp h2 with hStatic | hExit
            · exact (staticRanges_off_and_readable p' hs'.inv stdio' hStatic).2
            · exact chatExitRanges_readable p'.exitReads hExit
    }
  have hCRsp : c.rsp = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 976 := by
    rw [tail.stack, chatCaller_rsp]; unfold mainBase; bv_omega
  have hCRet : c.ret = 0x401293 := tail.ret.trans (chatEntryReturnWord cut here)
  have hCReturnable : c.Returnable := by
    refine ⟨?_, by rw [hCRet]; decide⟩
    rw [tail.mem, hCRsp]
    exact p'.window.readAt (k := 976) (n := 8) (by decide) (by decide)
  have hCFs : word c.args 53 = 0x418078 :=
    fs_of_savedControls_lp tail.bank.2.2.2.2.2.2 cut.extra.locals.fs
  have hCAlign : c.rsp.toNat % 16 = 8 := by
    have hAt := p'.window.at_ (k := 976) (by decide : 976 ≤ 32712)
    have hAbi := p'.abi
    rw [hCRsp, hAt]; omega
  have hKeepScratch : ∀ x ∈ chatFinalKeep (atPrefix l ds),
      NumDisjoint x ((mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 (976 + freeScratch), freeScratch) := by
    have hScNat : ((mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 (976 + freeScratch)).toNat =
        (mainBase (atPrefix l ds) + 968).toNat - (976 + freeScratch) :=
      p'.window.at_ (by unfold freeScratch; decide)
    intro x hx
    unfold chatFinalKeep at hx
    rcases List.mem_cons.mp hx with rfl | h1
    · rw [hCkEq]
      apply numDisjoint_sub_lp (hMap.2.2.2.1 fx hfx)
      · change fx.1.toNat ≤ _; rw [hScNat]
        exact Nat.le_trans fxLo (Nat.sub_le_sub_left (by unfold freeScratch; decide) _)
      · change _ + freeScratch ≤ fx.1.toNat + fx.2; rw [hScNat]
        have hSub : (mainBase (atPrefix l ds) + 968).toNat - (976 + freeScratch) + freeScratch ≤
            (mainBase (atPrefix l ds) + 968).toNat - 32712 + (32712 + 56) := by
          unfold freeScratch; omega
        exact Nat.le_trans hSub fxHi
    · rcases List.mem_cons.mp h1 with rfl | h2
      · have hMbNat : (mainBase (atPrefix l ds)).toNat = (mainBase (atPrefix l ds) + 968).toNat - 968 := by
          have hAt := p'.window.at_ (k := 968) (by decide : 968 ≤ 32712)
          rwa [show (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 968 = mainBase (atPrefix l ds) by bv_omega] at hAt
        exact .inr (by dsimp only; rw [hScNat, hMbNat]; unfold freeScratch; omega)
      · rcases List.mem_append.mp h2 with hStatic | hExit
        · have hB : ∀ r ∈ FileHeap.staticRanges, r.1.toNat + r.2 ≤ 0x419000 := by decide +kernel
          have hX := hB x hStatic
          exact .inl (by dsimp only; rw [hScNat]; unfold freeScratch; omega)
        · have hB : ∀ r ∈ chatExitRanges, r.1.toNat + r.2 ≤ 0x419000 := by decide +kernel
          have hX := hB x hExit
          exact .inl (by dsimp only; rw [hScNat]; unfold freeScratch; omega)
  exact hHere.pre p'.layout.codeEq tail.mem (k := 976) (depth := freeScratch) hCRsp
    (by unfold freeScratch; decide) (by decide) hCReturnable hCFs hDf hCAlign
    p'.layout.errnoOut (fun _ eq _ => nomatch eq) hKeepScratch

set_option maxRecDepth 4096 in
/-- Recover `Public.MainData` on the heap `J` returned by chat's tail `free(tokens)`. -/
theorem mainData_afterTokenFree {l ds H0 H m' v' tokens} {c : Call} {ret : Out} {J : HeapState}
    (cut : CutState l .chat ds H0)
    (p' : ChatPersistent l (atPrefix l ds) m')
    (hs' : MainHeapState l (atPrefix l ds) m' H)
    (tail : Output.Epilogue.Tail (chatCaller (atPrefix l ds)) c v' m' tokens)
    (hAlloc : (tokens, 4608) ∈ H.allocs)
    (hArr : memLoad m' (Alloc.sp (chatCaller (atPrefix l ds)) + 8) 64 = tokens)
    (hp : HeapPost ⟨c, heapEnv l, H, 0x418078, chatFinalKeep (atPrefix l ds)⟩ ret J freeScratch none)
    (hAllocs : J.allocs = H.allocs.filter (·.1 != tokens))
    (hKept : BytesKept c.mem ret.store J.allocs) :
    ∃ t sorted, Public.MainData (heapEnv l) l.ports.model J ret t sorted := by
  have hChatRet : (chatCaller (atPrefix l ds)).Returns ret := tail.returned hp.returns
  have hRetSp : word ret.values 4 = mainBase (atPrefix l ds) := by
    rw [hChatRet.2.1, chatCaller_rsp]; rfl
  have hRetBx : word ret.values 3 = mainBase (atPrefix l ds) + 80 := by
    rw [hChatRet.2.2.1]
    have h0 : word (chatCaller (atPrefix l ds)).args 3 = reg (atPrefix l ds) .rbx := by
      simp only [chatCaller, word, argsOf_get]; rfl
    exact h0.trans cut.extra.transformer.object
  obtain ⟨t0, hTok0, _⟩ := cut.extra.tokenizer
  have hRetBp : word ret.values 5 = mainBase (atPrefix l ds) + 368 := by
    rw [hChatRet.2.2.2.1]
    have h0 : word (chatCaller (atPrefix l ds)).args 5 = reg (atPrefix l ds) .rbp := by
      simp only [chatCaller, word, argsOf_get]; rfl
    exact h0.trans hTok0.object
  have hRetFs : word ret.values 53 = 0x418078 :=
    fs_of_savedControls_lp hChatRet.2.2.2.2.2.2.2.2 cut.extra.locals.fs
  have hRetAlign : (word ret.values 4).toNat % 16 = 0 := by
    rw [hRetSp]
    have hAt := p'.window.at_ (k := 968) (by decide : 968 ≤ 32712)
    rw [show (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 968 = mainBase (atPrefix l ds) by bv_omega] at hAt
    have hAbi := p'.abi; have hLow := p'.window.low; omega
  have hWinRet : Llama2c.Calls.Window ret.store (mainBase (atPrefix l ds) + 968) 32712 56 := by
    have hWinC : Llama2c.Calls.Window c.mem (mainBase (atPrefix l ds) + 968) 32712 56 := tail.mem ▸ p'.window
    have hInvC : HeapInv (heapEnv l) c.mem H := tail.mem ▸ hs'.inv
    have hCode : (heapEnv l).code = Img.code := p'.layout.codeEq
    refine {
      low := hWinC.low
      high := hWinC.high
      read := FileHeap.foreignReadable hInvC hp p'.layout.stackForeign hWinC.read
      write := by
        have hStackWriteForeign : FileHeap.Foreign (heapEnv l)
            ((mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 32712) 32712 := by
          obtain ⟨r, hr, h1, h2⟩ := p'.layout.stackForeign
          exact ⟨r, hr, h1, by omega⟩
        have hW := FileHeap.foreignWritable hInvC hp hStackWriteForeign
          (hCode.symm ▸ hWinC.write) p'.layout.instructions
        exact hCode ▸ hW
      injective := hp.inj
    }
  have hKeepM : BytesKept m' ret.store (chatFinalKeep (atPrefix l ds)) := tail.mem ▸ hp.keep
  have hFrameEq {off bits : Nat} (hFit : off + bits / 8 ≤ 976) :
      memLoad ret.store (mainBase (atPrefix l ds) + BitVec.ofNat 64 off) bits =
        memLoad m' (mainBase (atPrefix l ds) + BitVec.ofNat 64 off) bits :=
    memLoad_of_bytesKept_sub hKeepM (chatFinalKeep_main (atPrefix l ds)) rfl hFit
  have hTrEq (i : Nat) (hi : i < 26) :
      transformerField ret.store (mainBase (atPrefix l ds) + 80) i =
        transformerField m' (mainBase (atPrefix l ds) + 80) i := by
    unfold transformerField
    let off : Nat := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
    change memLoad ret.store (mainBase (atPrefix l ds) + 80 + BitVec.ofNat 64 off) 64 =
      memLoad m' (mainBase (atPrefix l ds) + 80 + BitVec.ofNat 64 off) 64
    have hOffLe : 80 + off + 8 ≤ 976 := transformerField_off_le hi
    have hAdd : mainBase (atPrefix l ds) + 80 + BitVec.ofNat 64 off =
        mainBase (atPrefix l ds) + BitVec.ofNat 64 (80 + off) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [hAdd]; exact hFrameEq (bits := 64) hOffLe
  have hTokNe0 : tokens ≠ 0 := alloc_ne_zero hs'.inv hAlloc
  obtain ⟨t, sorted, ht1, ht2, ht3, ht4, htRec, htIdx, htSep, htTok⟩ := hs'.tokenizer
  rw [hArr] at htTok
  obtain ⟨hNeVoc, hNeSco, hNeSrt, hNePcs, hNeTr, hNeSam⟩ := htTok.2 hTokNe0
  have hSurvive {p : Ptr} {n : Nat} (hIn : (p, n) ∈ H.allocs) (hNe : p ≠ tokens) :
      (p, n) ∈ J.allocs := by
    rw [hAllocs, List.mem_filter]
    exact ⟨hIn, by simp [hNe]⟩
  have hRecJ : Llama2c.BuildTokenizer.Records t J ret.store 32000 := by
    have hArgEq : word c.args 7 = tokens := tail.arg
    exact Public.recordsAfterTokenFree
      (c := ⟨c, heapEnv l, H, 0x418078, chatFinalKeep (atPrefix l ds)⟩)
      (tail.mem ▸ htRec) hp (hArgEq ▸ hAllocs) hKept
      (hArgEq ▸ hNeVoc.symm) (hArgEq ▸ hNeSco.symm)
      (fun i hi => by rw [tail.mem, hArgEq]; exact (hNePcs i hi).symm)
  have hPtrEq (j : Nat) (hj : j < 32000) : t.ptr ret.store j = t.ptr m' j := by
    unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
    have hVocJ : (t.vocab, 256000) ∈ J.allocs := hSurvive htRec.vocab hNeVoc.symm
    exact (memLoad_of_bytesKept_sub hKept hVocJ rfl (by omega)).trans (by rw [tail.mem])
  have hFdEq : memLoad ret.store (mainBase (atPrefix l ds) + 80 + 264) 32 =
      memLoad m' (mainBase (atPrefix l ds) + 80 + 264) 32 := by
    have hAdd : mainBase (atPrefix l ds) + 80 + 264 = mainBase (atPrefix l ds) + BitVec.ofNat 64 344 := by bv_omega
    rw [hAdd]; exact hFrameEq (bits := 32) (by decide)
  have hMapEq : memLoad ret.store (mainBase (atPrefix l ds) + 80 + 272) 64 =
      memLoad m' (mainBase (atPrefix l ds) + 80 + 272) 64 := by
    have hAdd : mainBase (atPrefix l ds) + 80 + 272 = mainBase (atPrefix l ds) + BitVec.ofNat 64 352 := by bv_omega
    rw [hAdd]; exact hFrameEq (bits := 64) (by decide)
  have hLenEq : memLoad ret.store (mainBase (atPrefix l ds) + 80 + 280) 64 =
      memLoad m' (mainBase (atPrefix l ds) + 80 + 280) 64 := by
    have hAdd : mainBase (atPrefix l ds) + 80 + 280 = mainBase (atPrefix l ds) + BitVec.ofNat 64 360 := by bv_omega
    rw [hAdd]; exact hFrameEq (bits := 64) (by decide)
  have hDesc : DescriptorIs ret.store 3 (.file l.ports.model) := by
    have hOld : DescriptorIs c.mem 3 (.file l.ports.model) := tail.mem ▸ p'.modelFd
    obtain ⟨tbl, fd, desc, hTbl, hFd, hDesc, hTag⟩ := hOld
    exact ⟨tbl, fd, desc, (KernelKept.currentFileTable hp.frame.kernel).trans hTbl, hFd,
      KernelKept.openFile_static hp.frame.kernel hDesc (.inl ⟨l.ports.model, hTag⟩), hTag⟩
  have hCkAfter := hp.keepAfter (chatCheckpoint (atPrefix l ds)) (chatFinalKeep_checkpoint (atPrefix l ds))
  have hMap := hs'.mapping
  refine ⟨t, sorted, ?_⟩
  refine {
    fs := hRetFs
    df := hp.df
    aligned := hRetAlign
    window := hRetSp.symm ▸ hWinRet
    foreignStack := hRetSp.symm ▸ p'.layout.stackForeign
    stackBase := hRetSp.symm ▸ p'.layout.stackBase
    transformer := hRetSp.symm ▸ hRetBx
    owns := fun i hi => by
      rw [hRetSp, hTrEq i hi]
      rcases hs'.owns i hi with hZ | ⟨n, hIn⟩
      · exact .inl hZ
      · exact .inr ⟨n, hSurvive hIn (hNeTr i hi).symm⟩
    distinct := fun i hi j hj => by
      rw [hRetSp, hTrEq i hi, hTrEq j (by omega)]
      exact hs'.distinct i hi j hj
    classifier := by rw [hRetSp, hTrEq 9 (by decide)]; exact hs'.classifier
    fd := by rw [hRetSp]; exact hFdEq.trans hs'.fd
    descriptor := hDesc
    length := by rw [hRetSp]; exact hLenEq.trans hs'.length
    mapping := by
      rw [hRetSp, hMapEq]
      refine ⟨hMap.2.1, hMap.2.2.1, hMap.2.2.2.1, ?_, ?_⟩
      · intro r hr
        have hCk : NumDisjoint (chatCheckpoint (atPrefix l ds)) r.range := hCkAfter.1 r hr
        have hCkP : (memLoad m' (mainBase (atPrefix l ds) + 80 + 272) 64, 7160352768) =
            chatCheckpoint (atPrefix l ds) := Prod.ext hMap.1 rfl
        rw [hCkP]; exact hCk
      · have hRd : Readable ret.store (chatCheckpoint (atPrefix l ds)).1 7160352768 := hCkAfter.2
        rw [hMap.1]; exact hRd
    tokenizer := hRetSp.symm ▸ hRetBp
    vocab := by rw [hRetSp]; exact (hFrameEq (off := 368) (bits := 64) (by decide)).trans ht1
    scores := by rw [hRetSp]; exact (hFrameEq (off := 376) (bits := 64) (by decide)).trans ht2
    index := by rw [hRetSp]; exact (hFrameEq (off := 384) (bits := 64) (by decide)).trans ht3
    count := by rw [hRetSp]; exact (hFrameEq (off := 392) (bits := 32) (by decide)).trans ht4
    records := hRecJ
    indexOwned := by
      rcases htIdx with hZ | hIn
      · exact .inl hZ
      · exact .inr (hSurvive hIn hNeSrt.symm)
    separate := fun i hi hp0 => by
      rw [hRetSp, hTrEq i hi] at hp0 ⊢
      obtain ⟨s1, s2, s3, s4⟩ := htSep i hi hp0
      exact ⟨s1, s2, s3, fun j hj => by rw [hPtrEq j hj]; exact s4 j hj⟩
    sampler := by
      rw [hRetSp]; dsimp only
      have hSEq : memLoad ret.store (mainBase (atPrefix l ds) + 56) 64 =
          memLoad m' (mainBase (atPrefix l ds) + 56) 64 := hFrameEq (off := 56) (bits := 64) (by decide)
      rw [hSEq]
      refine ⟨?_, fun hnz => ?_⟩
      · rcases hs'.sampler.1 with hZ | hIn
        · exact .inl hZ
        · exact .inr (hSurvive hIn hNeSam.symm)
      · obtain ⟨s1, s2⟩ := hs'.sampler.2 hnz
        have hVocEq : memLoad ret.store (mainBase (atPrefix l ds) + 368) 64 =
            memLoad m' (mainBase (atPrefix l ds) + 368) 64 := hFrameEq (off := 368) (bits := 64) (by decide)
        exact ⟨fun i hi => by rw [hTrEq i hi]; exact s1 i hi, by rw [hVocEq]; exact s2⟩
  }

/-! ### Step 4: Unified `LastPrinted` constructor for all four `putchar('\n')` paths -/

private theorem lastPrinted_of_stdoutStep {l ds H0 exit fault tokens H v m p o rs phase epoch epoch' user}
    (cut : CutState l .chat ds H0) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (state : Loop.PipeState l ((chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens) 512 v m)
    (mem : Loop.PipeMemoryAt l ((chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens)
      m H phase epoch user)
    (pM : ChatPersistent l (atPrefix l ds) m)
    (hsM : MainHeapState l (atPrefix l ds) m H)
    (args : Newline.Args .trailing v m p)
    (hAbi : p.Returns o)
    (hDfO : o.values[22] = p.args[22])
    (hHist : Public.history.holds rs)
    (hFee : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l m + 1)
    (pO : ChatPersistent l (atPrefix l ds) o.store)
    (stdioO : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store })
    (inputO : ChatInputAt l { l.initial with external := o.store } phase)
    (timO : VisitTimers epoch' o.store)
    (taskO : CallsTaskEntry o.store l.tid)
    (hSp : o.store.currentSpace? = m.currentSpace?)
    (hFs : o.store.fileSystem = m.fileSystem)
    (hKept : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) m o.store) :
    Public.LastPrinted (chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault)
      tokens H p m o rs := by
  have hsO : MainHeapState l (atPrefix l ds) o.store H :=
    mainHeapState_afterStdout pM hsM hSp hFs hKept
  have memO : Loop.PipeMemoryAt l ((chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens)
      o.store H phase epoch' user :=
    pipeMemory_afterStdout rfl rfl rfl rfl pM pO mem stdioO inputO timO taskO hSp hFs hKept
  have hDfClear : o.values[22].get 1 = 0 := by
    rw [hDfO, args.df]; exact state.df
  refine {
    abi := hAbi
    history := hHist
    fee := hFee
    memory := ⟨phase, epoch', user, memO⟩
    alive := pO
    free := fun c tail =>
      freeHeapPre_of_mainHeap cut here pO hsO stdioO tail (tail.df.symm ▸ hDfClear)
    main := fun c ret J tail hp hAllocs hKeptJ =>
      mainData_afterTokenFree cut pO hsO tail memO.allocated memO.array hp hAllocs hKeptJ
  }

/-! ### Step 5: Shared `__overflow` / writer helpers and 4-way dispatch -/

private theorem pipeSpent_eq_of_highWrites_lp {l : Launch} {m k : KernelData} {W : List Range}
    (inj : AllInjective m) (fr : KeptBytes m k W)
    (hHigh : ∀ w ∈ W, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) :
    Loop.pipeSpent l k = Loop.pipeSpent l m := by
  obtain ⟨_, eq⟩ := fr.eq
  have hSink : k.pipe? l.ports.sink = m.pipe? l.ports.sink := by simp [KernelData.pipe?, eq]
  have hField (q : Ptr) (hq : q = stdout ∨ q = stderr) (off : Nat) (ho : off = 40 ∨ off = 56) :
      field k q off 64 = field m q off 64 := by
    have hBound : (q + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by
      rcases hq with rfl | rfl <;> rcases ho with rfl | rfl <;> decide
    apply fr.load (Nat.le_trans hBound (by decide))
    intro w hw
    exact inj.apart (Nat.le_trans hBound (by decide)) (hHigh w hw).2
      (.inl (Nat.le_trans hBound (hHigh w hw).1))
  have hPend (q : Ptr) (hq : q = stdout ∨ q = stderr) : Musl.Stdio.pending k q = Musl.Stdio.pending m q := by
    unfold Musl.Stdio.pending; rw [hField q hq 40 (.inl rfl), hField q hq 56 (.inr rfl)]
  unfold Loop.pipeSpent pipeWritten stdoutPending stderrPending filePending
  simp only [Spec.Llama2c.pipeBytes, hSink]
  change _ + Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
    _ + Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
  rw [hPend stdout (.inl rfl), hPend stderr (.inr rfl)]

private theorem stdout_pending_advance_spent {l : Launch} {m k : KernelData} {W : List Range}
    (inj : AllInjective m) (fr : KeptBytes m k W)
    (hOut : ∀ w ∈ W, StdoutWriteRange w)
    (hPend : Musl.Stdio.pending k stdout = Musl.Stdio.pending m stdout + 1) :
    Loop.pipeSpent l k = Loop.pipeSpent l m + 1 := by
  obtain ⟨_, eq⟩ := fr.eq
  have hSink : k.pipe? l.ports.sink = m.pipe? l.ports.sink := by simp [KernelData.pipe?, eq]
  have hErrField (off : Nat) (ho : off = 40 ∨ off = 56) :
      field k stderr off 64 = field m stderr off 64 := by
    have hBound : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by
      rcases ho with rfl | rfl <;> decide
    have hDisjOut : NumDisjoint (stderr + BitVec.ofNat 64 off, 8) (stdout, Musl.Stdio.fileBytes) := by
      rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide)
    have hDisjBuf : NumDisjoint (stderr + BitVec.ofNat 64 off, 8) (0x417c00, 1032) := by
      rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide)
    have hDisjErr : NumDisjoint (stderr + BitVec.ofNat 64 off, 8) (0x4180ac, 4) := by
      rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide)
    apply fr.load (Nat.le_trans hBound (by decide))
    intro w hw
    rcases hOut w hw with hSt | hO | hB | hE
    · exact inj.apart (Nat.le_trans hBound (by decide)) hSt.2 (.inl (Nat.le_trans hBound hSt.1))
    · exact inj.apart (Nat.le_trans hBound (by decide)) (Nat.le_trans hO.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hO hDisjOut)
    · exact inj.apart (Nat.le_trans hBound (by decide)) (Nat.le_trans hB.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hB hDisjBuf)
    · exact inj.apart (Nat.le_trans hBound (by decide)) (Nat.le_trans hE.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hE hDisjErr)
  have hErrPend : Musl.Stdio.pending k stderr = Musl.Stdio.pending m stderr := by
    unfold Musl.Stdio.pending; rw [hErrField 40 (.inl rfl), hErrField 56 (.inr rfl)]
  unfold Loop.pipeSpent pipeWritten stdoutPending stderrPending filePending
  simp only [Spec.Llama2c.pipeBytes, hSink]
  change _ + Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
    _ + Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr + 1
  rw [hPend, hErrPend]; omega

private theorem pipeInputWindow_of_stdoutWrites {l : Launch} {entry : KernelState} {m k : KernelData}
    {W : List Range} {rem : List UInt8}
    (p : ChatPersistent l entry m) (hInRep : FileRep m stdin .stdin)
    (hInput : PipeInputWindow l { l.initial with external := m } rem)
    (fr : KeptBytes m k W)
    (hOut : ∀ w ∈ W, StdoutWriteRange w) :
    PipeInputWindow l { l.initial with external := k } rem := by
  obtain ⟨_, eq⟩ := fr.eq
  have hSource : k.pipe? l.ports.source = m.pipe? l.ports.source := by simp [KernelData.pipe?, eq]
  have hRangeApart {a : Ptr} {n : Nat}
      (hLow : a.toNat + n ≤ 0x419000)
      (hO : NumDisjoint (a, n) (stdout, Musl.Stdio.fileBytes))
      (hB : NumDisjoint (a, n) (0x417c00, 1032))
      (hE : NumDisjoint (a, n) (0x4180ac, 4)) :
      ∀ w ∈ W, Apart m a n w.1 w.2 := by
    intro w hw
    rcases hOut w hw with hSt | hOw | hBw | hEw
    · exact p.window.injective.apart (Nat.le_trans hLow (by decide)) hSt.2 (.inl (Nat.le_trans hLow hSt.1))
    · exact p.window.injective.apart (Nat.le_trans hLow (by decide)) (Nat.le_trans hOw.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hOw hO)
    · exact p.window.injective.apart (Nat.le_trans hLow (by decide)) (Nat.le_trans hBw.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hBw hB)
    · exact p.window.injective.apart (Nat.le_trans hLow (by decide)) (Nat.le_trans hEw.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hEw hE)
  have hIn8 : field k stdin 8 64 = field m stdin 8 64 :=
    fr.load (by decide) (hRangeApart (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide))
  have hIn16 : field k stdin 16 64 = field m stdin 16 64 :=
    fr.load (by decide) (hRangeApart (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide))
  obtain ⟨buf, hBuf, hEq⟩ := hInput
  have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + buf.length := hBuf.extent
  have hUL : 0x417be8 ≤ Memory.userLimit := by decide
  refine ⟨buf, ⟨by change (field k stdin 16 64).toNat = (field k stdin 8 64).toNat + buf.length; rw [hIn8, hIn16]; exact hExt,
    fun hne => by change Readable k (field k stdin 8 64) buf.length; rw [hIn8]; exact fr.readable (hBuf.readable hne),
    fun i hi => by
      change memLoad k (field k stdin 8 64 + BitVec.ofNat 64 i) 8 = buf[i].toBitVec
      rw [hIn8]
      have hBufA : (FileKind.stdin.buffer stdin).toNat = 0x4177e8 := by unfold FileKind.buffer; decide
      have hCap : FileKind.stdin.capacity = 1024 := rfl
      have hByteBounds : 0x4177e8 ≤ (field m stdin 8 64 + BitVec.ofNat 64 i).toNat ∧
          (field m stdin 8 64 + BitVec.ofNat 64 i).toNat + 1 ≤ 0x417be8 := by
        rcases hInRep.readBounds with ⟨h8, h16⟩ | ⟨hLo, _, hHi⟩
        · rw [h8, h16] at hExt; omega
        · rw [hBufA] at hLo; rw [hBufA, hCap] at hHi
          have hEnd : (field m stdin 8 64).toNat + buf.length ≤ 0x417be8 := by omega
          have hA := toNat_add_ofNat (a := field m stdin 8 64) (n := buf.length) (by omega) hi
          rw [hA]; omega
      have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x4177e8 := by decide
      have hC00Lo : (0x417be8 : Nat) ≤ (0x417c00 : Ptr).toNat := by decide
      have hErrLo : (0x417be8 : Nat) ≤ (0x4180ac : Ptr).toNat := by decide
      have hByteEq : memLoad k (field m stdin 8 64 + BitVec.ofNat 64 i) 8 =
          memLoad m (field m stdin 8 64 + BitVec.ofNat 64 i) 8 :=
        fr.load (by omega) (hRangeApart (by omega)
          (.inr (by dsimp only; omega))
          (.inl (by dsimp only; omega))
          (.inl (by dsimp only; omega)))
      exact hByteEq.trans (hBuf.bytes i hi)⟩,
    by simpa only [Spec.Llama2c.pipeBytes, hSource] using hEq⟩

private theorem chatInput_of_stdoutWrites {l : Launch} {entry : KernelState} {m k : KernelData}
    {W : List Range} {phase}
    (p : ChatPersistent l entry m) (hInRep : FileRep m stdin .stdin)
    (hInput : ChatInputAt l { l.initial with external := m } phase)
    (fr : KeptBytes m k W)
    (hOut : ∀ w ∈ W, StdoutWriteRange w) :
    ChatInputAt l { l.initial with external := k } phase :=
  pipeInputWindow_of_stdoutWrites p hInRep hInput fr hOut

private theorem stdinWindow_of_stdoutWrites {l : Launch} {entry : KernelState} {m k : KernelData}
    {W : List Range}
    (p : ChatPersistent l entry m) (hInRep : FileRep m stdin .stdin)
    (hInput : StdinWindow l { l.initial with external := m })
    (fr : KeptBytes m k W)
    (hOut : ∀ w ∈ W, StdoutWriteRange w) :
    StdinWindow l { l.initial with external := k } := by
  obtain ⟨n, hn⟩ := hInput
  exact ⟨n, pipeInputWindow_of_stdoutWrites p hInRep hn fr hOut⟩

private theorem stdoutWriteRange_of_bufByte {args m} {rep : FileRep m stdout .stdout}
    (hNe : Putchar.pos ⟨args, m⟩ ≠ Putchar.last ⟨args, m⟩) :
    Within (field m stdout 40 64, 1) (0x417c00, 1032) := by
  rcases rep.writeBounds with ⟨_, hp, hl⟩ | ⟨h1, h2, h3, h4⟩
  · exact (hNe (hp.trans hl.symm)).elim
  · have hBufA : (FileKind.stdout.buffer stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
    have hCap : FileKind.stdout.capacity = 1024 := rfl
    rw [hBufA] at h1; rw [hBufA, hCap] at h4
    have hNeNat : (field m stdout 40 64).toNat ≠ (field m stdout 32 64).toNat :=
      fun he => hNe (BitVec.eq_of_toNat_eq he)
    unfold Within; dsimp only
    change (0x417c00 : Ptr).toNat ≤ _ ∧ _ ≤ (0x417c00 : Ptr).toNat + 1032
    have hC00 : (0x417c00 : Ptr).toNat = 0x417c00 := by decide
    omega

private theorem overflowEntry_of_tail {l entry H p c}
    (pP : ChatPersistent l entry p.mem)
    (stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem })
    (hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hPRet : p.Returnable)
    (tail : Putchar.Tail p c) :
    Overflow.Entry c := by
  have hLow := pP.window.low; have hHi := pP.window.high; have hSb := pP.layout.stackBase
  have hCRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := tail.stack.trans hPRsp
  have hW : Llama2c.Calls.Window c.mem c.rsp 32 8 :=
    tail.memory.symm ▸ hCRsp ▸ subWindow_lp pP.window (k := 3360) (b := 32) (a := 8) (by decide) (by decide)
  have hFile : FileAccess c.mem (Overflow.fp c) := by
    unfold Overflow.fp; rw [tail.file, tail.memory]
    exact pP.stdoutAccess stdioP.staticOut
  have hRoom : StackWords.Room 4 c := by
    refine ⟨fun i => ?_, fun i hi0 => ?_, fun i j hij => ?_⟩
    · have hi := i.isLt; exact hW.readAt (k := 8 * i.val) (by omega) (by omega)
    · have hi := i.isLt
      have hpos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      exact hW.writeAt (k := 8 * i.val) (by omega) (by omega)
    · have hi := i.isLt; have hj := j.isLt
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      exact hW.apartAt (k := 8 * i.val) (k' := 8 * j.val) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hSep : ∀ i : Overflow.Slot, Apart c.mem (StackWords.slot c i) 8 (Overflow.fp c) Musl.Stdio.fileBytes := by
    intro i
    unfold Overflow.fp; rw [tail.file, tail.memory]
    have hi := i.isLt
    have hSlotEq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
      unfold StackWords.slot; rw [hCRsp, bv_sub_sub_lp]
    have hSNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
      rw [hSlotEq]; exact pP.window.at_ (by omega)
    have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    exact pP.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
  have hRet : c.Returnable := by
    unfold Call.Returnable Call.ret
    rw [tail.stack, tail.memory]; exact hPRet
  exact ⟨hFile, hRoom, hSep, hRet⟩

private theorem overflowSetup_facts {l entry H p c phase}
    (pP : ChatPersistent l entry p.mem)
    (stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem })
    (inputP : ChatInputAt l { l.initial with external := p.mem } phase)
    (taskP : CallsTaskEntry p.mem l.tid)
    (hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (_hPRet : p.Returnable)
    (tail : Putchar.Tail p c) :
    let mS := Overflow.setup c
    ChatPersistent l entry mS ∧
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mS } ∧
    ChatInputAt l { l.initial with external := mS } phase ∧
    CallsTaskEntry mS l.tid ∧
    Loop.pipeSpent l mS = Loop.pipeSpent l p.mem ∧
    StdoutBytesKept entry (Alloc.sp (chatCaller entry)) p.mem mS ∧
    field mS stdout 72 64 = field p.mem stdout 72 64 ∧
    field mS stdout 144 32 = field p.mem stdout 144 32 ∧
    (Overflow.fresh c → field mS stdout 40 64 = 0x417c08 ∧ field mS stdout 32 64 = 0x417c08 + 1024) ∧
    (¬ Overflow.fresh c → field mS stdout 40 64 = field p.mem stdout 40 64 ∧
      field mS stdout 32 64 = field p.mem stdout 32 64) := by
  intro mS
  have hLow := pP.window.low; have hHi := pP.window.high; have hSb := pP.layout.stackBase
  have hCRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := tail.stack.trans hPRsp
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 :=
    chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact pP.window.at_ (by decide : 3352 ≤ 32712)
  have hSentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
    rw [hSpEq, bv_sub_add_lp _ 3352 1167 (by decide)]; exact pP.window.at_ (by decide : 2185 ≤ 32712)
  have hSlot1Eq : StackWords.slot c (1 : Overflow.Slot) = (mainBase entry + 968) - BitVec.ofNat 64 3368 := by
    unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_lp _ 3360 8
  have hSlot2Eq : StackWords.slot c (2 : Overflow.Slot) = (mainBase entry + 968) - BitVec.ofNat 64 3376 := by
    unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_lp _ 3360 16
  have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
    unfold Overflow.byteSlot; rw [hSlot2Eq]
    change (_ + BitVec.ofNat 64 7) = _; exact bv_sub_add_lp _ 3376 7 (by decide)
  have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
    unfold Overflow.childSlot StackWords.slot; rw [hCRsp]; exact bv_sub_sub_lp _ 3360 32
  have hSetupFr : KeptBytes p.mem mS (Overflow.setupWrites c) := tail.memory ▸ Overflow.setupFrame c
  have hFp : Overflow.fp c = stdout := tail.file
  have hSetupFacts : ∀ w ∈ Overflow.setupWrites c,
      ChatLocalWrite entry w ∧ StdoutWriteRange w ∧
      NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      (((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat) ∨
        Within w (stdout, Musl.Stdio.fileBytes)) := by
    intro w hw
    unfold Overflow.setupWrites Overflow.entryWrites Overflow.modeWrites at hw
    rw [hFp] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hOutBounds : (stdout + 136).toNat + 4 ≤ 0x419000 ∧ (stdout + 8).toNat + 16 ≤ 0x419000 ∧
        (stdout + 56).toNat + 8 ≤ 0x419000 ∧ (stdout + 32).toNat + 16 ≤ 0x419000 := by decide
    rcases hw with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
    · have sf := pP.belowChatSp_facts (w := (StackWords.slot c (1 : Overflow.Slot), 8)) (k := 3368)
        (by decide) (by decide) (by dsimp only; decide) hSlot1Eq
      have hN : (StackWords.slot c (1 : Overflow.Slot)).toNat = (mainBase entry + 968).toNat - 3368 := by
        rw [hSlot1Eq]; exact pP.window.at_ (by decide : 3368 ≤ 32712)
      exact ⟨sf.1, .inl sf.2.2.2, sf.2.1, sf.2.2.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · have sf := pP.belowChatSp_facts (w := (Overflow.byteSlot c, 1)) (k := 3369)
        (by decide) (by decide) (by dsimp only; decide) hByteEq
      have hN : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
        rw [hByteEq]; exact pP.window.at_ (by decide : 3369 ≤ 32712)
      exact ⟨sf.1, .inl sf.2.2.2, sf.2.1, sf.2.2.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · have sf := pP.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
        (by decide) (by decide) (by dsimp only; decide) hChildEq
      have hN : (Overflow.childSlot c).toNat = (mainBase entry + 968).toNat - 3392 := by
        rw [hChildEq]; exact pP.window.at_ (by decide : 3392 ≤ 32712)
      exact ⟨sf.1, .inl sf.2.2.2, sf.2.1, sf.2.2.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    all_goals
      exact ⟨.inr (.inr (.inl (by unfold Within; decide))), .inr (.inl (by unfold Within; decide)),
        by unfold NumDisjoint; decide, .inr (by dsimp only; omega), .inr (by unfold Within; decide)⟩
  have pS : ChatPersistent l entry mS :=
    pP.afterLocalWrites hSetupFr (fun w hw => (hSetupFacts w hw).1)
      (fun w hw => (hSetupFacts w hw).2.2.1) (fun w hw => (hSetupFacts w hw).2.2.2.1)
  have hSbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) p.mem mS :=
    StdoutBytesKept.of_bytes pP hSetupFr.bytes
      (fun w hw => by
        rcases (hSetupFacts w hw).2.2.2.2 with h1 | h2
        · exact .inl h1
        · exact .inr (.inl h2)) (by omega)
  have hInS : ChatInputAt l { l.initial with external := mS } phase :=
    chatInput_of_stdoutWrites pP stdioP.staticIn inputP hSetupFr (fun w hw => (hSetupFacts w hw).2.1)
  have hTaskS : CallsTaskEntry mS l.tid := taskEntry_of_kept_lp hSetupFr taskP
  have hStagedFr : KeptBytes p.mem (Overflow.staged c) (Overflow.entryWrites c) := tail.memory ▸ Overflow.stageFrame c
  have hStagedHigh : ∀ w ∈ Overflow.entryWrites c,
      0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw
    simp only [Overflow.entryWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (pP.belowChatSp_facts (w := (StackWords.slot c (1 : Overflow.Slot), 8)) (k := 3368) (by decide) (by decide) (by dsimp only; decide) hSlot1Eq).2.2.2
    · exact (pP.belowChatSp_facts (w := (Overflow.byteSlot c, 1)) (k := 3369) (by decide) (by decide) (by dsimp only; decide) hByteEq).2.2.2
  have hStagedRep : FileRep (Overflow.staged c) stdout .stdout := by
    have hOld := stdioP.staticOut
    apply hOld.words (hStagedFr.readable hOld.readable) (hStagedFr.writable hOld.writable)
      (hStagedFr.readable hOld.bufRead) (hStagedFr.writable hOld.bufWrite)
    intro off bits hMem
    have hFit := repWordsFit _ hMem
    have hA := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    have hOutE : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    apply hStagedFr.load (by rw [hA]; omega)
    intro w hw
    exact pP.apartFromStatic (by rw [hA]; omega) (hStagedHigh w hw)
  have hStagedLoad (off bits : Nat) (hlo : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field (Overflow.staged c) stdout off bits = field p.mem stdout off bits := by
    have hA := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    have hOutE : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    apply hStagedFr.load (by rw [hA]; omega)
    intro w hw
    exact pP.apartFromStatic (by rw [hA]; omega) (hStagedHigh w hw)
  have hSetupFields :
      FileRep mS stdout .stdout ∧
      Musl.Stdio.pending mS stdout = Musl.Stdio.pending p.mem stdout ∧
      field mS stdout 72 64 = field p.mem stdout 72 64 ∧
      field mS stdout 144 32 = field p.mem stdout 144 32 ∧
      (Overflow.fresh c → field mS stdout 40 64 = 0x417c08 ∧ field mS stdout 32 64 = 0x417c08 + 1024) ∧
      (¬ Overflow.fresh c → field mS stdout 40 64 = field p.mem stdout 40 64 ∧
        field mS stdout 32 64 = field p.mem stdout 32 64) := by
    by_cases hFr : Overflow.fresh c
    · have hEqMS : mS = Overflow.opened c := by simp [mS, Overflow.setup, hFr]
      rw [hEqMS]
      have hLinkFr : KeptBytes (Overflow.staged c) (Overflow.modeLink c) [(Overflow.childSlot c, 8)] :=
        KeptBytes.store _ _ _
      have hLinkHi : 0x419000 ≤ (Overflow.childSlot c).toNat ∧ (Overflow.childSlot c).toNat + 8 ≤ Memory.userLimit :=
        (pP.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392) (by decide) (by decide) (by dsimp only; decide) hChildEq).2.2.2
      have hLinkRep : FileRep (Overflow.modeLink c) stdout .stdout := by
        apply hStagedRep.words (hLinkFr.readable hStagedRep.readable) (hLinkFr.writable hStagedRep.writable)
          (hLinkFr.readable hStagedRep.bufRead) (hLinkFr.writable hStagedRep.bufWrite)
        intro off bits hMem
        have hFit := repWordsFit _ hMem
        have hA := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
        have hOutE : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
        apply hLinkFr.load (by rw [hA]; omega)
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact Apart.of_space' hStagedFr.space (pP.apartFromStatic (by rw [hA]; omega) hLinkHi)
      have hLinkAcc : FileAccess (Overflow.modeLink c) stdout :=
        WriteRequest.fileAccessOfSpace (pP.stdoutAccess stdioP.staticOut) (hStagedFr.trans hLinkFr).space
      have hEn := Towrite.enabledRep hLinkAcc hLinkRep
      have hPend0 : Musl.Stdio.pending p.mem stdout = 0 := by
        have hF0 : field p.mem stdout 32 64 = 0 := by unfold Overflow.fresh at hFr; rwa [hFp, tail.memory] at hFr
        rcases stdioP.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨h1, _, h3, _⟩
        · unfold Musl.Stdio.pending; rw [hb, hp0]; simp
        · have hBufA : (FileKind.stdout.buffer stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
          rw [hBufA] at h1; rw [hF0] at h3; change _ ≤ 0 at h3; omega
      have hLinkLoad (off bits : Nat) (hlo : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
          field (Overflow.modeLink c) stdout off bits = field p.mem stdout off bits := by
        have hA := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
        have hOutE : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
        have h1 : field (Overflow.modeLink c) stdout off bits = field (Overflow.staged c) stdout off bits := by
          apply hLinkFr.load (by rw [hA]; omega)
          intro w hw; obtain rfl := List.mem_singleton.mp hw
          exact Apart.of_space' hStagedFr.space (pP.apartFromStatic (by rw [hA]; omega) hLinkHi)
        exact h1.trans (hStagedLoad off bits hlo hhi)
      have hOpenEq : Overflow.opened c = Towrite.win (Overflow.modeLink c) stdout := by
        unfold Overflow.opened Overflow.marked Towrite.win; rw [hFp]
      have hWinFr := Towrite.frame (Overflow.modeLink c) stdout
      have hKeepOut (off bits : Nat) (hlo : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes)
          (hd136 : off + bits / 8 ≤ 136 ∨ 140 ≤ off)
          (hd8 : off + bits / 8 ≤ 8 ∨ 24 ≤ off)
          (hd56 : off + bits / 8 ≤ 56 ∨ 64 ≤ off)
          (hd32 : off + bits / 8 ≤ 32 ∨ 48 ≤ off) :
          field (Overflow.opened c) stdout off bits = field p.mem stdout off bits := by
        rw [hOpenEq]
        have h1 : field (Towrite.win (Overflow.modeLink c) stdout) stdout off bits =
            field (Overflow.modeLink c) stdout off bits := by
          apply hWinFr.load (hLinkAcc.readAt off _ hhi hlo).1
          intro w hw
          simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | (rfl | rfl | rfl)
          · exact hLinkAcc.apartAt off _ 136 4 hhi (by decide) hlo (by decide) hd136
          · exact hLinkAcc.apartAt off _ 8 16 hhi (by decide) hlo (by decide) hd8
          · exact hLinkAcc.apartAt off _ 56 8 hhi (by decide) hlo (by decide) hd56
          · exact hLinkAcc.apartAt off _ 32 16 hhi (by decide) hlo (by decide) hd32
        exact h1.trans (hLinkLoad off bits hlo hhi)
      have hWinReset : field (Overflow.opened c) stdout 40 64 = 0x417c08 ∧
          field (Overflow.opened c) stdout 32 64 = 0x417c08 + 1024 := by
        rw [hOpenEq]
        have hMkAcc := WriteRequest.fileAccessOfSpace hLinkAcc (Towrite.markFrame (Overflow.modeLink c) stdout).space
        have hMkRep := Towrite.markedRep hLinkAcc hLinkRep
        have hClear := KeptBytes.store (Towrite.markMode (Overflow.modeLink c) stdout) (stdout + 8) (0 : BitVec 128)
        have hReset := WriteRequest.resetWindow (WriteRequest.fileAccessOfSpace hMkAcc hClear.space)
          (field (Towrite.markMode (Overflow.modeLink c) stdout) stdout 88 64)
          (field (Towrite.markMode (Overflow.modeLink c) stdout) stdout 96 64 +
            field (Towrite.markMode (Overflow.modeLink c) stdout) stdout 88 64)
        have hBufEq : field (Towrite.markMode (Overflow.modeLink c) stdout) stdout 88 64 = 0x417c08 :=
          hMkRep.buf.trans (by unfold FileKind.buffer; decide)
        have hSzEq : field (Towrite.markMode (Overflow.modeLink c) stdout) stdout 96 64 = 1024 :=
          hMkRep.size.trans (by unfold FileKind.capacity; decide)
        refine ⟨hReset.pos.trans hBufEq, hReset.end_.trans (by rw [hBufEq, hSzEq]; bv_omega)⟩
      exact ⟨hOpenEq.symm ▸ hEn.1,
        (hOpenEq.symm ▸ hEn.2).trans hPend0.symm,
        hKeepOut 72 64 (by decide) (by decide) (.inl (by decide)) (.inr (by decide)) (.inr (by decide)) (.inr (by decide)),
        hKeepOut 144 32 (by decide) (by decide) (.inr (by decide)) (.inr (by decide)) (.inr (by decide)) (.inr (by decide)),
        fun _ => hWinReset, fun hNot => (hNot hFr).elim⟩
    · have hEqMS : mS = Overflow.staged c := by simp [mS, Overflow.setup, hFr]
      rw [hEqMS]
      have h40 := hStagedLoad 40 64 (by decide) (by decide)
      have h56 := hStagedLoad 56 64 (by decide) (by decide)
      have h32 := hStagedLoad 32 64 (by decide) (by decide)
      exact ⟨hStagedRep, by unfold Musl.Stdio.pending; rw [h40, h56],
        hStagedLoad 72 64 (by decide) (by decide),
        hStagedLoad 144 32 (by decide) (by decide),
        fun hYes => (hFr hYes).elim, fun _ => ⟨h40, h32⟩⟩
  obtain ⟨hRepS, hPendS, h72, h144, hFreshWin, hOldWin⟩ := hSetupFields
  have hSpentS : Loop.pipeSpent l mS = Loop.pipeSpent l p.mem := by
    obtain ⟨_, eq⟩ := hSetupFr.eq
    have hSink : mS.pipe? l.ports.sink = p.mem.pipe? l.ports.sink := by simp [KernelData.pipe?, eq]
    have hErrField (off : Nat) (ho : off = 40 ∨ off = 56) :
        field mS stderr off 64 = field p.mem stderr off 64 := by
      have hBound : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
      have hDisjOut : NumDisjoint (stderr + BitVec.ofNat 64 off, 8) (stdout, Musl.Stdio.fileBytes) := by
        rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide)
      apply hSetupFr.load (Nat.le_trans hBound (by decide))
      intro w hw
      rcases (hSetupFacts w hw).2.2.2.2 with hSt | hOw
      · exact pP.apartFromStatic hBound ⟨by omega, by omega⟩
      · exact pP.window.injective.apart (Nat.le_trans hBound (by decide)) (Nat.le_trans hOw.2 (by decide))
          (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hOw hDisjOut)
    have hErrPend : Musl.Stdio.pending mS stderr = Musl.Stdio.pending p.mem stderr := by
      unfold Musl.Stdio.pending; rw [hErrField 40 (.inl rfl), hErrField 56 (.inr rfl)]
    unfold Loop.pipeSpent pipeWritten stdoutPending stderrPending filePending
    simp only [Spec.Llama2c.pipeBytes, hSink]
    change _ + Musl.Stdio.pending mS stdout + Musl.Stdio.pending mS stderr =
      _ + Musl.Stdio.pending p.mem stdout + Musl.Stdio.pending p.mem stderr
    rw [hPendS, hErrPend]
  have hStdioS : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mS } := by
    obtain ⟨_, eq⟩ := hSetupFr.eq
    have hBudgetS : Loop.pipeSpent l mS ≤ Spec.Llama2c.outMax := by
      rw [hSpentS]; exact stdioP.budget
    exact stdioInv_of_stdout_update stdioP pP (by rw [eq]; rfl) (pipeFrame_of_kept hSetupFr stdioP.pipes)
      hRepS (stdinWindow_of_stdoutWrites pP stdioP.staticIn stdioP.input hSetupFr (fun w hw => (hSetupFacts w hw).2.1))
      hBudgetS (fun w hw => (hSetupFacts w hw).2.1) hSetupFr.bytes
  exact ⟨pS, hStdioS, hInS, hTaskS, hSpentS, hSbk, h72, h144, hFreshWin, hOldWin⟩

/-- Shared apartness lemma: any stack range `[a, a+n)` at or above `base - 3376`
    (covering `slot c 0`, `slot c 1`, and `byteSlot c`) is disjoint from
    `WriteRequest.footprint w` for a `stdout` writer call `w` with `w.rsp = base - d` (`d ≥ 3392`). -/
private theorem apart_writeRequest_footprint {l entry} {m : KernelData} {w : Call}
    (pM : ChatPersistent l entry m)
    (hInj : AllInjective m)
    (hSpaceW : Memory.space w.mem = Memory.space m)
    (hFile : word w.args 7 = stdout)
    (hFs : word w.args 53 = 0x418078)
    (hSelfW : memLoad w.mem 0x418078 64 = 0x418078)
    {d : Nat} (hd1 : 3392 ≤ d) (hd2 : d + 144 ≤ 32712)
    (hWRsp : w.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    {a : Ptr} {n : Nat}
    (hALo : (mainBase entry + 968).toNat - 3376 ≤ a.toNat)
    (hAHi : a.toNat + n ≤ Memory.userLimit) :
    ∀ r ∈ WriteRequest.footprint w, Apart m a n r.1 r.2 := by
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  intro r hr
  unfold WriteRequest.footprint at hr
  rcases List.mem_append.mp hr with hLeft | hFileW
  · rcases List.mem_append.mp hLeft with hSpills | hLink
    · unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hSpills
      simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hSpills
      obtain ⟨⟨k, _⟩, hk, rfl⟩ := hSpills
      have hkb : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
      have hklt := k.isLt
      have hKEq : StackWords.slot w k = (mainBase entry + 968) - BitVec.ofNat 64 (d + 8 * k.val) := by
        unfold StackWords.slot; rw [hWRsp, bv_sub_sub_lp]
      have hKNat : (StackWords.slot w k).toNat = (mainBase entry + 968).toNat - (d + 8 * k.val) := by
        rw [hKEq]; exact pM.window.at_ (by omega)
      exact hInj.apart hAHi (by dsimp only; omega) (.inr (by dsimp only; omega))
    · unfold WriteRequest.errnoRanges at hLink
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hLink
      have hLinkEq : WriteRequest.linkSlot w = (mainBase entry + 968) - BitVec.ofNat 64 (d + 112) := by
        unfold WriteRequest.linkSlot; rw [hWRsp]
        change (_ - BitVec.ofNat 64 104) - BitVec.ofNat 64 8 = _
        rw [bv_sub_sub_lp, bv_sub_sub_lp]
      rcases hLink with rfl | rfl | rfl | rfl
      · have hN : (WriteRequest.linkSlot w).toNat = (mainBase entry + 968).toNat - (d + 112) := by
          rw [hLinkEq]; exact pM.window.at_ (by omega)
        exact hInj.apart hAHi (by dsimp only; omega) (.inr (by dsimp only; omega))
      · have hEq : WriteRequest.linkSlot w - 16 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 128) := by
          rw [hLinkEq]; change _ - BitVec.ofNat 64 16 = _; rw [bv_sub_sub_lp]
        have hN : (WriteRequest.linkSlot w - 16).toNat = (mainBase entry + 968).toNat - (d + 128) := by
          rw [hEq]; exact pM.window.at_ (by omega)
        exact hInj.apart hAHi (by dsimp only; omega) (.inr (by dsimp only; omega))
      · have hEq : WriteRequest.linkSlot w - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 144) := by
          rw [hLinkEq]; change _ - BitVec.ofNat 64 32 = _; rw [bv_sub_sub_lp]
        have hN : (WriteRequest.linkSlot w - 32).toNat = (mainBase entry + 968).toNat - (d + 144) := by
          rw [hEq]; exact pM.window.at_ (by omega)
        exact hInj.apart hAHi (by dsimp only; omega) (.inr (by dsimp only; omega))
      · have hInjW : AllInjective w.mem := fun x y hx hy hne cell h1 h2 =>
          hInj x y hx hy hne cell (by simpa [Memory.location, hSpaceW] using h1)
            (by simpa [Memory.location, hSpaceW] using h2)
        have hSelfPrep : memLoad (WriteRequest.prepared w) 0x418078 64 = 0x418078 := by
          have hEq1 : memLoad (WriteRequest.prepared w) 0x418078 64 = memLoad w.mem 0x418078 64 := by
            apply (WriteRequest.frame w).load_disj hInjW (by decide)
            intro u hu
            unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hu
            simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
            obtain ⟨⟨k, _⟩, hk, rfl⟩ := hu
            have hkb : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
            have hklt := k.isLt
            have hKEq : StackWords.slot w k = (mainBase entry + 968) - BitVec.ofNat 64 (d + 8 * k.val) := by
              unfold StackWords.slot; rw [hWRsp, bv_sub_sub_lp]
            have hKNat : (StackWords.slot w k).toNat = (mainBase entry + 968).toNat - (d + 8 * k.val) := by
              rw [hKEq]; exact pM.window.at_ (by omega)
            have hTpHi : (0x418078 : Ptr).toNat + 8 ≤ 0x419000 := by decide
            exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
          exact hEq1.trans hSelfW
        have hErrEq : Musl.errnoSlot (WriteRequest.prepared w) (word w.args 53) = 0x4180ac := by
          unfold Musl.errnoSlot; rw [hFs, hSelfPrep]; decide
        rw [hErrEq]
        have hErrHi : (0x4180ac : Ptr).toNat + 4 ≤ 0x419000 := by decide
        exact hInj.apart hAHi (by decide) (.inr (by dsimp only; omega))
  · obtain rfl := List.mem_singleton.mp hFileW
    unfold WriteRequest.file
    rw [hFile]
    have hOutHi : stdout.toNat + 232 ≤ 0x419000 := by decide
    exact hInj.apart hAHi (by decide) (.inr (by dsimp only; omega))

private theorem apart_stdoutWrite_writes {l entry} {m : KernelData} {inner : Call}
    (pM : ChatPersistent l entry m)
    (hInj : AllInjective m)
    (hFile : word inner.args 7 = stdout)
    (hInnerRsp : inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3392)
    {a : Ptr} {n : Nat}
    (hALo : (mainBase entry + 968).toNat - 3376 ≤ a.toNat)
    (hAHi : a.toNat + n ≤ Memory.userLimit) :
    ∀ r ∈ StdoutWrite.writes inner, Apart m a n r.1 r.2 := by
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  intro r hr
  unfold StdoutWrite.writes at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [hFile]; have : (stdout + 72).toNat + 8 ≤ 0x419000 := by decide
    exact hInj.apart hAHi (by decide) (.inr (by dsimp only; omega))
  · have hSp16 : (inner.rsp - 16).toNat = (mainBase entry + 968).toNat - 3408 := by
      rw [hInnerRsp]; change (_ - BitVec.ofNat 64 16).toNat = _
      rw [bv_sub_sub_lp]; exact pM.window.at_ (by decide : 3408 ≤ 32712)
    exact hInj.apart hAHi (by dsimp only; omega) (.inr (by dsimp only; omega))
  · rw [hFile]; have : (stdout + 144).toNat + 4 ≤ 0x419000 := by decide
    exact hInj.apart hAHi (by decide) (.inr (by dsimp only; omega))
  · have hSp32 : (inner.rsp - 32).toNat = (mainBase entry + 968).toNat - 3424 := by
      rw [hInnerRsp]; change (_ - BitVec.ofNat 64 32).toNat = _
      rw [bv_sub_sub_lp]; exact pM.window.at_ (by decide : 3424 ≤ 32712)
    exact hInj.apart hAHi (by dsimp only; omega) (.inr (by dsimp only; omega))

private theorem pipeWrite_task_space_fs {l : Launch} {c : Call} {sp : AddressSpace}
    {mid : Output Value KernelData Reg.count} {rs : List (KernelState × Decision)}
    (hTask : CallsTaskEntry c.mem l.tid)
    (hPW : PipeWrite.pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ mid rs) :
    CallsTaskEntry mid.store l.tid ∧
    mid.store.currentSpace? = c.mem.currentSpace? ∧
    mid.store.fileSystem = c.mem.fileSystem := by
  obtain ⟨before, answers, raw, k, resumed, v, mid0, _, wp, _, _, elW, _⟩ := hPW
  obtain ⟨prW, hEW, hPW0⟩ := wp.entered
  have tPrep := taskEntry_of_kept_lp (WriteRequest.frame c) hTask
  have tPrW := taskEntry_afterTimers_lp hEW tPrep
  have hCurK := wp.effect.memory.1.trans wp.current
  have hAlBef : TaskAlone before.external l.tid := by
    obtain ⟨tk, _, _, _, _, hEq⟩ := hPW0
    intro u' tk' hu'
    rw [hEq] at hu'
    by_cases he : u' = l.tid
    · exact he
    · rw [task?_setTask, ite_eq_right (Ne.symm he)] at hu'; exact tPrW.alone u' tk' hu'
  have hAlK : TaskAlone k l.tid := by
    intro u' tk' hu'
    change k.tasks.get? u' = some tk' at hu'
    rw [wp.effect.memory.2.1] at hu'
    exact hAlBef u' tk' hu'
  have tRes : CallsTaskEntry resumed l.tid := by
    obtain ⟨tk, _, _, _, _, hEq⟩ := wp.phase
    refine ⟨wp.phase.current.trans hCurK, fun u' tk' hu' => ?_⟩
    rw [hEq] at hu'
    by_cases he : u' = l.tid
    · exact he
    · rw [task?_setTask, ite_eq_right (Ne.symm he)] at hu'; exact hAlK u' tk' hu'
  have tMid0 : CallsTaskEntry mid0.store l.tid :=
    taskEntry_of_kept_lp wp.returned.frame tRes
  obtain ⟨_, eqP⟩ := (WriteRequest.frame c).eq
  obtain ⟨_, eqR⟩ := wp.returned.frame.eq
  have sMid0 : mid0.store.currentSpace? = c.mem.currentSpace? := by
    rw [eqR]
    exact ((wp.phase.memory hCurK).1.trans
      (wp.effect.memory.2.2.2.2.2.2.trans ((hPW0.memory (hPW0.current.symm.trans wp.current)).1.trans
        (hEW.memory.1.trans (by rw [eqP]; rfl)))))
  have fMid0 : mid0.store.fileSystem = c.mem.fileSystem := by
    rw [eqR]
    obtain ⟨_, _, _, _, _, eqPh2⟩ := wp.phase
    obtain ⟨_, _, _, _, _, eqPh1⟩ := hPW0
    have hEffFs : k.fileSystem = before.external.fileSystem := by
      cases wp.effect <;> rfl
    rw [eqPh2]
    exact hEffFs.trans (by rw [eqPh1]; exact (fileSystem_afterTimers hEW).trans (by rw [eqP]))
  exact ⟨taskEntry_afterTimers_lp elW tMid0, elW.memory.1.trans sMid0, (fileSystem_afterTimers elW).trans fMid0⟩

/-- Shared Case 3 (`__stdout_write`) builder, used for both line-buffered and
    full-buffer slow paths when `stdout.write = __stdout_write`. -/
private theorem firstPutchar_branch {l ds H0 exit fault tokens H v m p phase epoch user}
    (cut : CutState l .chat ds H0) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (state : Loop.PipeState l ((chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens) 512 v m)
    (mem : Loop.PipeMemoryAt l ((chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens)
      m H phase epoch user)
    (pM : ChatPersistent l (atPrefix l ds) m) (hsM : MainHeapState l (atPrefix l ds) m H)
    (args : Newline.Args .trailing v m p)
    (pP : ChatPersistent l (atPrefix l ds) p.mem)
    (stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem })
    (inputP : ChatInputAt l { l.initial with external := p.mem } phase)
    (taskP : CallsTaskEntry p.mem l.tid) (hTimP : VisitTimers epoch p.mem)
    (hSpentP : Loop.pipeSpent l p.mem = Loop.pipeSpent l m)
    (hSbkPush : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) m p.mem)
    (hSpPush : p.mem.currentSpace? = m.currentSpace?) (hFsPush : p.mem.fileSystem = m.fileSystem)
    (hPRsp : p.rsp = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3360)
    (hPFs : word p.args 53 = 0x418078)
    (hFinalCap : Loop.pipeSpent l p.mem + 1 ≤ Spec.Llama2c.outMax)
    (hSlow : Putchar.line p ∨ Putchar.pos p = Putchar.last p)
    (hFlush : ∀ c, Putchar.Tail p c → Overflow.flush c)
    (hFirstCb : field p.mem stdout 72 64 = Img.link "__stdout_write") :
    ∃ S : CallsSpec true, ∃ key : S.Ctx, ∃ limit n : Nat,
      CallsBudgetAt Img.image "putchar" S limit n ∧ S.size key ≤ limit ∧ n ≤ 157 ∧ S.pre key p.args p.mem ∧
      (∀ o rs, S.post key o rs → Public.LastPrinted (chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault) tokens H p m o rs) ∧
      (∀ tid u rs, ¬ S.exit key tid u rs) ∧ (∀ K tid u rs, ¬ S.fault K key tid u rs) := by
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller (atPrefix l ds)) = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3352 :=
    chatCaller_sp_eq (atPrefix l ds)
  have hSpNat : (Alloc.sp (chatCaller (atPrefix l ds))).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3352 := by
    rw [hSpEq]; exact pM.window.at_ (by decide : 3352 ≤ 32712)
  obtain ⟨sp, hSpSome, _⟩ := pP.sys.space
  refine ⟨FirstPutchar.spec, ⟨p, l, sp, epoch⟩, 0, 157, FirstPutchar.budget 0, Nat.le_refl _, Nat.le_refl _,
    ⟨⟨rfl, rfl⟩, ?_⟩, ?_, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
  · refine ⟨⟨pP.stdoutAccess stdioP.staticOut, stdioP.staticOut, hSlow⟩, hTimP, fun c tail => ?_⟩
    have hEnt := overflowEntry_of_tail pP stdioP hPRsp args.canReturn tail
    obtain ⟨pS, stdioS, _, taskS, spentS, _, h72S, _, _, _⟩ :=
      overflowSetup_facts pP stdioP inputP taskP hPRsp args.canReturn tail
    have hChildEq : Overflow.childSlot c = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_lp _ 3360 32
    have hByteEq : Overflow.byteSlot c = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3369 := by
      unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
      change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
      rw [bv_sub_sub_lp, bv_sub_add_lp _ 3376 7 (by decide)]
    have hInnerPack : ∀ w inner, Overflow.Live c w → Overflow.WriterChild c w (Overflow.setup c) inner →
        ChatPersistent l (atPrefix l ds) inner.mem ∧
        PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } ∧
        CallsTaskEntry inner.mem l.tid ∧
        Loop.pipeSpent l inner.mem = Loop.pipeSpent l p.mem ∧
        inner.mem.currentSpace? = some sp ∧
        word inner.args 53 = 0x418078 ∧
        KeptBytes (Overflow.setup c) inner.mem [(Overflow.childSlot c, 8)] := by
      intro w inner live child
      have hLinkFr : KeptBytes (Overflow.setup c) inner.mem [(Overflow.childSlot c, 8)] :=
        child.memory ▸ KeptBytes.store _ _ Overflow.writePC
      have hChildF := pS.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
        (by decide) (by decide) (by dsimp only; decide) hChildEq
      have pInner := pS.afterLocalWrites hLinkFr
        (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.1)
        (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.1)
        (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.1)
      have hLinkHi : ∀ r ∈ ([(Overflow.childSlot c, 8)] : List Range),
          0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
        fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.2
      have hKsI : { ({ l.initial with external := Overflow.setup c }) with external := inner.mem } =
          { l.initial with external := inner.mem } := rfl
      have stdioInner := hKsI ▸ Prompt.stackWindow (s := { l.initial with external := Overflow.setup c }) stdioS hLinkFr
        (pS.stackApart hLinkHi)
        (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
      have hSpInner : inner.mem.currentSpace? = some sp := by
        obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
        obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]; exact hSpSome
      have hInnerFs : word inner.args 53 = 0x418078 :=
        (congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans (live.ctrl.trans tail.saved.2.2.2.2.2.2))).trans hPFs
      exact ⟨pInner, stdioInner, taskEntry_of_kept_lp hLinkFr taskS,
        (pipeSpent_eq_of_highWrites_lp pS.window.injective hLinkFr hLinkHi).trans spentS,
        hSpInner, hInnerFs, hLinkFr⟩
    have hApartAux : ∀ w inner, Overflow.Live c w → Overflow.WriterChild c w (Overflow.setup c) inner →
        ∀ probeBefore mI deep, FirstProbe.Probed (FirstProbe.Context.atCall ⟨p, l, sp, epoch⟩ inner) probeBefore mI →
        StdoutWrite.Child inner Syscalls.Errno.ENOTTY.result mI deep →
        ∀ a n, (mainBase (atPrefix l ds) + 968).toNat - 3376 ≤ a.toNat → a.toNat + n ≤ Memory.userLimit →
        ∀ r ∈ StdoutWrite.writes inner ++ WriteRequest.footprint deep, Apart inner.mem a n r.1 r.2 := by
      intro w inner live child probeBefore mI deep io sub a n hALo hAHi r hr
      obtain ⟨pInner, _, _, _, _, hInnerFs, hLinkFr⟩ := hInnerPack w inner live child
      have hPref : FirstProbe.Prefix inner deep := io.prefix sub
      have hInnerRsp : inner.rsp = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3392 := child.stack.trans hChildEq
      have hDeepRsp : deep.rsp = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3424 := by
        rw [sub.stack, hInnerRsp]; change _ - BitVec.ofNat 64 32 = _; exact bv_sub_sub_lp _ 3392 32
      have hDeepFs : word deep.args 53 = 0x418078 :=
        (congrArg Prod.fst sub.abi.2.2.2.2.2.2).trans hInnerFs
      have hSelfDeep : memLoad deep.mem 0x418078 64 = 0x418078 := by
        have hInnerFile : word inner.args 7 = stdout := child.file.trans tail.file
        have hEq2 : memLoad deep.mem 0x418078 64 = memLoad inner.mem 0x418078 64 := by
          apply hPref.load 0x418078 64 (by decide)
          intro u hu
          unfold StdoutWrite.writes at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          have hTpHi : (0x418078 : Ptr).toNat + 8 ≤ 0x419000 := by decide
          rcases hu with rfl | rfl | rfl | rfl
          · rw [hInnerFile]; exact pInner.window.injective.apart (by decide) (by decide) (.inr (by decide))
          · have hSp16 : (inner.rsp - 16).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3408 := by
              rw [hInnerRsp]; change (_ - BitVec.ofNat 64 16).toNat = _; rw [bv_sub_sub_lp]
              exact pInner.window.at_ (by decide : 3408 ≤ 32712)
            exact pInner.window.injective.apart (by decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
          · rw [hInnerFile]; exact pInner.window.injective.apart (by decide) (by decide) (.inr (by decide))
          · have hSp32 : (inner.rsp - 32).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3424 := by
              rw [hInnerRsp]; change (_ - BitVec.ofNat 64 32).toNat = _; rw [bv_sub_sub_lp]
              exact pInner.window.at_ (by decide : 3424 ≤ 32712)
            exact pInner.window.injective.apart (by decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
        exact hEq2.trans pInner.errno.2.1
      rcases List.mem_append.mp hr with hSw | hFpR
      · exact apart_stdoutWrite_writes pInner pInner.window.injective (child.file.trans tail.file) hInnerRsp hALo hAHi r hSw
      · exact apart_writeRequest_footprint pInner pInner.window.injective hPref.space
          (sub.file.trans (child.file.trans tail.file)) hDeepFs hSelfDeep (d := 3424) (by decide) (by decide)
          hDeepRsp hALo hAHi r hFpR
    refine {
      entry := hEnt
      allowed := by unfold Overflow.fp; rw [tail.file, tail.memory]; exact Fwritex.outputAllowed stdioP.staticOut (.inl rfl)
      send := hFlush c tail
      target := by unfold Overflow.fp; rw [tail.file]; exact h72S.trans hFirstCb
      callback := fun w inner live child => by
        obtain ⟨pInner, stdioInner, taskInner, hSpentI, hSpInner, hInnerFs, hLinkFr⟩ := hInnerPack w inner live child
        have hInnerRet : inner.Returnable := by
          have hGuard := child.guard ((Overflow.setupFrame c).writable (hEnt.room.write 4 (by decide)))
          refine ⟨?_, by rw [hGuard]; decide⟩
          rw [child.stack, hChildEq]
          exact pInner.window.readAt (k := 3392) (n := 8) (by decide) (by decide)
        have hByteNat : (Overflow.byteSlot c).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3369 := by
          rw [hByteEq]; exact pInner.window.at_ (by decide : 3369 ≤ 32712)
        have hInnerRspNat : inner.rsp.toNat = (mainBase (atPrefix l ds) + 968).toNat - 3392 := by
          rw [child.stack, hChildEq]; exact pInner.window.at_ (by decide : 3392 ≤ 32712)
        have hSrcRead : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
          rw [child.source, child.count, hByteEq]
          exact pInner.window.readAt (k := 3369) (n := 1) (by decide) (by decide)
        have hSrcUser : (word inner.args 6).toNat + (word inner.args 2).toNat ≤ AddressSpace.userAddressLimit := by
          rw [child.source, child.count, hByteNat]
          have hTop := pInner.top
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          omega
        have hRoom0 := pInner.firstProbeRoom stdioInner taskInner.current hSpInner
          (child.file.trans tail.file) hInnerFs (d := 3392) (by decide) (by decide)
          (child.stack.trans hChildEq) hInnerRet hSrcRead hSrcUser
          (.inr (by rw [child.source, hByteNat, hInnerRspNat]; omega))
          (by rw [child.count]; decide)
          (by rw [child.count, hSpentI]; exact hFinalCap)
        exact firstProbeRoom_withEpoch hRoom0 (hTimP.afterWrites ((tail.memory ▸ Overflow.setupFrame c).trans hLinkFr))
      saved := fun w inner live child probeBefore mI deep io sub i hi => by
        have hSlotEq : StackWords.slot c i = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
          unfold StackWords.slot; rw [tail.stack, hPRsp, bv_sub_sub_lp]
        have hSlotNat : (StackWords.slot c i).toNat = (mainBase (atPrefix l ds) + 968).toNat - (3360 + 8 * i.val) := by
          rw [hSlotEq]; exact pS.window.at_ (by omega)
        exact hApartAux w inner live child probeBefore mI deep io sub (StackWords.slot c i) 8 (by omega) (by omega)
      byte := fun w inner live child probeBefore mI deep io sub => by
        have hByteNat : (Overflow.byteSlot c).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3369 := by
          rw [hByteEq]; exact pS.window.at_ (by decide : 3369 ≤ 32712)
        exact hApartAux w inner live child probeBefore mI deep io sub (Overflow.byteSlot c) 1 (by omega) (by omega)
    }
  · intro o rs hPost
    have hHist : Public.history.holds rs := FirstPutchar.history hPost
    obtain ⟨hAbi, hDfO, c, w, inner, mid, _, _, _, _, tail, live, child, hFP, _, _, _, hEl, hTimO⟩ := hPost
    have hFP' : FirstProbe.spec.post ⟨inner, l, sp, epoch⟩ mid rs := hFP
    obtain ⟨pS, stdioS, inputS, taskS, spentS, sbkS, _, _, _, _⟩ :=
      overflowSetup_facts pP stdioP inputP taskP hPRsp args.canReturn tail
    have hChildEq : Overflow.childSlot c = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_lp _ 3360 32
    have hByteEq : Overflow.byteSlot c = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3369 := by
      unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
      change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
      rw [bv_sub_sub_lp, bv_sub_add_lp _ 3376 7 (by decide)]
    have hLinkFr : KeptBytes (Overflow.setup c) inner.mem [(Overflow.childSlot c, 8)] :=
      child.memory ▸ KeptBytes.store _ _ Overflow.writePC
    have hChildF := pS.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
      (by decide) (by decide) (by dsimp only; decide) hChildEq
    have pInner := pS.afterLocalWrites hLinkFr
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.1)
    have hLinkHi : ∀ r ∈ ([(Overflow.childSlot c, 8)] : List Range),
        0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
      fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.2
    have hKsI : { ({ l.initial with external := Overflow.setup c }) with external := inner.mem } =
        { l.initial with external := inner.mem } := rfl
    have stdioInner := hKsI ▸ Prompt.stackWindow (s := { l.initial with external := Overflow.setup c }) stdioS hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have inputInner := hKsI ▸ Prompt.inputAfterStack (s := { l.initial with external := Overflow.setup c }) inputS stdioS.staticIn hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have taskInner := taskEntry_of_kept_lp hLinkFr taskS
    have hInnerFs : word inner.args 53 = 0x418078 :=
      (congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans (live.ctrl.trans tail.saved.2.2.2.2.2.2))).trans hPFs
    have hByteNat : (Overflow.byteSlot c).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3369 := by
      rw [hByteEq]; exact pInner.window.at_ (by decide : 3369 ≤ 32712)
    have hInnerRspNat : inner.rsp.toNat = (mainBase (atPrefix l ds) + 968).toNat - 3392 := by
      rw [child.stack, hChildEq]; exact pInner.window.at_ (by decide : 3392 ≤ 32712)
    have hSrcRead : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
      rw [child.source, child.count, hByteEq]
      exact pInner.window.readAt (k := 3369) (n := 1) (by decide) (by decide)
    have hInnerFile : word inner.args 7 = stdout := child.file.trans tail.file
    have hPendLe : Musl.Stdio.pending inner.mem stdout ≤ 1024 := by
      have hSO : FileRep inner.mem stdout .stdout := stdioInner.staticOut
      rcases hSO.writeBounds with ⟨hb, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · unfold Musl.Stdio.pending; rw [hb, hp0]; simp
      · unfold Musl.Stdio.pending; have : FileKind.stdout.capacity = 1024 := rfl; omega
    have hBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
      have b := WriteRequest.bufferedCount (c := inner) (hInnerFile.symm ▸ stdioInner.staticOut)
      unfold WriteRequest.file at b; rwa [hInnerFile] at b
    have hByteCnt : WriteRequest.byteCount inner = Musl.Stdio.pending inner.mem stdout + 1 := by
      unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt, child.count]; rfl
    have hSpentI : Loop.pipeSpent l inner.mem = Loop.pipeSpent l p.mem :=
      (pipeSpent_eq_of_highWrites_lp pS.window.injective hLinkFr hLinkHi).trans spentS
    have hInnerScratch : ∀ before mI, FirstProbe.Probed ⟨inner, l, sp, epoch⟩ before mI →
        ∀ deep, StdoutWrite.Child inner Syscalls.Errno.ENOTTY.result mI deep →
          WriteRequest.Scratch deep := by
      intro before mI io deep sub
      have hSentNat : (Alloc.sp (chatCaller (atPrefix l ds)) + 1167).toNat =
          (mainBase (atPrefix l ds) + 968).toNat - 2185 := by
        change (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 1167).toNat = _
        rw [hSpEq, bv_sub_add_lp _ 3352 1167 (by decide)]; exact pInner.window.at_ (by decide : 2185 ≤ 32712)
      obtain ⟨prior, hE1, hP1⟩ := io.entered
      have pInst : ChatPersistent l (atPrefix l ds) (StdoutWrite.installed inner) := by
        apply pInner.afterLocalWrites (StdoutWrite.installedFrame inner)
        · intro r hr; obtain rfl := List.mem_singleton.mp hr; rw [hInnerFile]
          exact .inr (.inr (.inl (by unfold Within; decide)))
        · intro r hr; obtain rfl := List.mem_singleton.mp hr; rw [hInnerFile]; unfold NumDisjoint; decide
        · intro r hr; obtain rfl := List.mem_singleton.mp hr; rw [hInnerFile]
          have : (stdout + 72).toNat + 8 ≤ 0x419000 := by decide
          exact .inr (by dsimp only; omega)
      have pMI := ((pInst.afterTimers hE1).afterPhaseChanged hP1 (hP1.current.symm.trans io.current)).afterPhaseChanged io.resumed io.current
      have hSp32 : inner.rsp - 32 = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3424 := by
        rw [child.stack, hChildEq]; change _ - BitVec.ofNat 64 32 = _; exact bv_sub_sub_lp _ 3392 32
      have spF := pMI.belowChatSp_facts (w := (inner.rsp - 32, 8)) (k := 3424)
        (by decide) (by decide) (by dsimp only; decide) hSp32
      have pDeep : ChatPersistent l (atPrefix l ds) deep.mem := by
        rw [sub.memory]
        apply pMI.afterLocalWrites (StdoutWrite.childFrame inner Syscalls.Errno.ENOTTY.result mI)
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [hInnerFile]; exact .inr (.inr (.inl (by unfold Within; decide)))
          · exact spF.1
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [hInnerFile]; unfold NumDisjoint; decide
          · exact spF.2.1
        · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · rw [hInnerFile]; have : (stdout + 144).toNat + 4 ≤ 0x419000 := by decide
            exact .inr (by dsimp only; omega)
          · exact spF.2.2.1
      exact pDeep.writerScratch ((congrArg Prod.fst sub.abi.2.2.2.2.2.2).trans hInnerFs)
        (d := 3424) (by decide) (by decide) (sub.stack.trans hSp32)
    obtain ⟨pMid, stdioMid, inputMid, spentMid, _, _, sbkMid⟩ :=
      stdoutFirstProbe_state (a := ⟨inner, l, sp, epoch⟩) pInner stdioInner inputInner
        hInnerFile hInnerFs
        (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq)
        hSrcRead (.inr (by rw [child.source, hByteNat, hInnerRspNat]; omega))
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; rw [child.count, hSpentI]; exact hFinalCap)
        hInnerScratch hFP'
    have hMidMeta : CallsTaskEntry mid.store l.tid ∧
        mid.store.currentSpace? = inner.mem.currentSpace? ∧
        mid.store.fileSystem = inner.mem.fileSystem := by
      obtain ⟨_, _, _, mI, deep, mid0, _, _, _, _, io, sub, wPost, _, lastExp, _, _⟩ := hFP'
      obtain ⟨prior, hE1, hP1⟩ := io.entered
      have t1 := taskEntry_of_kept_lp (StdoutWrite.installedFrame inner) taskInner
      have t2 := taskEntry_afterTimers_lp hE1 t1
      have hPh := hP1.trans io.resumed
      have tMI : CallsTaskEntry mI l.tid := by
        refine ⟨io.resumed.current.trans io.current, fun u' tk' hu' => ?_⟩
        obtain ⟨_, _, _, _, _, hEq0⟩ := hP1
        obtain ⟨_, _, _, _, _, hEq1⟩ := io.resumed
        rw [hEq1] at hu'
        by_cases he : u' = l.tid
        · exact he
        · rw [task?_setTask, ite_eq_right (Ne.symm he)] at hu'
          rw [hEq0] at hu'
          rw [task?_setTask, ite_eq_right (Ne.symm he)] at hu'
          exact t2.alone u' tk' hu'
      have tDeep := taskEntry_of_kept_lp (sub.memory ▸ StdoutWrite.childFrame inner Syscalls.Errno.ENOTTY.result _) tMI
      obtain ⟨tMid0, sMid0, fMid0⟩ := pipeWrite_task_space_fs tDeep wPost
      have sDeep : deep.mem.currentSpace? = inner.mem.currentSpace? := by
        obtain ⟨_, eq1⟩ := (StdoutWrite.installedFrame inner).eq
        obtain ⟨_, eq2⟩ := (StdoutWrite.childFrame inner Syscalls.Errno.ENOTTY.result _).eq
        rw [sub.memory, eq2]
        exact ((hPh.memory (hP1.current.symm.trans io.current)).1.trans (hE1.memory.1.trans (by rw [eq1]; rfl)))
      have fDeep : deep.mem.fileSystem = inner.mem.fileSystem := by
        obtain ⟨_, eq1⟩ := (StdoutWrite.installedFrame inner).eq
        obtain ⟨_, eq2⟩ := (StdoutWrite.childFrame inner Syscalls.Errno.ENOTTY.result _).eq
        rw [sub.memory, eq2]
        obtain ⟨_, _, _, _, _, eqB⟩ := io.resumed
        obtain ⟨_, _, _, _, _, eqA⟩ := hP1
        rw [eqB, eqA]; exact (fileSystem_afterTimers hE1).trans (by rw [eq1])
      exact ⟨taskEntry_afterTimers_lp lastExp tMid0,
        lastExp.memory.1.trans (sMid0.trans sDeep),
        (fileSystem_afterTimers lastExp).trans (fMid0.trans fDeep)⟩
    have hSpI : inner.mem.currentSpace? = m.currentSpace? := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]; exact hSpPush
    have hFsI : inner.mem.fileSystem = m.fileSystem := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]; exact hFsPush
    have hSbkLink : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) (Overflow.setup c) inner.mem :=
      StdoutBytesKept.of_bytes pS hLinkFr.bytes
        (fun r hr => by
          obtain rfl := List.mem_singleton.mp hr
          have hCN : (Overflow.childSlot c).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3392 := by
            rw [hChildEq]; exact pS.window.at_ (by decide : 3392 ≤ 32712)
          exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega)
    have hSbkAll : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) m o.store :=
      stdoutBytesKept_afterTimers
        ((hSbkPush.trans (sbkS.trans hSbkLink)).trans
          (sbkMid.mono (by rw [hInnerRspNat, hSpNat]; omega))) hEl
    have hFeeO : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l m + 1 := by
      rw [Guide.spentAfterTimers l hEl]
      rw [child.count, hSpentI, hSpentP] at spentMid
      exact spentMid
    exact lastPrinted_of_stdoutStep cut here state mem pM hsM args hAbi hDfO hHist hFeeO
      (pMid.afterTimers hEl) (Loop.stdioAfterTimers stdioMid hEl) (Guide.windowAfterTimers hEl inputMid)
      hTimO (taskEntry_afterTimers_lp hEl hMidMeta.1)
      (hEl.memory.1.trans (hMidMeta.2.1.trans hSpI))
      ((fileSystem_afterTimers hEl).trans (hMidMeta.2.2.trans hFsI)) hSbkAll

/-- Shared Case 4 (`__stdio_write`) builder, used for both line-buffered and
    full-buffer slow paths when `stdout.write = __stdio_write`. -/
private theorem regularPutchar_branch {l ds H0 exit fault tokens H v m p phase epoch user}
    (cut : CutState l .chat ds H0) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (state : Loop.PipeState l ((chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens) 512 v m)
    (mem : Loop.PipeMemoryAt l ((chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens)
      m H phase epoch user)
    (pM : ChatPersistent l (atPrefix l ds) m) (hsM : MainHeapState l (atPrefix l ds) m H)
    (args : Newline.Args .trailing v m p)
    (pP : ChatPersistent l (atPrefix l ds) p.mem)
    (stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem })
    (inputP : ChatInputAt l { l.initial with external := p.mem } phase)
    (taskP : CallsTaskEntry p.mem l.tid) (hTimP : VisitTimers epoch p.mem)
    (hSpentP : Loop.pipeSpent l p.mem = Loop.pipeSpent l m)
    (hSbkPush : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) m p.mem)
    (hSpPush : p.mem.currentSpace? = m.currentSpace?) (hFsPush : p.mem.fileSystem = m.fileSystem)
    (hPRsp : p.rsp = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3360)
    (hPFs : word p.args 53 = 0x418078)
    (hFinalCap : Loop.pipeSpent l p.mem + 1 ≤ Spec.Llama2c.outMax)
    (hSlow : Putchar.line p ∨ Putchar.pos p = Putchar.last p)
    (hFlush : ∀ c, Putchar.Tail p c → Overflow.flush c)
    (hRegCb : field p.mem stdout 72 64 = Img.link "__stdio_write") :
    ∃ S : CallsSpec true, ∃ key : S.Ctx, ∃ limit n : Nat,
      CallsBudgetAt Img.image "putchar" S limit n ∧ S.size key ≤ limit ∧ n ≤ 157 ∧ S.pre key p.args p.mem ∧
      (∀ o rs, S.post key o rs → Public.LastPrinted (chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault) tokens H p m o rs) ∧
      (∀ tid u rs, ¬ S.exit key tid u rs) ∧ (∀ K tid u rs, ¬ S.fault K key tid u rs) := by
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller (atPrefix l ds)) = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3352 :=
    chatCaller_sp_eq (atPrefix l ds)
  have hSpNat : (Alloc.sp (chatCaller (atPrefix l ds))).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3352 := by
    rw [hSpEq]; exact pM.window.at_ (by decide : 3352 ≤ 32712)
  obtain ⟨sp, hSpSome, _⟩ := pP.sys.space
  refine ⟨RegularPutchar.spec, ⟨⟨p, 1, l.ports.sink, sp, l.tid⟩, epoch⟩, 0, 133, RegularPutchar.budget 0, Nat.le_refl _, by decide,
    ⟨⟨rfl, rfl⟩, ?_⟩, ?_, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
  · refine ⟨⟨pP.stdoutAccess stdioP.staticOut, stdioP.staticOut, hSlow⟩, hTimP, fun c tail => ?_⟩
    have hEnt := overflowEntry_of_tail pP stdioP hPRsp args.canReturn tail
    obtain ⟨pS, stdioS, _, taskS, spentS, _, h72S, _, _, _⟩ :=
      overflowSetup_facts pP stdioP inputP taskP hPRsp args.canReturn tail
    have hChildEq : Overflow.childSlot c = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_lp _ 3360 32
    have hByteEq : Overflow.byteSlot c = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3369 := by
      unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
      change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
      rw [bv_sub_sub_lp, bv_sub_add_lp _ 3376 7 (by decide)]
    have hInnerPack : ∀ w inner, Overflow.Live c w → Overflow.WriterChild c w (Overflow.setup c) inner →
        ChatPersistent l (atPrefix l ds) inner.mem ∧
        PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } ∧
        CallsTaskEntry inner.mem l.tid ∧
        Loop.pipeSpent l inner.mem = Loop.pipeSpent l p.mem ∧
        inner.mem.currentSpace? = some sp ∧
        word inner.args 53 = 0x418078 := by
      intro w inner live child
      have hLinkFr : KeptBytes (Overflow.setup c) inner.mem [(Overflow.childSlot c, 8)] :=
        child.memory ▸ KeptBytes.store _ _ Overflow.writePC
      have hChildF := pS.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
        (by decide) (by decide) (by dsimp only; decide) hChildEq
      have pInner := pS.afterLocalWrites hLinkFr
        (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.1)
        (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.1)
        (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.1)
      have hLinkHi : ∀ r ∈ ([(Overflow.childSlot c, 8)] : List Range),
          0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
        fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.2
      have hKsI : { ({ l.initial with external := Overflow.setup c }) with external := inner.mem } =
          { l.initial with external := inner.mem } := rfl
      have stdioInner := hKsI ▸ Prompt.stackWindow (s := { l.initial with external := Overflow.setup c }) stdioS hLinkFr
        (pS.stackApart hLinkHi)
        (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
      have hSpInner : inner.mem.currentSpace? = some sp := by
        obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
        obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]; exact hSpSome
      have hInnerFs : word inner.args 53 = 0x418078 :=
        (congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans (live.ctrl.trans tail.saved.2.2.2.2.2.2))).trans hPFs
      exact ⟨pInner, stdioInner, taskEntry_of_kept_lp hLinkFr taskS,
        (pipeSpent_eq_of_highWrites_lp pS.window.injective hLinkFr hLinkHi).trans spentS,
        hSpInner, hInnerFs⟩
    refine {
      entry := hEnt
      allowed := by unfold Overflow.fp; rw [tail.file, tail.memory]; exact Fwritex.outputAllowed stdioP.staticOut (.inl rfl)
      send := hFlush c tail
      target := by unfold Overflow.fp; rw [tail.file]; exact h72S.trans hRegCb
      callback := fun w inner live child => by
        obtain ⟨pInner, stdioInner, taskInner, hSpentI, hSpInner, hInnerFs⟩ := hInnerPack w inner live child
        have hInnerRet : inner.ret.toNat < Memory.userLimit := by
          rw [child.guard ((Overflow.setupFrame c).writable (hEnt.room.write 4 (by decide)))]; decide
        have hByteNat : (Overflow.byteSlot c).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3369 := by
          rw [hByteEq]; exact pInner.window.at_ (by decide : 3369 ≤ 32712)
        have hInnerRspNat : inner.rsp.toNat = (mainBase (atPrefix l ds) + 968).toNat - 3392 := by
          rw [child.stack, hChildEq]; exact pInner.window.at_ (by decide : 3392 ≤ 32712)
        have hSrcRead : Readable inner.mem (word inner.args 6) (word inner.args 2).toNat := by
          rw [child.source, child.count, hByteEq]
          exact pInner.window.readAt (k := 3369) (n := 1) (by decide) (by decide)
        have hSrcUser : (word inner.args 6).toNat + (word inner.args 2).toNat ≤ AddressSpace.userAddressLimit := by
          rw [child.source, child.count, hByteNat]
          have hTop := pInner.top
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          omega
        exact pInner.writerEntry stdioInner taskInner.current hSpInner
          (child.file.trans tail.file) hInnerFs (d := 3392) (by decide) (by decide)
          (child.stack.trans hChildEq) hInnerRet hSrcRead hSrcUser
          (.inr (by rw [child.source, hByteNat, hInnerRspNat]; omega))
          (by rw [child.count]; decide)
          (by rw [child.count, hSpentI]; exact hFinalCap)
      saved := fun w inner live child i hi => by
        obtain ⟨pInner, _, _, _, _, hInnerFs⟩ := hInnerPack w inner live child
        have hSlotEq : StackWords.slot c i = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
          unfold StackWords.slot; rw [tail.stack, hPRsp, bv_sub_sub_lp]
        have hSlotNat : (StackWords.slot c i).toNat = (mainBase (atPrefix l ds) + 968).toNat - (3360 + 8 * i.val) := by
          rw [hSlotEq]; exact pInner.window.at_ (by omega)
        exact apart_writeRequest_footprint pInner pInner.window.injective rfl (child.file.trans tail.file)
          hInnerFs pInner.errno.2.1 (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq)
          (by omega) (by omega)
      byte := fun w inner live child => by
        obtain ⟨pInner, _, _, _, _, hInnerFs⟩ := hInnerPack w inner live child
        have hByteNat : (Overflow.byteSlot c).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3369 := by
          rw [hByteEq]; exact pInner.window.at_ (by decide : 3369 ≤ 32712)
        exact apart_writeRequest_footprint pInner pInner.window.injective rfl (child.file.trans tail.file)
          hInnerFs pInner.errno.2.1 (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq)
          (by omega) (by omega)
    }
  · intro o rs hPost
    obtain ⟨hAbi, hDfO, c, w, inner, mid, _, _, _, _, tail, live, child, hPW, _, _, _, hEl, hTimO⟩ := hPost
    have hPW' : PipeWrite.pipeWriteSpec.post ⟨inner, 1, l.ports.sink, sp, l.tid⟩ mid rs := hPW
    have hHist : Public.history.holds rs := Output.writerHistory hPW'
    obtain ⟨pS, stdioS, inputS, taskS, spentS, sbkS, _, _, _, _⟩ :=
      overflowSetup_facts pP stdioP inputP taskP hPRsp args.canReturn tail
    have hChildEq : Overflow.childSlot c = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3392 := by
      unfold Overflow.childSlot StackWords.slot; rw [tail.stack, hPRsp]; exact bv_sub_sub_lp _ 3360 32
    have hLinkFr : KeptBytes (Overflow.setup c) inner.mem [(Overflow.childSlot c, 8)] :=
      child.memory ▸ KeptBytes.store _ _ Overflow.writePC
    have hChildF := pS.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
      (by decide) (by decide) (by dsimp only; decide) hChildEq
    have pInner := pS.afterLocalWrites hLinkFr
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.1)
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.1)
    have hLinkHi : ∀ r ∈ ([(Overflow.childSlot c, 8)] : List Range),
        0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
      fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hChildF.2.2.2
    have hKsI : { ({ l.initial with external := Overflow.setup c }) with external := inner.mem } =
        { l.initial with external := inner.mem } := rfl
    have stdioInner := hKsI ▸ Prompt.stackWindow (s := { l.initial with external := Overflow.setup c }) stdioS hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have inputInner := hKsI ▸ Prompt.inputAfterStack (s := { l.initial with external := Overflow.setup c }) inputS stdioS.staticIn hLinkFr
      (pS.stackApart hLinkHi)
      (fun i hi r hr => pS.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioS.staticIn hi) (hLinkHi r hr))
    have taskInner := taskEntry_of_kept_lp hLinkFr taskS
    have hInnerFs : word inner.args 53 = 0x418078 :=
      (congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans (live.ctrl.trans tail.saved.2.2.2.2.2.2))).trans hPFs
    have hInnerRspNat : inner.rsp.toNat = (mainBase (atPrefix l ds) + 968).toNat - 3392 := by
      rw [child.stack, hChildEq]; exact pInner.window.at_ (by decide : 3392 ≤ 32712)
    have hPendLe : Musl.Stdio.pending inner.mem stdout ≤ 1024 := by
      have hSO : FileRep inner.mem stdout .stdout := stdioInner.staticOut
      rcases hSO.writeBounds with ⟨hb, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · unfold Musl.Stdio.pending; rw [hb, hp0]; simp
      · unfold Musl.Stdio.pending; have : FileKind.stdout.capacity = 1024 := rfl; omega
    have hBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
      have b := WriteRequest.bufferedCount (c := inner) ((child.file.trans tail.file).symm ▸ stdioInner.staticOut)
      unfold WriteRequest.file at b; rwa [child.file.trans tail.file] at b
    have hByteCnt : WriteRequest.byteCount inner = Musl.Stdio.pending inner.mem stdout + 1 := by
      unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt, child.count]; rfl
    have hSpentI : Loop.pipeSpent l inner.mem = Loop.pipeSpent l p.mem :=
      (pipeSpent_eq_of_highWrites_lp pS.window.injective hLinkFr hLinkHi).trans spentS
    have hScratch := pInner.writerScratch hInnerFs (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq)
    obtain ⟨pMid, stdioMid, inputMid, spentMid, _, _, sbkMid⟩ :=
      stdoutPipeWrite_state pInner stdioInner inputInner (child.file.trans tail.file) hInnerFs
        (d := 3392) (by decide) (by decide) (child.stack.trans hChildEq)
        (by omega) (by omega) (by unfold WriteRequest.count; rw [child.count, hSpentI]; exact hFinalCap)
        hScratch hPW'
    obtain ⟨tMid, sMid, fMid⟩ := pipeWrite_task_space_fs taskInner hPW'
    have hSpI : inner.mem.currentSpace? = m.currentSpace? := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]; exact hSpPush
    have hFsI : inner.mem.fileSystem = m.fileSystem := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hLinkFr.eq; rw [eq2, eq1]; exact hFsPush
    have hSbkLink : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) (Overflow.setup c) inner.mem :=
      StdoutBytesKept.of_bytes pS hLinkFr.bytes
        (fun r hr => by
          obtain rfl := List.mem_singleton.mp hr
          have hCN : (Overflow.childSlot c).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3392 := by
            rw [hChildEq]; exact pS.window.at_ (by decide : 3392 ≤ 32712)
          exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega)
    have hSbkAll : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) m o.store :=
      stdoutBytesKept_afterTimers
        ((hSbkPush.trans (sbkS.trans hSbkLink)).trans
          (sbkMid.mono (by rw [hInnerRspNat, hSpNat]; omega))) hEl
    have hFeeO : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l m + 1 := by
      rw [Guide.spentAfterTimers l hEl]
      unfold WriteRequest.count at spentMid
      rw [child.count, hSpentI, hSpentP] at spentMid
      exact spentMid
    exact lastPrinted_of_stdoutStep cut here state mem pM hsM args hAbi hDfO hHist hFeeO
      (pMid.afterTimers hEl) (Loop.stdioAfterTimers stdioMid hEl) (Guide.windowAfterTimers hEl inputMid)
      hTimO (taskEntry_afterTimers_lp hEl tMid)
      (hEl.memory.1.trans (sMid.trans hSpI))
      ((fileSystem_afterTimers hEl).trans (fMid.trans hFsI)) hSbkAll

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Discharge `Public.LastPutchar` for chat's terminal `putchar('\n')` at `pos = 512`
    against the concrete heap `H` realizing `MainHeapState l entry m H`. -/
theorem chatLastPutcharAt {l ds H0 exit fault tokens H v m phase epoch user}
    (cut : CutState l .chat ds H0) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (state : Loop.PipeState l ((chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens) 512 v m)
    (mem : Loop.PipeMemoryAt l ((chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens)
      m H phase epoch user)
    (pM : ChatPersistent l (atPrefix l ds) m)
    (hsM : MainHeapState l (atPrefix l ds) m H) :
    Public.LastPutchar (chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault)
      tokens H v m := by
  intro p args
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller (atPrefix l ds)) = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3352 :=
    chatCaller_sp_eq (atPrefix l ds)
  have hSpNat : (Alloc.sp (chatCaller (atPrefix l ds))).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3352 := by
    rw [hSpEq]; exact pM.window.at_ (by decide : 3352 ≤ 32712)
  have hV4 : word v 4 = Alloc.sp (chatCaller (atPrefix l ds)) := state.stack
  have hPRsp : p.rsp = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3360 := by
    rw [args.rsp, hV4, hSpEq]; change _ - BitVec.ofNat 64 8 = _; exact bv_sub_sub_lp _ 3352 8
  have hPRspNat : p.rsp.toNat = (mainBase (atPrefix l ds) + 968).toNat - 3360 := by
    rw [hPRsp]; exact pM.window.at_ (by decide : 3360 ≤ 32712)
  have hV4Sub8 : word v 4 - 8 = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3360 := by
    rw [← args.rsp]; exact hPRsp
  have hPushFr : KeptBytes m p.mem [(word v 4 - 8, 8)] := args.mem ▸ KeptBytes.store m (word v 4 - 8) (Newline.pc .trailing)
  have hPushF := pM.belowChatSp_facts (w := (word v 4 - 8, 8)) (k := 3360)
    (by decide) (by decide) (by dsimp only; decide) hV4Sub8
  have pP : ChatPersistent l (atPrefix l ds) p.mem :=
    pM.afterLocalWrites hPushFr
      (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hPushF.1)
      (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hPushF.2.1)
      (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hPushF.2.2.1)
  have hPushHigh : ∀ w ∈ ([(word v 4 - 8, 8)] : List Range),
      0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit :=
    fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hPushF.2.2.2
  have hKsP : { ({ l.initial with external := m }) with external := p.mem } =
      { l.initial with external := p.mem } := rfl
  have stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem } :=
    hKsP ▸ Prompt.stackWindow (s := { l.initial with external := m }) mem.stdio hPushFr
      (pM.stackApart hPushHigh)
      (fun i hi w hw => pM.apartFromStatic (ChatPersistent.stdinLiveByteBound mem.stdio.staticIn hi) (hPushHigh w hw))
  have inputP : ChatInputAt l { l.initial with external := p.mem } phase :=
    hKsP ▸ Prompt.inputAfterStack (s := { l.initial with external := m }) mem.input mem.stdio.staticIn hPushFr
      (pM.stackApart hPushHigh)
      (fun i hi w hw => pM.apartFromStatic (ChatPersistent.stdinLiveByteBound mem.stdio.staticIn hi) (hPushHigh w hw))
  have taskP : CallsTaskEntry p.mem l.tid := taskEntry_of_kept_lp hPushFr mem.task
  have hTimP : VisitTimers epoch p.mem := mem.quiet.afterWrites hPushFr
  have hSpentP : Loop.pipeSpent l p.mem = Loop.pipeSpent l m :=
    pipeSpent_eq_of_highWrites_lp pM.window.injective hPushFr hPushHigh
  have hSbkPush : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) m p.mem :=
    StdoutBytesKept.of_bytes pM hPushFr.bytes
      (fun w hw => by
        obtain rfl := List.mem_singleton.mp hw
        have hW1 : (word v 4 - 8).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3360 := by
          rw [← args.rsp]; exact hPRspNat
        exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega)
  have hSpPush : p.mem.currentSpace? = m.currentSpace? := by obtain ⟨_, eq⟩ := hPushFr.eq; rw [eq]; rfl
  have hFsPush : p.mem.fileSystem = m.fileSystem := by obtain ⟨_, eq⟩ := hPushFr.eq; rw [eq]
  have hFinalCap : Loop.pipeSpent l p.mem + 1 ≤ Spec.Llama2c.outMax := by
    rw [hSpentP]
    exact ChatLoop.total (pos := 512) (by decide) state.spent (Nat.le_refl 1)
  have hPFs : word p.args 53 = 0x418078 := by
    have hC := args.controls.trans state.controls
    rw [chatLoop_caller_lp] at hC
    exact fs_of_savedControls_lp hC cut.extra.locals.fs
  have hAccP : FileAccess p.mem stdout := pP.stdoutAccess stdioP.staticOut
  -- 4-way case split on `p`'s `stdout` state
  by_cases hLine : Putchar.line p
  · have hFlushLine : ∀ c, Putchar.Tail p c → Overflow.flush c := by
      intro c tail
      obtain ⟨_, _, _, _, _, _, _, h144S, _, _⟩ :=
        overflowSetup_facts pP stdioP inputP taskP hPRsp args.canReturn tail
      right; unfold Overflow.special Overflow.byte Overflow.fp
      rw [tail.file, h144S, tail.arg]
      have hB : ((Putchar.value p).setWidth 8).setWidth 32 = (Putchar.byte p).setWidth 32 := by
        unfold Putchar.value Putchar.byte; bv_omega
      rw [hB]; exact hLine
    rcases stdioP.staticOut.callbacks.2.2.2 with hFirstCb | hRegCb
    · exact firstPutchar_branch cut here state mem pM hsM args pP stdioP inputP taskP hTimP
        hSpentP hSbkPush hSpPush hFsPush hPRsp hPFs hFinalCap (.inl hLine) hFlushLine (hFirstCb.trans (by decide))
    · exact regularPutchar_branch cut here state mem pM hsM args pP stdioP inputP taskP hTimP
        hSpentP hSbkPush hSpPush hFsPush hPRsp hPFs hFinalCap (.inl hLine) hFlushLine (hRegCb.trans (by decide))
  · by_cases hPosEq : Putchar.pos p = Putchar.last p
    · by_cases hFresh : field p.mem stdout 32 64 = 0
      · -- Case 2: Slow buffered (`¬ Putchar.line p`, `field 32 = 0` — unoriented stdout)
        refine ⟨Direction.pureFileWithTimers Putchar.slowBufferSpec Call.args (fun _ => 0), p, 0, 57,
          Direction.slowBufferedPutcharWithTimers 0, Nat.le_refl _, by decide, ⟨⟨rfl, rfl⟩, ?_⟩, ?_,
          fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
        · refine ⟨⟨hAccP, stdioP.staticOut, .inr hPosEq⟩, fun c tail => ?_⟩
          have hEnt := overflowEntry_of_tail pP stdioP hPRsp args.canReturn tail
          obtain ⟨pS, stdioS, _, _, _, _, _, h144S, hFreshWin, _⟩ :=
            overflowSetup_facts pP stdioP inputP taskP hPRsp args.canReturn tail
          have hFreshC : Overflow.fresh c := by
            unfold Overflow.fresh Overflow.fp; rw [tail.file, tail.memory]; exact hFresh
          obtain ⟨hWpos, hWend⟩ := hFreshWin hFreshC
          have hPosC : Overflow.pos c = 0x417c08 := by
            unfold Overflow.pos Overflow.fp; rw [tail.file]; exact hWpos
          have hNotFlush : ¬ Overflow.flush c := by
            rintro (hFull | hSpec)
            · unfold Overflow.full Overflow.pos Overflow.fp at hFull
              rw [tail.file, hWpos, hWend] at hFull
              exact absurd hFull (by decide)
            · unfold Overflow.special Overflow.byte Overflow.fp at hSpec
              rw [tail.file, h144S, tail.arg] at hSpec
              have hB : ((Putchar.value p).setWidth 8).setWidth 32 = (Putchar.byte p).setWidth 32 := by
                unfold Putchar.value Putchar.byte; bv_omega
              rw [hB] at hSpec; exact hLine hSpec
          refine {
            entry := hEnt
            allowed := by unfold Overflow.fp; rw [tail.file, tail.memory]; exact Fwritex.outputAllowed stdioP.staticOut (.inl rfl)
            buffer := hNotFlush
            write := by
              rw [hPosC]
              have hBw := stdioS.staticOut.bufWrite
              have hEqB : FileKind.stdout.buffer stdout = 0x417c08 := by unfold FileKind.buffer; decide
              rw [hEqB] at hBw
              exact hBw.sub (by decide) (by unfold FileKind.capacity; decide)
            file := by
              rw [hPosC]; unfold Overflow.fp; rw [tail.file]
              exact pS.window.injective.apart (by decide) (by decide) (.inr (by decide))
            stack := fun i hi => by
              rw [hPosC]
              have hSlotEq : StackWords.slot c i = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
                unfold StackWords.slot; rw [tail.stack, hPRsp, bv_sub_sub_lp]
              have hSlotNat : (StackWords.slot c i).toNat = (mainBase (atPrefix l ds) + 968).toNat - (3360 + 8 * i.val) := by
                rw [hSlotEq]; exact pS.window.at_ (by omega)
              have hC08 : (0x417c08 : Ptr).toNat + 1 ≤ 0x419000 := by decide
              exact pS.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
            byte := by
              rw [hPosC]
              have hByteEq : Overflow.byteSlot c = (mainBase (atPrefix l ds) + 968) - BitVec.ofNat 64 3369 := by
                unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
                change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
                rw [bv_sub_sub_lp, bv_sub_add_lp _ 3376 7 (by decide)]
              have hByteNat : (Overflow.byteSlot c).toNat = (mainBase (atPrefix l ds) + 968).toNat - 3369 := by
                rw [hByteEq]; exact pS.window.at_ (by decide : 3369 ≤ 32712)
              have hC08 : (0x417c08 : Ptr).toNat + 1 ≤ 0x419000 := by decide
              exact pS.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
          }
        · rintro o rs ⟨rfl, hDfO, native, ⟨hAbiN, _, c, tail, hBP⟩, hEqO, hEl⟩
          have hAbi : p.Returns o := by rw [hEqO]; exact hAbiN
          obtain ⟨pS, stdioS, inputS, taskS, spentS, sbkS, _, _, hFreshWin, _⟩ :=
            overflowSetup_facts pP stdioP inputP taskP hPRsp args.canReturn tail
          have hFreshC : Overflow.fresh c := by
            unfold Overflow.fresh Overflow.fp; rw [tail.file, tail.memory]; exact hFresh
          obtain ⟨hWpos, hWend⟩ := hFreshWin hFreshC
          have hPosC : Overflow.pos c = 0x417c08 := by
            unfold Overflow.pos Overflow.fp; rw [tail.file]; exact hWpos
          have hPutFr : KeptBytes (Overflow.setup c) native.store (Overflow.putWrites c) :=
            hBP.memory ▸ Overflow.putFrame c
          have hPutFacts : ∀ w ∈ Overflow.putWrites c,
              ChatLocalWrite (atPrefix l ds) w ∧ StdoutWriteRange w ∧
              NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
              NumDisjoint (Alloc.sp (chatCaller (atPrefix l ds)) + 1167, 1) w ∧
              (Within w (stdout, Musl.Stdio.fileBytes) ∨ Within w (0x417c00, 1032)) := by
            intro w hw
            unfold Overflow.putWrites Overflow.fp at hw
            rw [tail.file, hPosC] at hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            have hSN : (Alloc.sp (chatCaller (atPrefix l ds)) + 1167).toNat = (mainBase (atPrefix l ds) + 968).toNat - 2185 := by
              change (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 1167).toNat = _
              rw [hSpEq, bv_sub_add_lp _ 3352 1167 (by decide)]; exact pS.window.at_ (by decide : 2185 ≤ 32712)
            rcases hw with rfl | rfl
            · have hW : Within (stdout + 40, 8) (stdout, Musl.Stdio.fileBytes) := by unfold Within; decide
              have hHiW : (stdout + 40).toNat + 8 ≤ 0x419000 := by decide
              exact ⟨.inr (.inr (.inl hW)), .inr (.inl hW), by unfold NumDisjoint; decide,
                .inr (by dsimp only; omega), .inl hW⟩
            · have hW : Within (0x417c08, 1) (0x417c00, 1032) := by unfold Within; decide
              have hHiW : (0x417c08 : Ptr).toNat + 1 ≤ 0x419000 := by decide
              exact ⟨.inr (.inr (.inr (.inr (.inr (.inl hW))))), .inr (.inr (.inl hW)), by unfold NumDisjoint; decide,
                .inr (by dsimp only; omega), .inr hW⟩
          have pN := pS.afterLocalWrites hPutFr (fun w hw => (hPutFacts w hw).1)
            (fun w hw => (hPutFacts w hw).2.2.1) (fun w hw => (hPutFacts w hw).2.2.2.1)
          have hAccS := pS.stdoutAccess stdioS.staticOut
          have hRepN : FileRep native.store stdout .stdout ∧
              Musl.Stdio.pending native.store stdout = Musl.Stdio.pending (Overflow.setup c) stdout + 1 := by
            have hPosAfter : field native.store stdout 40 64 = field (Overflow.setup c) stdout 40 64 + 1 := by
              have hb := hBP.position; unfold Overflow.pos Overflow.fp at hb; rwa [tail.file] at hb
            apply stdioS.staticOut.advanceOutput (.inl rfl) hPutFr.space 1
              (by rw [hWend]; decide) (by rw [hWpos, hWend]; decide) hPosAfter
            intro off bits lo hi outside
            apply hPutFr.load (hAccS.readAt off _ hi lo).1
            intro w hw
            unfold Overflow.putWrites Overflow.fp at hw
            rw [tail.file, hPosC] at hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact hAccS.apartAt off _ 40 8 hi (by decide) lo (by decide) outside
            · exact (hAccS.apartFrame (pS.window.injective.apart (by decide) (by decide)
                (.inr (by decide))) off _ hi lo).symm
          have hSpentN : Loop.pipeSpent l native.store = Loop.pipeSpent l p.mem + 1 := by
            rw [← spentS]
            exact stdout_pending_advance_spent pS.window.injective hPutFr (fun w hw => (hPutFacts w hw).2.1) hRepN.2
          have hStdioN : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := native.store } := by
            obtain ⟨_, eq⟩ := hPutFr.eq
            exact stdioInv_of_stdout_update stdioS pS (by rw [eq]; rfl) (pipeFrame_of_kept hPutFr stdioS.pipes)
              hRepN.1 (stdinWindow_of_stdoutWrites pS stdioS.staticIn stdioS.input hPutFr (fun w hw => (hPutFacts w hw).2.1))
              (by rw [hSpentN]; exact hFinalCap) (fun w hw => (hPutFacts w hw).2.1) hPutFr.bytes
          have hInN := chatInput_of_stdoutWrites pS stdioS.staticIn inputS hPutFr (fun w hw => (hPutFacts w hw).2.1)
          have hTaskN := taskEntry_of_kept_lp hPutFr taskS
          have hTimN := (hTimP.afterWrites (tail.memory ▸ Overflow.setupFrame c)).afterWrites hPutFr
          have hSbkPut : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) (Overflow.setup c) native.store :=
            StdoutBytesKept.of_bytes pS hPutFr.bytes
              (fun w hw => by
                rcases (hPutFacts w hw).2.2.2.2 with h1 | h2
                · exact .inr (.inl h1)
                · exact .inr (.inr (.inl h2))) (by omega)
          have hSpN : native.store.currentSpace? = m.currentSpace? := by
            obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
            obtain ⟨_, eq2⟩ := hPutFr.eq; rw [eq2, eq1]; exact hSpPush
          have hFsN : native.store.fileSystem = m.fileSystem := by
            obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
            obtain ⟨_, eq2⟩ := hPutFr.eq; rw [eq2, eq1]; exact hFsPush
          exact lastPrinted_of_stdoutStep cut here state mem pM hsM args hAbi hDfO (by simp [Public.history])
            (by rw [Guide.spentAfterTimers l hEl, hSpentN, hSpentP]; exact Nat.le_refl _)
            (pN.afterTimers hEl) (Loop.stdioAfterTimers hStdioN hEl) (Guide.windowAfterTimers hEl hInN)
            (hTimN.afterExpiry hEl) (taskEntry_afterTimers_lp hEl hTaskN)
            (hEl.memory.1.trans hSpN) ((fileSystem_afterTimers hEl).trans hFsN)
            (stdoutBytesKept_afterTimers (hSbkPush.trans (sbkS.trans hSbkPut)) hEl)
      · -- Full buffer (`pos = last`, `field 32 ≠ 0`): flush via `__stdout_write` or `__stdio_write`
        have hFlushFull : ∀ c, Putchar.Tail p c → Overflow.flush c := by
          intro c tail
          obtain ⟨_, _, _, _, _, _, _, _, _, hOldWin⟩ :=
            overflowSetup_facts pP stdioP inputP taskP hPRsp args.canReturn tail
          have hNotFr : ¬ Overflow.fresh c := by
            intro hF; unfold Overflow.fresh Overflow.fp at hF; rw [tail.file, tail.memory] at hF; exact hFresh hF
          obtain ⟨h40S, h32S⟩ := hOldWin hNotFr
          left; unfold Overflow.full Overflow.pos Overflow.fp
          rw [tail.file, h40S, h32S]; exact hPosEq
        rcases stdioP.staticOut.callbacks.2.2.2 with hFirstCb | hRegCb
        · exact firstPutchar_branch cut here state mem pM hsM args pP stdioP inputP taskP hTimP
            hSpentP hSbkPush hSpPush hFsPush hPRsp hPFs hFinalCap (.inr hPosEq) hFlushFull (hFirstCb.trans (by decide))
        · exact regularPutchar_branch cut here state mem pM hsM args pP stdioP inputP taskP hTimP
            hSpentP hSbkPush hSpPush hFsPush hPRsp hPFs hFinalCap (.inr hPosEq) hFlushFull (hRegCb.trans (by decide))
    · -- Case 1: Fast buffered (`¬ Putchar.line p`, `Putchar.pos p ≠ Putchar.last p`)
      have hBufWithin : Within (Putchar.pos p, 1) (0x417c00, 1032) :=
        stdoutWriteRange_of_bufByte (rep := stdioP.staticOut) hPosEq
      have hRoom : Putchar.BufferedRoom p := by
        have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
        have hBufHi : (0x417c00 : Ptr).toNat + 1032 ≤ 0x419000 := by decide
        have hBufDisjOut : NumDisjoint (0x417c00, 1032) (stdout, Musl.Stdio.fileBytes) := by unfold NumDisjoint; decide
        refine {
          rep := stdioP.staticOut
          file := hAccP
          nonline := hLine
          room := hPosEq
          ret := args.canReturn
          retFile := pP.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
          retByte := pP.window.injective.apart (by omega) (Nat.le_trans hBufWithin.2 (by decide))
            (.inr (by dsimp only; have := hBufWithin.2; dsimp only at this; omega))
          byteFile := pP.window.injective.apart (Nat.le_trans hBufWithin.2 (by decide)) (by decide)
            (NumDisjoint.within hBufWithin ⟨Nat.le_refl _, Nat.le_refl _⟩ hBufDisjOut)
        }
      refine ⟨Direction.pureFileWithTimers Putchar.spec Call.args (fun _ => 0), p, 0, 13,
        Direction.bufferedPutcharWithTimers 0, Nat.le_refl _, by decide, ⟨⟨rfl, rfl⟩, hRoom⟩, ?_,
        fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
      rintro o rs ⟨rfl, hDfO, native, hBP, hEqO, hEl⟩
      have hAbi : p.Returns o := by rw [hEqO]; exact hBP.abi
      have hFr : KeptBytes p.mem native.store (Putchar.writes p) := hBP.memory ▸ Putchar.frame p
      have hWts : ∀ w ∈ Putchar.writes p,
          ChatLocalWrite (atPrefix l ds) w ∧ StdoutWriteRange w ∧
          NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
          NumDisjoint (Alloc.sp (chatCaller (atPrefix l ds)) + 1167, 1) w ∧
          (Within w (stdout, Musl.Stdio.fileBytes) ∨ Within w (0x417c00, 1032)) := by
        intro w hw
        unfold Putchar.writes at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have hSN : (Alloc.sp (chatCaller (atPrefix l ds)) + 1167).toNat = (mainBase (atPrefix l ds) + 968).toNat - 2185 := by
          change (Alloc.sp (chatCaller (atPrefix l ds)) + BitVec.ofNat 64 1167).toNat = _
          rw [hSpEq, bv_sub_add_lp _ 3352 1167 (by decide)]; exact pP.window.at_ (by decide : 2185 ≤ 32712)
        rcases hw with rfl | rfl
        · have hW : Within (stdout + 40, 8) (stdout, Musl.Stdio.fileBytes) := by unfold Within; decide
          have hHiW : (stdout + 40).toNat + 8 ≤ 0x419000 := by decide
          exact ⟨.inr (.inr (.inl hW)), .inr (.inl hW), by unfold NumDisjoint; decide,
            .inr (by dsimp only; omega), .inl hW⟩
        · have hHiW : (Putchar.pos p).toNat + 1 ≤ 0x419000 :=
            Nat.le_trans hBufWithin.2 (by decide)
          have hDisjIn : NumDisjoint (stdin, Musl.Stdio.fileBytes) (0x417c00, 1032) := by unfold NumDisjoint; decide
          exact ⟨.inr (.inr (.inr (.inr (.inr (.inl hBufWithin))))), .inr (.inr (.inl hBufWithin)),
            NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hBufWithin hDisjIn,
            .inr (by dsimp only; omega), .inr hBufWithin⟩
      have pN := pP.afterLocalWrites hFr (fun w hw => (hWts w hw).1)
        (fun w hw => (hWts w hw).2.2.1) (fun w hw => (hWts w hw).2.2.2.1)
      have hRepN : FileRep native.store stdout .stdout ∧
          Musl.Stdio.pending native.store stdout = Musl.Stdio.pending p.mem stdout + 1 := by
        apply stdioP.staticOut.advanceOutput (.inl rfl) hFr.space 1 hRoom.window.2.1 hRoom.window.2.2 hBP.position
        intro off bits lo hi outside
        apply hFr.load (hAccP.readAt off _ hi lo).1
        intro w hw
        simp only [Putchar.writes, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hAccP.apartAt off _ 40 8 hi (by decide) lo (by decide) outside
        · exact (hAccP.apartFrame hRoom.byteFile off _ hi lo).symm
      have hSpentN : Loop.pipeSpent l native.store = Loop.pipeSpent l p.mem + 1 :=
        stdout_pending_advance_spent pP.window.injective hFr (fun w hw => (hWts w hw).2.1) hRepN.2
      have hStdioN : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := native.store } := by
        obtain ⟨_, eq⟩ := hFr.eq
        exact stdioInv_of_stdout_update stdioP pP (by rw [eq]; rfl) (pipeFrame_of_kept hFr stdioP.pipes)
          hRepN.1 (stdinWindow_of_stdoutWrites pP stdioP.staticIn stdioP.input hFr (fun w hw => (hWts w hw).2.1))
          (by rw [hSpentN]; exact hFinalCap) (fun w hw => (hWts w hw).2.1) hFr.bytes
      have hInN := chatInput_of_stdoutWrites pP stdioP.staticIn inputP hFr (fun w hw => (hWts w hw).2.1)
      have hTaskN := taskEntry_of_kept_lp hFr taskP
      have hTimN := hTimP.afterWrites hFr
      have hSbkN : StdoutBytesKept (atPrefix l ds) (Alloc.sp (chatCaller (atPrefix l ds))) p.mem native.store :=
        StdoutBytesKept.of_bytes pP hFr.bytes
          (fun w hw => by
            rcases (hWts w hw).2.2.2.2 with h1 | h2
            · exact .inr (.inl h1)
            · exact .inr (.inr (.inl h2))) (by omega)
      have hSpN : native.store.currentSpace? = m.currentSpace? := by
        obtain ⟨_, eq⟩ := hFr.eq; rw [eq]; exact hSpPush
      have hFsN : native.store.fileSystem = m.fileSystem := by
        obtain ⟨_, eq⟩ := hFr.eq; rw [eq]; exact hFsPush
      exact lastPrinted_of_stdoutStep cut here state mem pM hsM args hAbi hDfO (by simp [Public.history])
        (by rw [Guide.spentAfterTimers l hEl, hSpentN, hSpentP]; exact Nat.le_refl _)
        (pN.afterTimers hEl) (Loop.stdioAfterTimers hStdioN hEl) (Guide.windowAfterTimers hEl hInN)
        (hTimN.afterExpiry hEl) (taskEntry_afterTimers_lp hEl hTaskN)
        (hEl.memory.1.trans hSpN) ((fileSystem_afterTimers hEl).trans hFsN)
        (stdoutBytesKept_afterTimers (hSbkPush.trans hSbkN) hEl)

/-- Discharge `Public.PipePaths.finish` directly at `pos = 512` by lifting
    `state.memory` onto `ChatPersistent.heapState`'s `H`, applying
    `chatLastPutcharAt`, and running `Public.pipeFinishAt`. -/
theorem chatPipeFinish {l ds H0 exit fault}
    (cut : CutState l .chat ds H0) (here : Here Concrete.carry l .chat (atPrefix l ds))
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (tokens : BitVec 64) {acc v m}
    (state : Loop.PipeState l ((chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault).loop tokens) 512 v m)
    (alive : ChatPersistent l (atPrefix l ds) m)
    (logged : Public.Logged obs base acc) :
    CallsSegment L l.tid obs
      (CallsEnd Img.image Public.outcomes
        (chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault) st l.tid obs base · · K)
      Public.finishCost acc (Limit.finalLine v m st) := by
  obtain ⟨H, phase, epoch, user, mem, hs⟩ := pipeMemory_with_mainHeap state alive
  exact Public.pipeFinishAt (Malloc.Public.heapContracts replyRule) st state mem logged
    (chatFinalKeep_stdinBuf (atPrefix l ds))
    (chatFinalKeep_streams (atPrefix l ds))
    (chatLastPutcharAt cut here state mem alive hs)

end ProvableZdr.Llama2c.ChatLoop

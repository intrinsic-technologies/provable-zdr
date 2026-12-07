import ProvableZdr.Llama2c.Launch.ParsedSlot
import ProvableZdr.Llama2c.Main.BuildTransformer.Stack
import ProvableZdr.Llama2c.CallLegs.Shutdown
import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Llama2c.Main.LegPlans.Prepare
import ProvableZdr.Llama2c.Calls.Transformer.Blocks
import ProvableZdr.Llama2c.ReadCheckpoint.Blocks
import ProvableZdr.Llama2c.Calls.HeapHere
import ProvableZdr.Llama2c.Calls.Code
import ProvableZdr.Llama2c.Musl.Stdio.LaunchImage

namespace ProvableZdr.Llama2c.Composition.TransformerEnter

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete Llama2c.Main

variable {ds : List Decision}

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private theorem load32 {s : KernelState} {a : BitVec 64} {v : BitVec 32}
    (held : Word s a 4 v.toNat) : memLoad s.external a 32 = v := by
  have physical := CallLegs.wordOfLoad (s := s) (sp := held.choose)
    held.choose_spec.1 (held.readable (by decide)) (held.bound (by decide))
  exact BitVec.eq_of_toNat_eq (physical.unique held (BitVec.isLt _) v.isLt)

/-- The parsed layout supplies the two binary32 arguments, the read-only unit
    constant, the checkpoint pointer slot and the first CALL's return slot. -/
theorem layout {l H s} (h : Cut.parsed.layout l s) (slot : ParsedSlot l ds H s) :
    LegPlans.Layout .transformer (argsOf (ThreadContext.capture s)) s.external := by
  obtain ⟨seed, _, top, temp⟩ := h
  let base := reg s .rsp
  have sp : word (argsOf (ThreadContext.capture s)) 4 = base := argsOf_get64 _ 4 (by decide)
  have r13 : word (argsOf (ThreadContext.capture s)) 13 = reg s .r13 := argsOf_get64 _ 13 (by decide)
  have ptr := slot.heap.window.readAt (k := 928) (n := 8) (by decide) (by decide)
  have ret := slot.heap.window.writeAt (k := 976) (n := 8) (by decide) (by decide)
  change Readable s.external (base + 968 - 928) 8 at ptr
  change Writable Img.image.code s.external (base + 968 - 976) 8 at ret
  rw [show base + 968 - 928 = base + 40 by bv_normalize] at ptr
  rw [show base + 968 - 976 = base - 8 by bv_normalize] at ret
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [sp, r13]
  exact ⟨seed, slot.mx, temp.readable (by decide), load32 (v := 0) temp,
    top.readable (by decide), load32 (v := 0x3f666666) top, slot.unit.1, slot.unit.2, ptr, ret⟩

noncomputable def before (s : KernelState) :=
  LegPlans.Site.transformer.start (argsOf (ThreadContext.capture s)) s.external []

noncomputable def after (c : Call) :=
  Llama2c.ReadCheckpoint.block 0 (Img.Fn.read_checkpoint.b0 Img.place_read_checkpoint)
    (Calls.Transformer.readArgs c.args) (Calls.Transformer.pushed c)
    (Calls.Transformer.readStack (LegPlans.Site.transformer.frames []))

/-- The canonical parsed thread is main at its nonzero-seed test. -/
theorem admitted {l s} (here : Here carry l .parsed s) (G : Image.Instrs engineMachine Img.image) :
    let x := launchThread Img.image s l.tid (some (before s))
    Agrees G.lifting x ∧ Running x l.tid (before s) ∧ OnlyTask s l.tid := by
  obtain ⟨t, entry, agree, run, single⟩ := enterCutNil here G
  have placed : Thread.enter Img.image "main" 12 (argsOf (ThreadContext.capture s)) s.external [] =
      some (before s) := by
    rw [Thread.enter_of_func Llama2c.Main.lookup]
    rfl
  have same : before s = t := Option.some.inj (placed.symm.trans entry)
  rw [same]
  exact ⟨agree, run, single⟩

/-- The stack window admits both hardware pushes in the builder prologue. -/
theorem readerBlock {l H s c} (slot : ParsedSlot l ds H s)
    (args : LegPlans.Arguments .transformer (argsOf (ThreadContext.capture s)) s.external c) :
    (Calls.Transformer.start c (LegPlans.Site.transformer.frames [])).blockStep Img.image = .next (after c) := by
  let v := argsOf (ThreadContext.capture s)
  let base := reg s .rsp
  let outer := LegPlans.Site.transformer.frames []
  have sp : word v 4 = base := argsOf_get64 _ 4 (by decide)
  have builder : LegPlans.BuilderArgs v s.external LegPlans.Site.transformer.pc (word v 4 + 80)
      (memLoad s.external (word v 4 + 40) 64) (word v 4 + 80) (word v 5) LegPlans.packedOptions c := args
  have held := KeptBytes.store s.external (word v 4 - 8) LegPlans.Site.transformer.pc
  have saved := slot.heap.window.writeAt (k := 984) (n := 8) (by decide) (by decide)
  have ret := slot.heap.window.writeAt (k := 992) (n := 8) (by decide) (by decide)
  have saveAt : c.rsp - 8 = base + 968 - 984 := by rw [builder.stack, sp]; bv_normalize
  have returnAt : c.rsp - 16 = base + 968 - 992 := by rw [builder.stack, sp]; bv_normalize
  have save' : Writable Img.image.code c.mem (c.rsp - 8) 8 := by
    rw [builder.store, saveAt]
    exact held.writable saved
  have ret' : Writable Img.image.code c.mem (c.rsp - 16) 8 := by
    rw [builder.store, returnAt]
    exact held.writable ret
  have call := Calls.Transformer.checkpointCall c outer save' ret'
  have entered : Thread.enterFn Img.image "read_checkpoint" (Calls.Transformer.readArgs c.args)
      (Calls.Transformer.pushed c) (Calls.Transformer.readStack outer) = some (after c) := by
    rw [Thread.enterFn_of_func Llama2c.ReadCheckpoint.lookup, Thread.enter_of_func Llama2c.ReadCheckpoint.lookup]
    rfl
  rw [entered] at call
  exact call

/-- Follow the checked flag validation, main's CALL, and the nine builder
    instructions through the CALL of read_checkpoint. -/
theorem walk {l H s} (h : Cut.parsed.layout l s) (slot : ParsedSlot l ds H s) :
    ∃ c, LegPlans.Arguments .transformer (argsOf (ThreadContext.capture s)) s.external c ∧
      c.ret = LegPlans.Site.transformer.pc ∧
      Musl.Fmt.MxDefault ((Calls.Transformer.readArgs c.args)[39].get 32) ∧
      ScopedLe Img.image ["main", "build_transformer"] 35 (before s) (after c) := by
  let v := argsOf (ThreadContext.capture s)
  let outer := LegPlans.Site.transformer.frames []
  obtain ⟨c, args, returned, mx, path⟩ := LegPlans.prepareTransformerMx v s.external [] (layout h slot)
  have lead := path _ (Calls.Transformer.enter c outer)
  have call := readerBlock slot args
  have tail := ScopedLe.block (names := ["main", "build_transformer"]) Calls.Transformer.lookup call
    (n := 9) (by change max 1 (Img.Fn.build_transformer.counts 0).length ≤ 9; decide)
    (by decide : "build_transformer" ∈ ["main", "build_transformer"])
  have readerMx : Musl.Fmt.MxDefault ((Calls.Transformer.readArgs c.args)[39].get 32) := by
    change Musl.Fmt.MxDefault (c.args[39].get 32)
    rw [mx]
    exact slot.mx
  exact ⟨c, args, returned, readerMx, (lead.weaken (by simp)).trans tail⟩

/-- All memory writes on the way to the reader, in main's coordinates. -/
def writes (base : BitVec 64) : List Range := [(base - 8, 8), (base - 16, 8), (base - 24, 8)]

/-- Register values installed before the reader prologue can repurpose them. -/
structure ReaderEntry (s : KernelState) (c : Call) : Prop where
  stack : word (Calls.Transformer.readArgs c.args) 4 = reg s .rsp - 24
  object : word (Calls.Transformer.readArgs c.args) 3 = reg s .rsp + 80
  steps : word (Calls.Transformer.readArgs c.args) 12 = 512
  seed : word (Calls.Transformer.readArgs c.args) 13 = 1
  options : word (Calls.Transformer.readArgs c.args) 14 = 0x3f66666600000000
  pathname : word (Calls.Transformer.readArgs c.args) 7 = memLoad s.external (reg s .rsp + 40) 64
  fs : word (Calls.Transformer.readArgs c.args) 53 = word (argsOf (ThreadContext.capture s)) 53
  df : (Calls.Transformer.readArgs c.args)[22] = (argsOf (ThreadContext.capture s))[22]
  stores : KeptBytes s.external (Calls.Transformer.pushed c) (writes (reg s .rsp))

private theorem fsOfControls (v w : Regs) (eq : savedControls v = savedControls w) :
    word v 53 = word w 53 := congrArg Prod.fst eq

set_option maxHeartbeats 240000 in
theorem readerEntry {l H} {s : KernelState} {c : Call} (src : Cut.parsed.layout l s) (slot : ParsedSlot l ds H s)
    (args : LegPlans.Arguments .transformer (argsOf (ThreadContext.capture s)) s.external c) :
    ReaderEntry s c := by
  let v := argsOf (ThreadContext.capture s)
  have sp : word v 4 = reg s .rsp := argsOf_get64 _ 4 (by decide)
  have b : LegPlans.BuilderArgs v s.external LegPlans.Site.transformer.pc (word v 4 + 80)
      (memLoad s.external (word v 4 + 40) 64) (word v 4 + 80) (word v 5) LegPlans.packedOptions c := args
  have pushed : c.rsp = reg s .rsp - 8 := by rw [b.stack, sp]
  constructor
  · change c.rsp - 16 = _
    rw [pushed]
    bv_normalize
  · change word c.args 7 = _
    rw [b.obj, sp]
  · change word c.args 12 = _
    exact b.steps.trans ((argsOf_get64 _ 12 (by decide)).trans slot.steps)
  · change word c.args 13 = _
    exact b.seed.trans ((argsOf_get64 _ 13 (by decide)).trans src.1)
  · exact b.packed
  · change word c.args 6 = _
    rw [b.path, sp]
  · change word c.args 53 = word v 53
    exact fsOfControls c.args v b.controls
  · exact b.df
  · have one : KeptBytes s.external c.mem [(reg s .rsp - 8, 8)] := by
      rw [b.store, sp]
      exact KeptBytes.store ..
    have two := KeptBytes.store c.mem (c.rsp - 8) (word c.args 3)
    have three := KeptBytes.store (memStore c.mem (c.rsp - 8) (word c.args 3))
      (c.rsp - 16) (0x4021c8 : BitVec 64)
    have kept := (one.trans two).trans three
    change KeptBytes _ (Calls.Transformer.pushed c)
      [(reg s .rsp - 8,8),(c.rsp - 8,8),(c.rsp - 16,8)] at kept
    rwa [show c.rsp - 8 = reg s .rsp - 16 by rw [pushed]; bv_normalize,
      show c.rsp - 16 = reg s .rsp - 24 by rw [pushed]; bv_normalize] at kept

/-- GS is the zero-filled group-size object at launch. The reader writes
    the group size from the checkpoint header before using it in the mapper. -/
theorem groupAtLaunch (l : Launch) :
    Writable Img.code l.initial.external 0x417324 4 ∧ memLoad l.initial.external 0x417324 32 = 0 := by
  have data := Musl.Stdio.LaunchImage.dataAtLaunch l.ok.loaded
  exact ⟨(data.access _ _ (by decide) (by decide)).2,
    (data.load _ _ (by decide) (by decide)).trans (by rfl)⟩

/-- GS shares a writable page with the stdio list head. The cut's
    injective address space separates its four bytes from the linked code. -/
theorem groupAtReader {l H s c} (slot : ParsedSlot l ds H s) (files : StdioInv l s H)
    (entry : ReaderEntry s c) :
    Writable Img.code (Calls.Transformer.pushed c) 0x417324 4 := by
  apply entry.stores.writable
  refine ⟨by decide, ?_, ?_⟩
  · obtain ⟨mp, found, perm⟩ := files.listHead.2.2.1 0 (by decide)
    intro i hi
    refine ⟨mp, ?_, perm⟩
    change (Memory.space s.external).mapping? ((0x417324+i)/4096) = some mp
    change (Memory.space s.external).mapping? (0x4177c0/4096) = some mp at found
    rwa [show (0x417324+i)/4096 = 0x4177c0/4096 by omega]
  · intro x hx
    have h := (Llama2c.Calls.code_bounds x hx).2
    apply slot.heap.window.injective.apart _ (by decide) (Or.inl ?_)
    · change x.1.toNat + 1 ≤ Memory.userLimit
      exact Nat.le_trans (by omega : x.1.toNat + 1 ≤ 0x401000 + 69718) (by decide)
    · change x.1.toNat + 1 ≤ 0x417324
      omega

private theorem baseBounds {m base} (win : Llama2c.Calls.Window m (base + 968) 32712 56) :
    24 ≤ base.toNat ∧ base.toNat + 968 = (base + 968).toNat ∧ base.toNat ≤ Memory.userLimit := by
  have geo := win.at_ (k := 968) (by decide)
  rw [show base + 968 - BitVec.ofNat 64 968 = base by bv_normalize] at geo
  have low := win.low
  have high := win.high
  omega

private theorem writeBounds {m base r} (win : Llama2c.Calls.Window m (base + 968) 32712 56)
    (inside : r ∈ writes base) : base.toNat - 24 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ base.toNat := by
  have low := (baseBounds win).1
  simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl
  all_goals dsimp only
  · rw [show (base - 8).toNat = base.toNat - 8 from rsp_sub_toNat (k := 8) (by omega)]
    omega
  · rw [show (base - 16).toNat = base.toNat - 16 from rsp_sub_toNat (k := 16) (by omega)]
    omega
  · rw [show (base - 24).toNat = base.toNat - 24 from rsp_sub_toNat (k := 24) (by omega)]
    omega

/-- Every linked write is below main's RSP. A main local or high argv byte
    keeps its value in the reader store. -/
theorem loadAbove {m m' base a} {bits : Nat} (win : Llama2c.Calls.Window m (base + 968) 32712 56)
    (kept : KeptBytes m m' (writes base)) (above : base.toNat ≤ a.toNat)
    (low : a.toNat + bits / 8 ≤ Memory.userLimit) : memLoad m' a bits = memLoad m a bits := by
  apply kept.load_disj win.injective low
  intro w hw
  have upper := (writeBounds win hw).2
  exact ⟨Nat.le_trans upper (baseBounds win).2.2, Or.inr (Nat.le_trans upper above)⟩

private theorem loadBelow {m m' base a} {bits : Nat} (win : Llama2c.Calls.Window m (base + 968) 32712 56)
    (kept : KeptBytes m m' (writes base)) (below : a.toNat + bits / 8 ≤ base.toNat - 24) :
    memLoad m' a bits = memLoad m a bits := by
  have upper := (baseBounds win).2.2
  apply kept.load_disj win.injective (by omega)
  intro w hw
  have ⟨left, right⟩ := writeBounds win hw
  exact ⟨Nat.le_trans right upper, Or.inl (Nat.le_trans below left)⟩

/-- Static words below the main stack keep their value across all three pushes. -/
theorem staticLoadKept {l H base} {s t : KernelState} (locals : BuildTokenizerSampler.MainLocalsMem l H s base)
    (kept : KeptBytes s.external t.external (writes base)) (a : BitVec 64) (bits : Nat)
    (small : a.toNat + bits / 8 ≤ 0x419000) :
    memLoad t.external a bits = memLoad s.external a bits := by
  have top := (baseBounds locals.heap.window).2.1
  have floor := locals.layout.stackBase
  exact loadBelow locals.heap.window kept (by omega)

private theorem localWord {m m' base} (win : Llama2c.Calls.Window m (base + 968) 32712 56)
    (kept : KeptBytes m m' (writes base)) (off : Nat) (fits : off + 8 ≤ 968) :
    memLoad m' (base + BitVec.ofNat 64 off) 64 = memLoad m (base + BitVec.ofNat 64 off) 64 := by
  have span := (baseBounds win).2.1
  have bound : base.toNat + 968 ≤ Memory.userLimit := by
    rw [span]
    exact Nat.le_trans (Nat.le_add_right _ 56) win.high
  have addr := toNat_add_ofNat bound (show off < 968 by omega)
  apply loadAbove win kept <;> rw [addr] <;> omega

private theorem writesInside {base : BitVec 64} {r : Range} (hr : r ∈ writes base) :
    Llama2c.Calls.InWindow (base + 968) 32712 56 r := by
  simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨976, by decide, by change 8 ≤ 976 + 56; decide, by dsimp; bv_normalize⟩
  · exact ⟨984, by decide, by change 8 ≤ 984 + 56; decide, by dsimp; bv_normalize⟩
  · exact ⟨992, by decide, by change 8 ≤ 992 + 56; decide, by dsimp; bv_normalize⟩

private theorem modeKept {l H s base m'} (locals : BuildTokenizerSampler.MainLocalsMem l H s base)
    (kept : KeptBytes s.external m' (writes base)) :
    Mode.Inputs m' base (memLoad s.external (base + 8) 64) := by
  have win := locals.heap.window
  let mode := memLoad s.external (base + 8) 64
  have h := locals.mode
  refine ⟨h.injective.of_space kept.space, h.low, kept.readable h.stack, kept.readable h.retRead,
    kept.writable h.retWrite, localWord win kept 8 (by decide), ?_, ?_, h.argApart, h.litApart⟩
  · apply keptString h.argument h.injective kept
    intro w hw
    have bounds := writeBounds win hw
    have top := (baseBounds win).2
    exact ⟨Nat.le_trans bounds.2 top.2, Or.inr (by
      change w.1.toNat + w.2 ≤ mode.toNat
      have argv : (base + 968).toNat ≤ mode.toNat := locals.argvHigh
      omega)⟩
  · intro test
    apply keptString (h.literal test) h.injective kept
    intro w hw
    have bounds := writeBounds win hw
    have top := (baseBounds win).2
    refine ⟨Nat.le_trans bounds.2 top.2, Or.inl ?_⟩
    change test.literal.toNat + (test.bytes.length + 1) ≤ w.1.toNat
    have literals : test.literal.toNat + (test.bytes.length + 1) ≤ 0x419000 := by
      cases test <;> decide +kernel
    have floor := locals.layout.stackBase
    omega

/-- The three pushes preserve the full main window, the mode string, both
    prompt terminators and all heap and FILE facts at main's base. -/
theorem localsKept {l H base} {s t : KernelState} (locals : BuildTokenizerSampler.MainLocalsMem l H s base)
    (kept : KeptBytes s.external t.external (writes base))
    (fs : word (argsOf (ThreadContext.capture t)) 53 = word (argsOf (ThreadContext.capture s)) 53)
    (df : (argsOf (ThreadContext.capture t))[22].get 1 = (argsOf (ThreadContext.capture s))[22].get 1) :
    BuildTokenizerSampler.MainLocalsMem l H t base := by
  have win := locals.heap.window
  have ptr := localWord win kept 8 (by decide)
  have keepList : BuildTokenizerSampler.samplerKeep t.external base = BuildTokenizerSampler.samplerKeep s.external base := by
    unfold BuildTokenizerSampler.samplerKeep
    rw [show memLoad t.external (base + 8) 64 = _ from ptr]
    rfl
  have stat {a : BitVec 64} {n : Nat} (low : a.toNat + n / 8 ≤ 0x419000) :
      memLoad t.external a n = memLoad s.external a n :=
    staticLoadKept locals kept a n low
  have sentinel (k : Nat) (small : 24 < k) (inside : k ≤ 31744) :
      memLoad t.external (base - BitVec.ofNat 64 k) 8 = memLoad s.external (base - BitVec.ofNat 64 k) 8 := by
    have lo := win.low
    have top := (baseBounds win).2.1
    have addr : (base - BitVec.ofNat 64 k).toNat = base.toNat - k := rsp_sub_toNat (by omega)
    apply loadBelow win kept
    rw [addr]
    omega
  have queue (id : PipeId) : Spec.Llama2c.pipeBytes t id = Spec.Llama2c.pipeBytes s id := by
    obtain ⟨backing, eq⟩ := kept.eq
    simp only [Spec.Llama2c.pipeBytes, eq]
    rfl
  have pristine := locals.pristine.ofFields (queue _) (queue _) (by
    exact (stat (by decide)).trans (locals.pristine.empty.trans (stat (by decide)).symm)) (by
    intro f hf off ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ho
    rcases hf with rfl | rfl <;> rcases ho with rfl | rfl <;> exact stat (by decide))
  refine ⟨?_, ?_, (localWord win kept 24 (by decide)).trans locals.user,
    (localWord win kept 32 (by decide)).trans locals.system, fs.trans locals.fs, df.trans locals.df,
    locals.abi, locals.top, ?_, locals.layout, (stat (by decide)).trans locals.noFiles,
    ⟨(sentinel 1729 (by decide) (by decide)).trans locals.sentinels.1,
     (sentinel 1217 (by decide) (by decide)).trans locals.sentinels.2⟩,
    locals.beforeChat.ofFields (stat (by decide)) (stat (by decide)) (stat (by decide)), pristine⟩
  · rw [show memLoad t.external (base + 8) 64 = _ from ptr]
    exact modeKept locals kept
  · rw [show memLoad t.external (base + 8) 64 = _ from ptr]
    exact locals.argvHigh
  · rw [keepList]
    exact locals.heap.kept kept (fun _ member => writesInside member)

theorem outputAndSettings {l H base} {s t : KernelState} (slot : ParsedSlot l ds H s)
    (kept : KeptBytes s.external t.external (writes base)) (clean : BuildTokenizerSampler.Pristine l t) :
    NoOutputYet l t ∧ t.external.hostFacts.settings = l.initial.external.hostFacts.settings := by
  have empty := clean.output
  obtain ⟨backing, eq⟩ := kept.eq
  refine ⟨⟨?_, by omega, by omega⟩, ?_⟩
  · change ((t.external.pipe? l.ports.sink).map _).getD [] = []
    rw [eq]
    exact slot.noOutput.sink
  · simpa only [eq] using slot.settings

theorem pathKept {H m m' base path name} (win : Llama2c.Calls.Window m (base + 968) 32712 56)
    (kept : KeptBytes m m' (writes base)) (h : ParsedPath H m base path name) :
    ParsedPath H m' base path name := by
  obtain ⟨read, slash, letter, zero, high, userLimit, apart⟩ := h
  have atBase : base.toNat ≤ path.toNat := by have := (baseBounds win).2.1; omega
  have byte (i : Nat) (small : i < 8) :
      memLoad m' (path + BitVec.ofNat 64 i) 8 = memLoad m (path + BitVec.ofNat 64 i) 8 := by
    have addr := toNat_add_ofNat read.1 small
    apply loadAbove win kept <;> rw [addr] <;> have := read.1 <;> omega
  exact ⟨kept.readable read, (by simpa using byte 0 (by decide) : memLoad m' path 8 = memLoad m path 8).trans slash,
    (byte 1 (by decide)).trans letter, (byte 2 (by decide)).trans zero, high, userLimit, apart⟩

/-- At reader entry RDI points to the original readable model path. The tokenizer
    pointer in main's frame and its three pathname bytes also survive all pushes. -/
theorem readerPaths {l H s c} (slot : ParsedSlot l ds H s) (entry : ReaderEntry s c) :
    ParsedPath H (Calls.Transformer.pushed c) (reg s .rsp) (word (Calls.Transformer.readArgs c.args) 7) 109 ∧
    ParsedPath H (Calls.Transformer.pushed c) (reg s .rsp)
      (memLoad (Calls.Transformer.pushed c) (reg s .rsp + 16) 64) 116 := by
  let base := reg s .rsp
  have win : Llama2c.Calls.Window s.external (base + 968) 32712 56 := slot.heap.window
  have read := win.readAt (k := 952) (n := 8) (by decide) (by decide)
  change Readable s.external (base + 968 - 952) 8 at read
  rw [show base + 968 - 952 = base + 16 by bv_normalize] at read
  have bounds := baseBounds win
  have bound : base.toNat + 968 ≤ Memory.userLimit := by
    rw [bounds.2.1]
    exact Nat.le_trans (Nat.le_add_right _ 56) win.high
  have localAddr : (base + 16).toNat = base.toNat + 16 :=
    toNat_add_ofNat (n := 968) bound (by decide)
  have ptr := loadAbove (bits := 64) win entry.stores (a := base + 16)
    (by rw [localAddr]; omega) read.1
  rw [entry.pathname, ptr]
  exact ⟨pathKept win entry.stores slot.checkpoint, pathKept win entry.stores slot.tokenizer⟩

end ProvableZdr.Llama2c.Composition.TransformerEnter

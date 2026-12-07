import ProvableZdr.Llama2c.Basic.Ranges
import ProvableZdr.Basic
import ProvableZdr.Llama2c.Img.Instrs
import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.VM.CallSteps
import X86Proofs.Lift.Generated.Values

/-!
# Shared framework for `llama2.c` (`runq`) function contracts

House-style vocabulary adapted from `ProvableZdr.EngineProof.{VM, PutHex, Mem, Within, Steps, Frame}` to
dynamically allocated memory (arbitrary injective readable/writable ranges rather than a single
fixed `.bss` segment), running directly on `ProvableZdr.Llama2c.Img` lifted from `runq`.
-/

namespace ProvableZdr.Llama2c

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open Prelude.Execution.CallingConvention (mxcsrControlBits)

/-! ## Image lookups and level-1 lockstep -/

/-- The LinuxUser VM running the lifted runq image. -/
noncomputable abbrev vm : X86Proofs.DecisionSemantics Decision Event := linuxUserVM image instrs.knows

/-- Level 1: the machine refines the VM and agrees with it. -/
theorem refines : RunsAgree image instrs.knows instrs.lifting := level1

theorem func_sample_mult : image.func "sample_mult" = some (Fn.sample_mult.ir place_sample_mult) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.sample_mult.fn, place_sample_mult⟩)
    (i := entries.findIdx (fun e => e.fn.name == "sample_mult")) rfl

set_option maxRecDepth 8192 in
theorem func_memcpy : image.func "memcpy" = some (Fn.memcpy.ir place_memcpy) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.memcpy.fn, place_memcpy⟩)
    (i := entries.findIdx (fun e => e.fn.name == "memcpy")) rfl

set_option maxRecDepth 8192 in
theorem func_cycle : image.func "cycle" = some (Fn.cycle.ir place_cycle) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.cycle.fn, place_cycle⟩)
    (i := entries.findIdx (fun e => e.fn.name == "cycle")) rfl

theorem image_code : image.code = code := rfl

/-! ## Registers, ABI frame, and calls -/

abbrev Regs := CFG.Values Value Reg.count

/-- Register `i` as a 64-bit word. -/
def word (v : Regs) (i : Nat) (h : i < Reg.count := by decide) : BitVec 64 :=
  v[i].get 64

/-- The non-GPR control state preserved by the System V ABI: FS base and MXCSR control bits (6–15). -/
@[simp] def savedControls (v : Regs) : BitVec 64 × BitVec 10 :=
  (v[53].get 64, mxcsrControlBits (v[39].get 32))

/-- The six SIMD exception masks required at SSE block entries (MXCSR bits 7–12 all 1). -/
def MxcsrMasked (v : Regs) : Prop :=
  (v[39].get 32).extractLsb' 7 6 = 63

theorem MxcsrMasked.of_saved {v w : Regs}
    (h : savedControls w = savedControls v) (hm : MxcsrMasked v) : MxcsrMasked w := by
  have masks (x : BitVec 32) : (mxcsrControlBits x).extractLsb' 1 6 = x.extractLsb' 7 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [mxcsrControlBits, hi, show 1 + i < 10 by omega, show 6 + (1 + i) = 7 + i by omega]
  exact (masks _).symm.trans ((congrArg (fun x => x.2.extractLsb' 1 6) h).trans
    ((masks _).trans hm))

theorem savedControls_of_eq {v w : Regs}
    (h53 : w[53].get 64 = v[53].get 64)
    (h39 : mxcsrControlBits (w[39].get 32) = mxcsrControlBits (v[39].get 32)) :
    savedControls w = savedControls v :=
  Prod.ext h53 h39

theorem savedControls_mxOr {v w : Regs} {flags : BitVec 6}
    (h53 : w[53] = v[53]) (h39 : w[39] = ⟨32, mxOr (Value.get 32 v[39]) flags⟩) :
    savedControls w = savedControls v := by
  refine savedControls_of_eq (congrArg (Value.get 64) h53) ?_
  rw [h39]
  simp only [Value.get, BitVec.setWidth_eq, mxcsrControlBits_mxOr]

theorem savedControls_mxOr2 {v w : Regs} {f1 f2 : BitVec 6}
    (h53 : w[53] = v[53]) (h39 : w[39] = ⟨32, mxOr (mxOr (Value.get 32 v[39]) f1) f2⟩) :
    savedControls w = savedControls v := by
  refine savedControls_of_eq (congrArg (Value.get 64) h53) ?_
  rw [h39]
  simp only [Value.get, BitVec.setWidth_eq, mxcsrControlBits_mxOr]

/-- RBX, RBP, R12–R15, FS base, and MXCSR control bits preserved. -/
def CalleeSavedKept (v v' : Regs) : Prop :=
  word v' 3 = word v 3 ∧ word v' 5 = word v 5 ∧ word v' 12 = word v 12 ∧ word v' 13 = word v 13 ∧
    word v' 14 = word v 14 ∧ word v' 15 = word v 15 ∧ savedControls v' = savedControls v

theorem CalleeSavedKept.refl (v : Regs) : CalleeSavedKept v v :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CalleeSavedKept.trans {v₁ v₂ v₃ : Regs}
    (h₁ : CalleeSavedKept v₁ v₂) (h₂ : CalleeSavedKept v₂ v₃) : CalleeSavedKept v₁ v₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.1.trans h₁.2.2.2.2.2.1,
    h₂.2.2.2.2.2.2.trans h₁.2.2.2.2.2.2⟩

theorem CalleeSavedKept.masked {v w : Regs}
    (h : CalleeSavedKept v w) (hm : MxcsrMasked v) : MxcsrMasked w :=
  hm.of_saved h.2.2.2.2.2.2

/-- RSP, callee-saved registers, FS base, and MXCSR control bits kept across a block. -/
def Keep (v v' : Regs) : Prop :=
  v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[5] = v[5] ∧ v'[12] = v[12] ∧ v'[13] = v[13] ∧
    v'[14] = v[14] ∧ v'[15] = v[15] ∧ savedControls v' = savedControls v

theorem Keep.refl (v : Regs) : Keep v v := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keep.trans {v₁ v₂ v₃ : Regs} (h₁ : Keep v₁ v₂) (h₂ : Keep v₂ v₃) : Keep v₁ v₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.1.trans h₁.2.2.2.2.2.1,
    h₂.2.2.2.2.2.2.1.trans h₁.2.2.2.2.2.2.1, h₂.2.2.2.2.2.2.2.trans h₁.2.2.2.2.2.2.2⟩

/-- A function's activation: its registers and memory at entry. -/
structure Call where
  args : Regs
  mem : KernelData

def Call.rsp (c : Call) : BitVec 64 := word c.args 4
def Call.ret (c : Call) : BitVec 64 := memLoad c.mem c.rsp 64
def Call.Holds (c : Call) (args : Regs) (m : KernelData) : Prop := args = c.args ∧ m = c.mem
def Call.Returnable (c : Call) : Prop := Readable c.mem c.rsp 8 ∧ c.ret.toNat < Memory.userLimit
def Call.Returns (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  o.tag = some ⟨64, c.ret⟩ ∧ word o.values 4 = c.rsp + 8 ∧ CalleeSavedKept c.args o.values

theorem leaf_returns {c : Call} {v : Regs}
    {o : CFG.Output Value KernelData Reg.count} (hk : Keep c.args v) (hstore : o.store = c.mem)
    (htag : o.tag = some ⟨64, memLoad c.mem (Value.get 64 v[4]) 64⟩)
    (h4 : Value.get 64 o.values[4] = Value.get 64 v[4] + 8)
    (h3 : o.values[3] = v[3]) (h5 : o.values[5] = v[5]) (h12 : o.values[12] = v[12])
    (h13 : o.values[13] = v[13]) (h14 : o.values[14] = v[14]) (h15 : o.values[15] = v[15])
    (h53 : savedControls o.values = savedControls v) :
    c.Returns o ∧ o.store = c.mem := by
  obtain ⟨k3, k4, k5, k12, k13, k14, k15, k53⟩ := hk
  refine ⟨⟨?_, ?_, ?_⟩, hstore⟩
  · rw [htag, k4]; rfl
  · rw [word, h4, k4]; rfl
  · simp only [CalleeSavedKept, word]
    rw [h3, h5, h12, h13, h14, h15, h53, k3, k5, k12, k13, k14, k15, k53]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Byte- and cell-level memory footprint (`KeptBytes`) -/

theorem Apart.of_space' {m₀ m : KernelData} (hs : Memory.space m = Memory.space m₀)
    {a b : BitVec 64} {n k : Nat} (h : Apart m₀ a n b k) : Apart m a n b k := by
  unfold Apart; rw [hs]; exact h

theorem Accessible.of_space' {m₀ m : KernelData} (hs : Memory.space m = Memory.space m₀)
    {access : X86.Helpers.Memory_Access_Type} {a : BitVec 64} {n : Nat}
    (h : Accessible access m₀ a n) : Accessible access m a n := by
  intro i hi; rw [hs]; exact h i hi

/-- Distinct addresses resolve to distinct backing bytes everywhere in the current space. -/
def AllInjective (m : KernelData) : Prop := Injective m (fun _ => True)

theorem AllInjective.of_space {m₀ m : KernelData} (hs : Memory.space m = Memory.space m₀)
    (h : AllInjective m₀) : AllInjective m := by
  unfold AllInjective Injective at *; rw [hs]; exact h

theorem AllInjective.apart {m : KernelData} (h : AllInjective m)
    {a b : BitVec 64} {n k : Nat} (ha : a.toNat + n ≤ Memory.userLimit)
    (hb : b.toNat + k ≤ Memory.userLimit) (hap : NumDisjoint (a, n) (b, k)) :
    Apart m a n b k :=
  Injective.apart h ha hb (fun _ _ => trivial) (fun _ _ => trivial) hap

theorem writable_memStore_iff {code : CodeMap} {m : KernelData} {a b : BitVec 64} {len n : Nat}
    (v : BitVec n) : Writable code (memStore m b v) a len ↔ Writable code m a len := by
  unfold Writable Apart Accessible; rw [space_memStore]

theorem readable_memStore_iff {m : KernelData} {a b : BitVec 64} {len n : Nat}
    (v : BitVec n) : Readable (memStore m b v) a len ↔ Readable m a len := by
  unfold Readable Accessible; rw [space_memStore]

theorem read_memStore_of_not (mem : KernelData) (b : BitVec 64) {n : Nat} (v : BitVec n)
    {p o : Nat} (ho : o < BackingStore.pageSize)
    (h : ∀ j < n / 8, Memory.location (Memory.space mem) (b + BitVec.ofNat 64 j).toNat ≠
      some (p, o)) :
    (memStore mem b v).backing.read p o = mem.backing.read p o := by
  have hcell := memStore_cellByte mem b v
    (⟨p, ⟨o, ho⟩⟩ : BackingStore.PageId × Fin BackingStore.pageSize) (by
      rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
      exact h j hj hx)
  simpa [MemoryLayout.cellByte] using hcell

/-- Byte- and cell-level memory footprint: only `backing` changed, every byte apart from `writes`
is unchanged, `backing.nextPage` is unchanged, and every backing cell that no byte of `writes`
resolves to (including file-system pages for confinement) is unchanged. -/
structure KeptBytes (m₀ m : KernelData) (writes : List Range) : Prop where
  eq : ∃ backing, m = { m₀ with backing := backing }
  bytes : ∀ a : BitVec 64, a.toNat < Memory.userLimit → (∀ w ∈ writes, Apart m₀ a 1 w.1 w.2) →
    memByte m a = memByte m₀ a
  nextPage : m.backing.nextPage = m₀.backing.nextPage
  cells : ∀ p o, o < BackingStore.pageSize →
    (∀ w ∈ writes, ∀ j < w.2,
      Memory.location (Memory.space m₀) (w.1 + BitVec.ofNat 64 j).toNat ≠ some (p, o)) →
    m.backing.read p o = m₀.backing.read p o

theorem KeptBytes.space {m₀ m : KernelData} {W : List Range} (h : KeptBytes m₀ m W) :
    Memory.space m = Memory.space m₀ := by
  obtain ⟨backing, rfl⟩ := h.1; rfl

theorem KeptBytes.refl (m : KernelData) (W : List Range) : KeptBytes m m W :=
  ⟨⟨m.backing, rfl⟩, fun _ _ _ => rfl, rfl, fun _ _ _ _ => rfl⟩

theorem KeptBytes.readable {m₀ m : KernelData} {W : List Range} (h : KeptBytes m₀ m W)
    {a : BitVec 64} {n : Nat} (hr : Readable m₀ a n) : Readable m a n :=
  ⟨hr.1, Accessible.of_space' h.space hr.2⟩

theorem KeptBytes.writable {m₀ m : KernelData} {W : List Range} (h : KeptBytes m₀ m W)
    {code : CodeMap} {a : BitVec 64} {n : Nat} (hw : Writable code m₀ a n) : Writable code m a n :=
  ⟨hw.1, Accessible.of_space' h.space hw.2.1, fun x hx => Apart.of_space' h.space (hw.2.2 x hx)⟩

theorem KeptBytes.load {m₀ m : KernelData} {W : List Range} (h : KeptBytes m₀ m W)
    {a : BitVec 64} {n : Nat} (hlow : a.toNat + n / 8 ≤ Memory.userLimit)
    (hap : ∀ w ∈ W, Apart m₀ a (n / 8) w.1 w.2) : memLoad m a n = memLoad m₀ a n := by
  apply memLoad_congr
  intro i hi
  have hai : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat hlow hi
  refine h.2 _ (by omega) fun w hw => ?_
  intro i' hi' j hj cell hcell
  have h0 : i' = 0 := by omega
  subst h0
  exact hap w hw i hi j hj cell (by simpa using hcell)

theorem KeptBytes.load_disj {m₀ m : KernelData} {W : List Range} (hinj : AllInjective m₀)
    (h : KeptBytes m₀ m W) {a : BitVec 64} {n : Nat} (hlow : a.toNat + n / 8 ≤ Memory.userLimit)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (a, n / 8) w) :
    memLoad m a n = memLoad m₀ a n :=
  h.load hlow fun w hw => hinj.apart hlow (hW w hw).1 (hW w hw).2

theorem location_ne_of_sub {sp : AddressSpace} {p o : Nat} {w w' : Range}
    (h1 : w.1.toNat ≤ w'.1.toNat) (h2 : w'.1.toNat + w'.2 ≤ w.1.toNat + w.2)
    (h3 : w.1.toNat + w.2 ≤ Memory.userLimit)
    (hno : ∀ j < w.2, Memory.location sp (w.1 + BitVec.ofNat 64 j).toNat ≠ some (p, o)) :
    ∀ j < w'.2, Memory.location sp (w'.1 + BitVec.ofNat 64 j).toNat ≠ some (p, o) := by
  intro j hj
  have e1 : (w'.1 + BitVec.ofNat 64 j).toNat = w'.1.toNat + j :=
    toNat_add_ofNat (n := w'.2) (by omega) hj
  have e2 : (w.1 + BitVec.ofNat 64 (w'.1.toNat - w.1.toNat + j)).toNat =
      w.1.toNat + (w'.1.toNat - w.1.toNat + j) := toNat_add_ofNat h3 (by omega)
  have := hno (w'.1.toNat - w.1.toNat + j) (by omega)
  rwa [e2, show w.1.toNat + (w'.1.toNat - w.1.toNat + j) = w'.1.toNat + j by omega, ← e1] at this

theorem KeptBytes.store (m : KernelData) (b : BitVec 64) {n : Nat} (v : BitVec n) :
    KeptBytes m (memStore m b v) [(b, n / 8)] :=
  ⟨memStore_kernel_eq m b v, fun _ ha hap =>
    memByte_memStore_apart_kernel m v ha (hap (b, n / 8) (List.mem_singleton_self _)),
    nextPage_memStore m b v, fun _ _ ho hno =>
      read_memStore_of_not m b v ho (hno (b, n / 8) (List.mem_singleton_self _))⟩

theorem KeptBytes.absorb {m₀ m m' : KernelData} {W W' : List Range} (h : KeptBytes m₀ m W)
    (h' : KeptBytes m m' W')
    (hsub : ∀ w' ∈ W', ∃ w ∈ W, w.1.toNat ≤ w'.1.toNat ∧ w'.1.toNat + w'.2 ≤ w.1.toNat + w.2 ∧
      w.1.toNat + w.2 ≤ Memory.userLimit) :
    KeptBytes m₀ m' W :=
  ⟨by obtain ⟨b₁, rfl⟩ := h.1; obtain ⟨b₂, rfl⟩ := h'.1; exact ⟨b₂, rfl⟩,
    fun x hx hap => by
      rw [h'.2 x hx fun w' hw' => by
        obtain ⟨w, hw, h1, h2, h3⟩ := hsub w' hw'
        exact Apart.of_space' h.space ((hap w hw).sub h3 h1 h2), h.2 x hx hap],
    by rw [h'.nextPage, h.nextPage],
    fun p o ho hno => by
      rw [h'.cells p o ho fun w' hw' => by
        obtain ⟨w, hw, h1, h2, h3⟩ := hsub w' hw'
        rw [h.space]; exact location_ne_of_sub h1 h2 h3 (hno w hw), h.cells p o ho hno]⟩

theorem KeptBytes.extend {m₀ m m' : KernelData} {W : List Range} {b : BitVec 64} {k : Nat}
    (h : KeptBytes m₀ m W) (h' : KeptBytes m m' [(b, k)]) {a : BitVec 64} {n : Nat}
    (hw : (a, n) ∈ W) (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + k ≤ a.toNat + n)
    (h3 : a.toNat + n ≤ Memory.userLimit) : KeptBytes m₀ m' W :=
  h.absorb h' fun w' hw' => by
    rw [List.mem_singleton] at hw'; subst hw'; exact ⟨_, hw, h1, h2, h3⟩

theorem KeptBytes.trans {m₀ m₁ m₂ : KernelData} {W W' : List Range} (h₁ : KeptBytes m₀ m₁ W)
    (h₂ : KeptBytes m₁ m₂ W') : KeptBytes m₀ m₂ (W ++ W') :=
  ⟨by obtain ⟨b₁, rfl⟩ := h₁.1; obtain ⟨b₂, rfl⟩ := h₂.1; exact ⟨b₂, rfl⟩,
    fun a ha hap => by
      rw [h₂.2 a ha fun w hw => Apart.of_space' h₁.space (hap w (List.mem_append_right _ hw)),
        h₁.2 a ha fun w hw => hap w (List.mem_append_left _ hw)],
    by rw [h₂.nextPage, h₁.nextPage],
    fun p o ho hno => by
      rw [h₂.cells p o ho fun w hw => by rw [h₁.space]; exact hno w (List.mem_append_right _ hw),
        h₁.cells p o ho fun w hw => hno w (List.mem_append_left _ hw)]⟩

theorem load_store_apart {m₀ m : KernelData} (hinj : AllInjective m₀)
    (hs : Memory.space m = Memory.space m₀) {a b : BitVec 64} {n k : Nat} {v : BitVec k}
    (ha : a.toNat + n / 8 ≤ Memory.userLimit) (hb : b.toNat + k / 8 ≤ Memory.userLimit)
    (hap : NumDisjoint (a, n / 8) (b, k / 8)) :
    memLoad (memStore m b v) a n = memLoad m a n :=
  memLoad_memStore_apart_kernel m v ha ((hinj.of_space hs).apart ha hb hap)

theorem rsp_sub_toNat {a : BitVec 64} {k : Nat} (h : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

/-! ## Counted executions (`ExecWithin`, `SatisfiesWithin`, `StepsLe`) -/

def ExecWithin (img : Image KernelData) (B : Nat) (t : Thread KernelData)
    (o : CFG.Output Value KernelData Reg.count) : Prop :=
  ∃ k u, k ≤ B ∧ StepsN img k t u ∧ u.step img = .done o

def SatisfiesWithin (img : Image KernelData) (f : Sym) (S : FnSpec KernelData)
    (B : S.Ctx → Nat) : Prop :=
  ∀ c args m, S.pre c args m →
    ∃ t o, Thread.enterFn img f args m [] = some t ∧ ExecWithin img (B c) t o ∧ S.post c o

def StepsLe (img : Image KernelData) (n : Nat) (t u : Thread KernelData) : Prop :=
  ∃ k, k ≤ n ∧ StepsN img k t u

theorem ExecWithin.mono {img : Image KernelData} {B B' : Nat} {t : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count} (h : ExecWithin img B t o) (hB : B ≤ B') :
    ExecWithin img B' t o := by
  obtain ⟨k, u, hk, hs, hu⟩ := h
  exact ⟨k, u, by omega, hs, hu⟩

theorem ExecWithin.done {img : Image KernelData} {F : Func KernelData} {t : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count} (hF : img.func t.fn = some F)
    (h : t.blockStep img = .done o) :
    ExecWithin img ((F.counts t.label).length - t.index) t o := by
  obtain ⟨k, u, hk, hs, hu⟩ := stepsN_blockStep t hF
  exact ⟨k, u, hk, hs, hu.trans h⟩

theorem ExecWithin.doneAt {img : Image KernelData} {F : Func KernelData} {f : Sym} {b : Nat}
    {args : Regs} {body : Body KernelData} {m : KernelData}
    {stack : List (Frame KernelData)} {o : CFG.Output Value KernelData Reg.count} {n : Nat}
    (hF : img.func f = some F)
    (h : (⟨f, b, 0, ⟨args, body, m⟩, stack⟩ : Thread KernelData).blockStep img = .done o)
    (hn : (F.counts b).length ≤ n) : ExecWithin img n ⟨f, b, 0, ⟨args, body, m⟩, stack⟩ o :=
  (ExecWithin.done hF h).mono (by show (F.counts b).length - 0 ≤ n; omega)

theorem ExecWithin.next {img : Image KernelData} {F : Func KernelData} {t u : Thread KernelData}
    {B : Nat} {o : CFG.Output Value KernelData Reg.count} (hF : img.func t.fn = some F)
    (h : t.blockStep img = .next u) (hu : ExecWithin img B u o) :
    ExecWithin img (max 1 ((F.counts t.label).length - t.index) + B) t o := by
  obtain ⟨k, w, hk, hs, hw⟩ := hu
  exact ⟨max 1 ((F.counts t.label).length - t.index) + k, w, by omega,
    (StepsN.of_blockStep hF h).trans hs, hw⟩

theorem ExecWithin.step {img : Image KernelData} {F : Func KernelData} {f : Sym} {b : Nat}
    {cur : CFG.Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    {stack : List (Frame KernelData)} {u : Thread KernelData}
    {B N : Nat} {o : CFG.Output Value KernelData Reg.count} (hF : img.func f = some F)
    (hN : (F.counts b).length ≤ N) (h1 : 1 ≤ N)
    (h : (⟨f, b, 0, cur, stack⟩ : Thread KernelData).blockStep img = .next u)
    (hu : ExecWithin img B u o) : ExecWithin img (N + B) ⟨f, b, 0, cur, stack⟩ o :=
  (ExecWithin.next hF h hu).mono (Nat.add_le_add_right (Nat.max_le.2 ⟨h1, hN⟩) B)

theorem StepsLe.block {img : Image KernelData} {F : Func KernelData} {t u : Thread KernelData}
    {n : Nat} (hF : img.func t.fn = some F) (hs : t.blockStep img = .next u)
    (hn : max 1 ((F.counts t.label).length - t.index) ≤ n) : StepsLe img n t u :=
  ⟨_, hn, StepsN.of_blockStep hF hs⟩

theorem StepsLe.blockAt {img : Image KernelData} {F : Func KernelData} {f : Sym} {b : Nat}
    {args : Regs} {body : Body KernelData} {m : KernelData}
    {stack : List (Frame KernelData)} {u : Thread KernelData} {n : Nat}
    (hF : img.func f = some F)
    (hs : (⟨f, b, 0, ⟨args, body, m⟩, stack⟩ : Thread KernelData).blockStep img = .next u)
    (hn : max 1 (F.counts b).length ≤ n) : StepsLe img n ⟨f, b, 0, ⟨args, body, m⟩, stack⟩ u :=
  StepsLe.block hF hs hn

theorem StepsLe.refl (img : Image KernelData) (t : Thread KernelData) : StepsLe img 0 t t :=
  ⟨0, Nat.le_refl _, .zero _⟩

theorem StepsLe.trans {img : Image KernelData} {t u w : Thread KernelData} {n m : Nat}
    (h₁ : StepsLe img n t u) (h₂ : StepsLe img m u w) : StepsLe img (n + m) t w := by
  obtain ⟨k₁, hk₁, s₁⟩ := h₁
  obtain ⟨k₂, hk₂, s₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, s₁.trans s₂⟩

theorem StepsLe.mono {img : Image KernelData} {t u : Thread KernelData} {n m : Nat}
    (h : StepsLe img n t u) (hnm : n ≤ m) : StepsLe img m t u := by
  obtain ⟨k, hk, s⟩ := h
  exact ⟨k, by omega, s⟩

theorem StepsLe.exec {img : Image KernelData} {t u : Thread KernelData} {n B : Nat}
    {o : CFG.Output Value KernelData Reg.count} (h : StepsLe img n t u)
    (he : ExecWithin img B u o) : ExecWithin img (n + B) t o := by
  obtain ⟨k, hk, s⟩ := h
  obtain ⟨k', w, hk', s', hw⟩ := he
  exact ⟨k + k', w, by omega, s.trans s', hw⟩

theorem step_done_withStack {img : Image KernelData} {u : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count}
    (h : u.step img = .done o) (s : List (Frame KernelData)) :
    u.stack = [] ∧ (u.withStack s).step img = Thread.ret img s o := by
  obtain ⟨F, hF⟩ := Thread.step_func h (by simp)
  by_cases inside : u.index + 1 < (F.counts u.label).length
  · rw [Thread.step_inside hF inside] at h
    cases hadv : u.cursor.advance (dialect img.code) (F.counts u.label)[u.index] with
    | none => rw [hadv] at h; cases h
    | some c => rw [hadv] at h; cases h
  · rw [Thread.step_last hF inside] at h
    obtain ⟨hs, htr⟩ := Thread.transfer_eq_done h
    refine ⟨hs, ?_⟩
    rw [Thread.step_last (t := u.withStack s) hF inside]
    simp only [Thread.withStack_cursor, Thread.withStack_fn, Thread.withStack_label,
      Thread.withStack_stack, htr, Thread.transfer_returned]

theorem ExecWithin.under {img : Image KernelData} {B : Nat} {t : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count} (h : ExecWithin img B t o) (ht : t.stack = [])
    (s : List (Frame KernelData)) :
    ∃ k u, k ≤ B ∧ StepsN img k (t.withStack s) u ∧ u.step img = Thread.ret img s o := by
  obtain ⟨k, u, hk, hs, hu⟩ := h
  obtain ⟨hus, hret⟩ := step_done_withStack hu s
  have := hs.append s
  rw [ht, List.nil_append, hus, List.nil_append] at this
  exact ⟨k, u.withStack s, hk, this, hret⟩

theorem SatisfiesWithin.under {img : Image KernelData} {g : Sym} {S : FnSpec KernelData}
    {B : S.Ctx → Nat} (hg : SatisfiesWithin img g S B) {c : S.Ctx} {args : Regs}
    {m : KernelData} (hpre : S.pre c args m) (s : List (Frame KernelData)) :
    ∃ o, S.post c o ∧ ∃ t k u, Thread.enterFn img g args m s = some t ∧ k ≤ B c ∧
      StepsN img k t u ∧ u.step img = Thread.ret img s o := by
  obtain ⟨t, o, hent, hexec, hpost⟩ := hg c args m hpre
  obtain ⟨k, u, hk, hs, hu⟩ := hexec.under (Thread.enterFn_stack_eq hent) s
  refine ⟨o, hpost, t.withStack s, k, u, ?_, hk, hs, hu⟩
  rw [Thread.enterFn_stack (stack := []) s, hent]
  rfl

theorem StepsLe.call {img : Image KernelData} {g : Sym} {S : FnSpec KernelData}
    {Bg : S.Ctx → Nat} (hg : SatisfiesWithin img g S Bg) {F : Func KernelData}
    {t : Thread KernelData} {k : Nat} {guard : Option Value} {c : S.Ctx}
    {args : Regs} {m : KernelData}
    (hF : img.func t.fn = some F)
    (hstep : t.blockStep img =
      .ofOption (Thread.enterFn img g args m (.call t.fn k guard :: t.stack)))
    (hpre : S.pre c args m) :
    ∃ o, S.post c o ∧ ∀ t', Frame.accepts guard o.tag = true →
      Thread.enter img t.fn k o.values o.store t.stack = some t' →
        StepsLe img (max 1 ((F.counts t.label).length - t.index) + (Bg c + 1)) t t' := by
  obtain ⟨o, hpost, tg, kg, u, hent, hkg, hs, hu⟩ := hg.under hpre (.call t.fn k guard :: t.stack)
  refine ⟨o, hpost, fun t' hacc hent' => ?_⟩
  have hblock : t.blockStep img = .next tg := by rw [hstep, hent]; rfl
  have hret : u.step img = .next t' := by
    rw [hu, Thread.ret_call_of_accepts hacc, hent']
    rfl
  exact ⟨max 1 ((F.counts t.label).length - t.index) + (kg + 1), by omega,
    (StepsN.of_blockStep hF hblock).trans (hs.trans (.succ hret (.zero _)))⟩

theorem ExecWithin.exec {img : Image KernelData} {B : Nat} {t : Thread KernelData}
    {o : CFG.Output Value KernelData Reg.count} (h : ExecWithin img B t o) :
    Thread.Exec img t o := by
  obtain ⟨k, u, -, hs, hu⟩ := h
  have hr : Thread.InstrReaches img t u := by
    clear hu
    induction hs with
    | zero => exact .refl _
    | succ h _ ih => exact .step h ih
  exact Thread.Exec.of_instr (Semantics.Reaches.exec hr (.ret hu))

theorem SatisfiesWithin.satisfies {img : Image KernelData} {f : Sym} {S : FnSpec KernelData}
    {B : S.Ctx → Nat} (h : SatisfiesWithin img f S B) : Satisfies img f S := by
  intro c args m hpre
  obtain ⟨t, o, hent, hw, hpost⟩ := h c args m hpre
  exact ⟨t, o, hent, ExecWithin.exec hw, hpost⟩

end ProvableZdr.Llama2c

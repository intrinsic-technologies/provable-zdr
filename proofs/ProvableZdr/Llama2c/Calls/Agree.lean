import ProvableZdr.Llama2c.Calls.FdopenHeap

/-!
# Memory that agrees outside a stack window

`Agree m m' rsp below above`: the same address space, and every load from a range numerically
outside the window `[rsp − below, rsp + above)` equal. Stores inside the window (`of_kept`) and
memory-keeping kernel steps (`of_same`) give it; it carries the `"rb"` literals (`literals`).

`fdopenAgree`: the caller's memory agrees with `__fdopen`'s entry memory inside `fopen`, so
`Fdopen.Ready.entry` follows from the caller's window and literals (`fdopenEntry`).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

structure Agree (m m' : KernelData) (rsp : BitVec 64) (below above : Nat) : Prop where
  space : Memory.space m' = Memory.space m
  load : ∀ (b : BitVec 64) (n : Nat), Outside rsp below above b (n / 8) → memLoad m' b n = memLoad m b n

namespace Agree
variable {m m' m'' : KernelData} {rsp : BitVec 64} {below above : Nat}

theorem refl (m : KernelData) : Agree m m rsp below above := ⟨rfl, fun _ _ _ => rfl⟩

theorem trans (h : Agree m m' rsp below above) (h' : Agree m' m'' rsp below above) : Agree m m'' rsp below above :=
  ⟨h'.space.trans h.space, fun b n o => (h'.load b n o).trans (h.load b n o)⟩

theorem of_kept (w : Window m rsp below above) {W : List Range} (fr : KeptBytes m m' W)
    (inside : ∀ x ∈ W, InWindow rsp below above x) : Agree m m' rsp below above :=
  ⟨fr.space, fun _ _ o => w.loadOut fr inside o⟩

theorem of_same (s : SameMem m m') : Agree m m' rsp below above := ⟨s.mspace, fun b n _ => s.load b n⟩

theorem readable (h : Agree m m' rsp below above) {a : BitVec 64} {n : Nat} (r : Readable m a n) : Readable m' a n :=
  ⟨r.1, Accessible.of_space' h.space r.2⟩

theorem window (h : Agree m m' rsp below above) (w : Window m rsp below above) : Window m' rsp below above :=
  w.of_space h.space

theorem literals (h : Agree m m' rsp below above) {mode : BitVec 64} (l : ModeSearch.Literals m mode)
    (table : Outside rsp below above ModeSearch.allowed 8) (str : Outside rsp below above mode 10) :
    ModeSearch.Literals m' mode := by
  have at_ (i : Nat) (hi : i < 10) : Outside rsp below above (mode + BitVec.ofNat 64 i) (8 / 8) := by
    have e := toNat_add_ofNat str.1 hi
    refine ⟨by rw [e]; have := str.1; omega, ?_⟩
    rw [e]; rcases str.2 with o | o <;> omega
  have t1 : Outside rsp below above ModeSearch.allowed (8 / 8) :=
    ⟨by have := table.1; omega, by rcases table.2 with o | o <;> omega⟩
  have m0 := at_ 0 (by decide); simp only [BitVec.add_zero] at m0
  exact ⟨h.readable l.tableRead, (h.load _ _ t1).trans l.tableHead, h.readable l.modeRead,
    (h.load _ _ m0).trans l.readMode, (h.load _ _ (at_ 1 (by decide))).trans l.binary,
    (h.load _ _ (at_ 2 (by decide))).trans l.nul⟩

end Agree

/-- The window seen from `rsp − d` covers the same numeric range. -/
theorem Outside.lower {rsp : BitVec 64} {below above d : Nat} (hd : d ≤ below) (low : below ≤ rsp.toNat)
    {b : BitVec 64} {len : Nat} (o : Outside rsp below above b len) :
    Outside (rsp - BitVec.ofNat 64 d) (below - d) (above + d) b len := by
  have e := rsp_sub_toNat (a := rsp) (k := d) (by omega)
  refine ⟨o.1, ?_⟩; rw [e]; rcases o.2 with h | h <;> omega

variable {a : Fopen.Context} {below above : Nat}

/-- The caller's memory agrees with `__fdopen`'s entry memory outside the window. -/
theorem fdopenAgree (w : Window a.caller.mem a.caller.rsp below above) (hb : 120 ≤ below) (top : 8 ≤ above)
    {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    Agree a.caller.mem inner.mem a.caller.rsp below above := by
  let c := a.caller
  have fr1 := save_kept c (OpenEntry.requestSpills c) c.mem
  have g1 := Agree.of_kept w fr1 (slotsIn c rfl (by omega) top _)
  have curI : (Fopen.input c).current = some tid := by
    obtain ⟨b, e⟩ := fr1.eq; change (save c _ c.mem).current = _; rw [e]; exact cur
  obtain ⟨s, -, -⟩ := reply r curI
  have g2 : Agree c.mem m c.rsp below above := g1.trans (Agree.of_same s)
  have w2 := g2.window w
  have sp6 : word v 4 - 8 = c.rsp - BitVec.ofNat 64 48 := by
    rw [saved.sp]; show c.rsp - BitVec.ofNat 64 40 - 8 = c.rsp - BitVec.ofNat 64 48; bv_omega
  have fr3 := KeptBytes.store m (word v 4 - 8) Fopen.normPC
  have g3 := g2.trans (Agree.of_kept w2 fr3 (by rw [sp6]; exact storeIn (by omega) top))
  have fr4 := KeptBytes.store (Fopen.spilled v m) (slot c (6 : Fopen.Slot)) Fopen.childPC
  have g4 := g3.trans (Agree.of_kept (g3.window w) fr4 (storeIn (k := 48) (by omega) top))
  rw [child.mem]; exact g4

/-- **`Fdopen.Ready.entry`** at `fopen`'s `__fdopen`: the layout of 10 slots at `c.rsp − 48`. -/
theorem fdopenEntry (w : Window a.caller.mem a.caller.rsp below above) (hb : 128 ≤ below) (top : 8 ≤ above)
    (lit : ModeSearch.Literals a.caller.mem (OpenEntry.mode a.caller))
    (table : Outside a.caller.rsp below above ModeSearch.allowed 8)
    (str : Outside a.caller.rsp below above (OpenEntry.mode a.caller) 10)
    {tid e v m inner} (cur : a.caller.mem.current = some tid)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) : OpenEntry.Entry inner := by
  have g := fdopenAgree w (by omega) top cur r saved child
  have wi := (g.window w).lower (d := 48) (by omega)
  have sp : inner.rsp = a.caller.rsp - BitVec.ofNat 64 48 := child.sp
  have low := w.low
  unfold OpenEntry.Entry
  rw [show OpenEntry.mode inner = OpenEntry.mode a.caller from child.ptr]
  exact layout wi inner sp rfl (by omega) (by omega) (g.literals lit table str)
    (table.lower (by omega) low) (str.lower (by omega) low)

end ProvableZdr.Llama2c.Calls

import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameMagicBytes
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkBytes
import ProvableZdr.Gate.Census.SpecialRows
import ProvableZdr.Gate.Contracts.Receive.MainRowsB

/-! # The read-section walk: parsing the header

The steps from `0x400b9e` (all eight header bytes read) to `0x400cdf` (the body loop's setup): the
magic check, the copy of the length word to `4(%rsp)`, the kind and length registers, the two
kind switches and the length check of each kind. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Contracts.Wire
open Sub.SealSite (Kept kept_of_effect regIx writesOnly)

/-! ### Width changes -/

theorem ofNat32_setWidth {x : Nat} (lt : x < 2^32) :
    (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ofNat64_setWidth (x : Nat) : (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ofNat8_setWidth (x : UInt8) :
    (BitVec.ofNat 8 x.toNat).setWidth 64 = BitVec.ofNat 64 x.toNat := by
  have := x.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The value of a 32-bit `lea` of a register plus a constant. -/
theorem lea32 (k c : Nat) :
    (((BitVec.ofNat 64 k + BitVec.ofNat 64 c).setWidth 32).setWidth 64).toNat =
      (k % 2^64 + c % 2^64) % 2^64 % 2^32 % 2^64 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]

/-! ### Rows that store one word -/

/-- The bytes a single store writes. -/
theorem store_bytes {e : X86Proofs.Effect} {a : BitVec 64} {n : Nat} {v : BitVec n}
    (writes : e.writes = [⟨(Operand.mem a : Operand n), v⟩]) {x : Nat × UInt8}
    (mem : x ∈ e.writes.flatMap writeBytes) :
    ∃ j < n / 8, x.1 = (a + BitVec.ofNat 64 j).toNat := by
  rw [writes] at mem
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, writeBytes, List.mem_map,
    List.mem_range] at mem
  obtain ⟨j, lt, rfl⟩ := mem
  exact ⟨j, lt, rfl⟩

/-- A row that stores one word inside `[lo, hi)`: every other byte is kept. -/
theorem storeRow {h : List Edge} {s u : KernelState} {i es} (row : GateEffectSite)
    (m : Control.MachineControl h s) (active : Control.selected s) (pc : s.RIP = row.pc)
    (step : Engine.step P s (.run i) = .next u es) {a : BitVec 64} {n : Nat} {v : BitVec n}
    (writes : (row.effect (attemptState s i.bits)).writes = [⟨(Operand.mem a : Operand n), v⟩])
    (lo hi : Nat)
    (range : ∀ j < n / 8,
      lo ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < hi) :
    (row.effect (attemptState s i.bits)).Holds s u ∧
    u.external = {s.external with backing := u.external.backing} ∧
    (∀ b, b < lo ∨ hi ≤ b → Control.gateByte u b = Control.gateByte s b) ∧
    (hi ≤ 0x5510dc ∨ 0x5510e0 ≤ lo →
      ∀ off, Receive.ModelFileReady s off → Receive.ModelFileReady u off) := by
  obtain ⟨eff, ext⟩ := WriteCensus.gateStepExactBacking row m active pc step
  refine ⟨eff, by rw [ext], fun b out => ?_, fun out off ready => ?_⟩
  · refine WriteCensus.gateByte_of_applyByteStores m active ext fun x mem eq => ?_
    obtain ⟨j, lt, at_⟩ := store_bytes writes mem
    have := range j lt
    omega
  · refine Receive.ModelFileReady.of_applyByteStores m active ext (fun x mem j lt eq => ?_) ready
    obtain ⟨k, ltk, at_⟩ := store_bytes writes mem
    have := range k ltk
    omega

/-! ### The length word at `4(%rsp)` -/

/-- The stored length word is zero exactly when the length is. -/
theorem word_zero_iff {h h0 hx : List Edge} {s : KernelState} {ctx : Ctx}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (rsp : s.regValue .rsp = 0x44bfa0) {hdr : ByteArray} (p : Parsed h0 hx s ctx hdr) :
    memLoad s.external (s.regValue .rsp + 4) 32 = 0 ↔ lenOf hdr = 0 := by
  have size := word_size p.size
  have load := load32 m active (a := 0x44bfa4) (by decide) (by decide) size p.word
  have lt := little_lt size
  rw [rsp, show (0x44bfa0 + 4 : BitVec 64) = 0x44bfa4 from rfl, load]
  unfold lenOf
  rw [fromBE_zero_iff size]
  constructor
  · intro z
    have nat := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat] at nat
    change _ = 0 at nat
    omega
  · intro z
    rw [z]
    rfl

theorem zf_of_not_jne {ctx : Ctx} (nt : ¬ Taken 5 ctx) :
    (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = true := by
  cases z : (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF with
  | true => rfl
  | false =>
    refine (nt ?_).elim
    change (!(StatusFlags.ofRFLAGS ctx.RFLAGS).ZF) = true
    rw [z]
    rfl

/-- A stored length word equal to `imm` is the length `bswap imm`. -/
theorem word_value {h h0 hx : List Edge} {s : KernelState} {ctx : Ctx}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (rsp : s.regValue .rsp = 0x44bfa0) {hdr : ByteArray} (p : Parsed h0 hx s ctx hdr)
    {imm : BitVec 32} {n : Nat} (eq : memLoad s.external (s.regValue .rsp + 4) 32 = imm)
    (val : (bswapSpec imm).toNat = n) : lenOf hdr = n := by
  have size := word_size p.size
  have load := load32 m active (a := 0x44bfa4) (by decide) (by decide) size p.word
  rw [rsp, show (0x44bfa0 + 4 : BitVec 64) = 0x44bfa4 from rfl, load] at eq
  have sw := bswap_little size
  rw [eq] at sw
  unfold lenOf
  rw [← val, sw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fromBE_lt size)]

/-- A length the monitor accepts for a kind in every phase. -/
theorem accepts_of {h0 : List Edge} {hdr : ByteArray} {t : UInt8} {n : Nat} (kind : kindOf hdr = t)
    (len : lenOf hdr = n) (ok : ∀ ph, lengthOk ph t n = true) : Accepts h0 hdr := by
  unfold Accepts
  rw [kind, len]
  exact ok _

/-- A WEIGHTS length outside the WEIGHTS phase. -/
theorem accepts_other {h0 : List Edge} {hdr : ByteArray} (kind : kindOf hdr = 3) (other : NotW h0)
    (len : lenOf hdr = 672016 ∨ lenOf hdr = 1048592) : Accepts h0 hdr := by
  unfold Accepts
  rw [kind]
  generalize hp : (monAt installed h0).session.phase = ph
  have nw : ∀ kw keys j, ph ≠ .weights kw keys j := fun kw keys j e => other kw keys j (hp.trans e)
  cases ph
  case weights kw keys j => exact absurd rfl (nw kw keys j)
  all_goals
    rcases len with e | e <;> rw [e] <;> rfl

/-- A WEIGHTS length in the WEIGHTS phase: the last chunk is shorter. -/
theorem accepts_weights {h0 : List Edge} {hdr : ByteArray} {kw keys} {j : Nat} (kind : kindOf hdr = 3)
    (phase : (monAt installed h0).session.phase = .weights kw keys j)
    (len : lenOf hdr = if j = 6828 then 672016 else 1048592) : Accepts h0 hdr := by
  unfold Accepts
  rw [kind, phase, len]
  by_cases last : j = 6828
  · subst last
    rfl
  · simp only [lengthOk, chunkSize, chunkCount, last, ↓reduceIte, beq_iff_eq]
    split <;> omega

/-- Only the two variable-length reply kinds accept an empty body. -/
theorem zero_kinds {p : Phase} {t : UInt8} (ok : lengthOk p t 0 = true) :
    t = 0x81 ∨ t = 0x84 := by
  unfold lengthOk at ok
  split at ok
  all_goals first
    | exact .inl rfl
    | exact .inr rfl
    | (simp at ok; done)
    | (split at ok <;> simp [chunkSize, chunkCount] at ok)

theorem not_jne_of_zf {ctx : Ctx} (z : (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = true) :
    ¬ Taken 5 ctx := by
  intro t
  change (!(StatusFlags.ofRFLAGS ctx.RFLAGS).ZF) = true at t
  rw [z] at t
  exact absurd t (by decide)

/-- A row that sets no flag keeps every jump condition. -/
theorem taken_keep {s u : KernelState} {cc : BitVec 4}
    (fl : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS) :
    Taken cc (cap u) ↔ Taken cc (cap s) := by
  change condHolds cc (StatusFlags.ofRFLAGS u.RFLAGS) = true ↔
    condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true
  rw [fl]

theorem WLast.keep {h0 : List Edge} {s u : KernelState} (last : WLast h0 (cap s))
    (fl : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS) : WLast h0 (cap u) := by
  obtain ⟨kw, keys, j, phase, iff⟩ := last
  exact ⟨kw, keys, j, phase, (taken_keep fl).trans iff⟩

/-! ### Switches -/

/-- An indexed jump: the clause of each table target, proved at the source, moves to the target. -/
theorem switchStep {h h' h0 : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs}
    {es : List Event} (j : GateJumpTable) (site : GateEffectSite)
    (spec : StepSpec j.pc (.ord .keep (.switch j))) (targets : List (Option Loc))
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = j.pc) (sess : Sess h h')
    (bound : (j.index s).toNat < j.count)
    (post : ∀ k < j.count, (j.index s).toNat = k → Post (targets.getD k none) h0 h s (cap s))
    (sitePc : site.pc = j.pc := by rfl)
    (table : ∀ k < j.count,
      locTable.lookup (rodataTarget (j.offset + 8 * k)).toNat = targets.getD k none := by
        decide +kernel)
    (ok : ∀ k < j.count, (targets.getD k none).all Loc.flagFree = true := by decide)
    (noMem : ∀ st, WriteCensus.effectNoMemWrites (site.effect st) = true := by intro _; rfl)
    (only : ∀ st d, writesOnly (site.effect st).components d = true := by intro _ _; rfl) :
    Mem s u ∧ Lands h0 h' u := by
  obtain ⟨_, _, _, target⟩ := spec inv active pc step
  obtain ⟨rip, _⟩ := target bound
  obtain ⟨eff, ext⟩ :=
    plain site inv.endpoint.refined.machine active (pc.trans sitePc.symm) step noMem
  have k1 : Kept .rsp s u := kept_of_effect eff (only _ _)
  have k2 : Kept .rax s u := kept_of_effect eff (only _ _)
  have regs : ∀ r, (cap u).get r = (cap s).get r := fun r => by
    by_cases e : r = .rsp
    · subst e
      exact k2.regs _ (by decide)
    · exact k1.regs r e
  exact ⟨Mem.of_ext ext,
    lands_of rip (table _ bound) (Post.move (ok _ bound) sess ext regs (post _ bound rfl))⟩

/-! ### The magic check -/

theorem s_b9e_magic : StepFrom 0x400b9e (some (.magic .raw)) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P0.row400b9e 0x400ba3 (some (.magic .high)) inv.endpoint.refined.machine
    active step pc fun eff ext => by
      obtain ⟨hdr, hd, _⟩ := c
      have rax : (cap u).get .rax = (memLoad s.external (s.regValue .rsp + 0xa) 8).setWidth 64 :=
        eff.writes
      refine ⟨hdr, hd.move sess ext, .inr ?_⟩
      change (cap u).get .rax = _
      rw [rax, rsp, show (0x44bfa0 + 0xa : BitVec 64) = 0x44bfaa from rfl,
        header_magic_high inv.endpoint.refined.machine active hd.size hd.buffer]

theorem s_ba3_magic : StepFrom 0x400ba3 (some (.magic .high)) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400ba3 0x400ba6 (some (.magic .shifted)) inv.endpoint.refined.machine
    active step pc fun eff ext => by
      obtain ⟨hdr, hd, known | high⟩ := c
      · exact ⟨hdr, hd.move sess ext, .inl known⟩
      have shifted : (cap u).get .rax = (((s.regValue .rax).setWidth 32 <<< 16).setWidth 64) := eff.writes
      change s.regValue .rax = _ at high
      refine ⟨hdr, hd.move sess ext, .inr ?_⟩
      change ((cap u).get .rax).setWidth 32 = _
      rw [shifted, high]
      simp

theorem s_ba6_magic : StepFrom 0x400ba6 (some (.magic .shifted)) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P0.row400ba6 0x400bab (some (.magic .pair)) inv.endpoint.refined.machine
    active step pc fun eff ext => by
      obtain ⟨hdr, hd, known | shifted⟩ := c
      · exact ⟨hdr, hd.move sess ext, .inl known⟩
      have rcx : (cap u).get .rcx = (memLoad s.external (s.regValue .rsp + 8) 16).setWidth 64 :=
        eff.writes
      have keep : Kept .rcx s u := kept_of_effect eff rfl
      refine ⟨hdr, hd.move sess ext, .inr ⟨memLoad s.external 0x44bfa8 16, ?_, ?_,
        header_magic_low inv.endpoint.refined.machine active hd.size hd.buffer⟩⟩
      · rw [rcx, rsp, show (0x44bfa0 + 8 : BitVec 64) = 0x44bfa8 from rfl]
        simp
      · rw [keep.get .rax (by decide)]
        exact shifted

theorem s_bab_magic : StepFrom 0x400bab (some (.magic .pair)) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400bab 0x400bad (some (.magic .joined)) inv.endpoint.refined.machine
    active step pc fun eff ext => by
      obtain ⟨hdr, hd, known | ⟨low, left, right, bytes⟩⟩ := c
      · exact ⟨hdr, hd.move sess ext, .inl known⟩
      have rcx : (cap u).get .rcx =
          ((s.regValue .rcx).setWidth 32 ||| (s.regValue .rax).setWidth 32).setWidth 64 := eff.writes
      refine ⟨hdr, hd.move sess ext, .inr ?_⟩
      intro value
      change ((cap u).get .rcx).setWidth 32 = 0x31475a at value
      change (s.regValue .rcx).setWidth 32 = _ at left
      change (s.regValue .rax).setWidth 32 = _ at right
      rw [rcx, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, left, right,
        BitVec.or_comm] at value
      obtain ⟨hi, lo⟩ := unpack_magic value
      obtain ⟨one, two⟩ := bytes lo
      refine ⟨one, two, UInt8.toNat_inj.mp ?_⟩
      have := congrArg BitVec.toNat hi
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hdr.get! 2).toNat_lt] using this

theorem s_bad_magic : StepFrom 0x400bad (some (.magic .joined)) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400bad 0x400bb3 (some (.magic .flags)) inv.endpoint.refined.machine
    active step pc fun eff ext => by
      obtain ⟨hdr, hd, known | joined⟩ := c
      · exact ⟨hdr, hd.move sess ext, .inl known⟩
      have flags : (StatusFlagsOutcome.ofStatusFlags
          (cmpSpec ((s.regValue .rcx).setWidth 32) (0x31475a : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, hd.move sess ext, .inr (fun nt => joined ((cmp_zf flags).mp (zf_of_not_jne nt)))⟩

theorem s_bb3_magic : StepFrom 0x400bb3 (some (.magic .flags)) :=
  fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 5 0xfffffded) 5 0x400bb3 none (some .header) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial) fun nt => by
      obtain ⟨hdr, hd, known | flags⟩ := c
      · exact ⟨hdr, hd, known⟩
      · exact ⟨hdr, hd, flags nt⟩


/-! ### The length and the kind -/

theorem s_bb9 : StepFrom 0x400bb9 (some .header) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P0.row400bb9 0x400bbd (some .lenWord) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, hd⟩ := c
      have rax : (cap u).get .rax =
          (memLoad s.external (s.regValue .rsp + 0xc) 32).setWidth 64 := eff.writes
      have word := header_word inv.endpoint.refined.machine active hd.size hd.buffer
      refine ⟨hdr, hd.move sess ext, ?_⟩
      rw [rax, rsp, show (0x44bfa0 + 0xc : BitVec 64) = 0x44bfac from rfl, word]
      exact ofNat32_setWidth (little_lt (word_size hd.size))

theorem s_bbd : StepFrom 0x400bbd (some .lenWord) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c => by
  obtain ⟨hdr, hd, raxS⟩ := c
  change s.regValue .rax = _ at raxS
  have m := inv.endpoint.refined.machine
  obtain ⟨eff, keep, away, files⟩ := storeRow F400980P0.row400bbd m active pc step
    (a := s.regValue .rsp + 4) (v := (s.regValue .rax).setWidth 32) rfl 0x44bfa4 0x44bfa8
    (by rw [rsp]; decide)
  have k : Kept .rsp s u := kept_of_effect eff rfl
  have word : memLoad u.external (s.regValue .rsp + 4) 32 = (s.regValue .rax).setWidth 32 :=
    eff.writes
  rw [rsp, show (0x44bfa0 + 4 : BitVec 64) = 0x44bfa4 from rfl, raxS, ofNat64_setWidth] at word
  refine ⟨⟨fun a st => away a (by rcases st with ⟨_, _⟩ | ⟨_, _⟩ <;> omega),
    files (by decide)⟩,
    lands_of (x := 0x400bc1) (ol := some .lenStored) (eff.rip.trans rfl) (by decide) ?_⟩
  refine ⟨hdr, ⟨⟨hd.size, hd.fed.move sess, ?_⟩, hd.magic⟩, word_stored m active keep (word_size hd.size) word,
    (k.get .rax (by decide)).trans raxS⟩
  refine Receive.bytesAt_of_gateByte_eq hd.buffer (by rw [hd.size]; decide) fun j _ =>
    away _ (.inr ?_)
  change 0x44bfa8 ≤ 0x44bfa8 + j
  omega

theorem s_bc1 : StepFrom 0x400bc1 (some .lenStored) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400bc1 0x400bc4 (some .lenSwap) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, hd, word, raxS⟩ := c
      change s.regValue .rax = _ at raxS
      have r14 : (cap u).get .r14 = ((s.regValue .rax).setWidth 32).setWidth 64 := eff.writes
      refine ⟨hdr, hd.move sess ext, bytesAt_ext ext word, ?_⟩
      rw [r14, raxS, ofNat64_setWidth]
      exact ofNat32_setWidth (little_lt (word_size hd.size))

theorem s_bc4 : StepFrom 0x400bc4 (some .lenSwap) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400bc4 0x400bc7 (some .lenDone) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, hd, word, r14S⟩ := c
      change s.regValue .r14 = _ at r14S
      have r14 : (cap u).get .r14 =
          (bswapSpec ((s.regValue .r14).setWidth 32)).setWidth 64 := eff.writes
      have size := word_size hd.size
      refine ⟨hdr, hd.move sess ext, bytesAt_ext ext word, ?_⟩
      rw [r14, r14S, ofNat64_setWidth, bswap_little size]
      exact ofNat32_setWidth (fromBE_lt size)

theorem s_bc7 : StepFrom 0x400bc7 (some .lenDone) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P0.row400bc7 0x400bcd (some .parsed) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, hd, word, r14S⟩ := c
      have k : Kept .r12 s u := kept_of_effect eff rfl
      have r12 : (cap u).get .r12 =
          (memLoad s.external (s.regValue .rsp + 0xb) 8).setWidth 64 := eff.writes
      have kind := header_kind inv.endpoint.refined.machine active hd.size hd.buffer
      refine ⟨hdr, hd.size, hd.fed.move sess, bytesAt_ext ext word,
        (k.get .r14 (by decide)).trans r14S, ?_, hd.magic⟩
      rw [r12, rsp, show (0x44bfa0 + 0xb : BitVec 64) = 0x44bfab from rfl, kind]
      exact ofNat8_setWidth _

/-! ### The kind switch of the request frames -/

theorem s_bcd : StepFrom 0x400bcd (some .parsed) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400bcd 0x400bd2 (some .opIndex) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p⟩ := c
      have k : Kept .rax s u := kept_of_effect eff rfl
      have rax : (cap u).get .rax =
          ((s.regValue .r12 + 0xffffffffffffffff).setWidth 32).setWidth 64 := eff.writes
      have r12 : s.regValue .r12 = BitVec.ofNat 64 (kindOf hdr).toNat := p.r12
      have small := (kindOf hdr).toNat_lt
      refine ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), ?_⟩
      rw [rax, r12, show (0xffffffffffffffff : BitVec 64) = BitVec.ofNat 64 18446744073709551615
        from rfl, lea32]
      omega

theorem s_bd2 : StepFrom 0x400bd2 (some .opIndex) := fun inv active step pc _ sess _ c =>
  keepRow F400980P0.row400bd2 .rsp 0x400bd5 .opIndex inv.endpoint.refined.machine active step pc sess c

theorem s_bd5 : StepFrom 0x400bd5 (some .opIndex) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc8 7 0x1a) 7 0x400bd5 (some .parsed) (some .opIndex) inv.endpoint.refined.machine
    active step pc sess (fun _ => by obtain ⟨hdr, p, _⟩ := c; exact ⟨hdr, p⟩) (fun _ => c)

/-- The switch on the request kind, under the bound on its index. -/
theorem s_bd7 {h h' h0 : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs}
    {es : List Event} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x400bd7) (sess : Sess h h')
    (bound : (s.regValue .rax).toNat < 6) (c : Clause .opIndex h0 h s (cap s)) :
    Mem s u ∧ Lands h0 h' u := by
  obtain ⟨hdr, p, idx⟩ := c
  change (s.regValue .rax).toNat = _ at idx
  have small := (kindOf hdr).toNat_lt
  refine switchStep .mainOp Receive.MainRows.site400bd7 SpecialRows.step400bd7
    [some (.kind 1), some (.kind 2), some (.kind 3), some (.kind 4), none, some (.kind 6)]
    inv active step pc sess bound fun k lt z => ?_
  change (s.regValue .rax).toNat = k at z
  have lt6 : k < 6 := lt
  have kn : (kindOf hdr).toNat = k + 1 := by omega
  match k, lt6, kn with
  | 0, _, kn => exact ⟨hdr, p, UInt8.toNat_inj.mp kn⟩
  | 1, _, kn => exact ⟨hdr, p, UInt8.toNat_inj.mp kn⟩
  | 2, _, kn => exact ⟨hdr, p, UInt8.toNat_inj.mp kn⟩
  | 3, _, kn => exact ⟨hdr, p, UInt8.toNat_inj.mp kn⟩
  | 4, _, _ => exact trivial
  | 5, _, kn => exact ⟨hdr, p, UInt8.toNat_inj.mp kn⟩
  | k + 6, lt6, _ => exact absurd lt6 (by omega)

/-- The length of an ATTEST frame: `cmpl $0x20000000,4(%rsp)`. -/
theorem s_bde : StepFrom 0x400bde (some (.kind 1)) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P0.row400bde 0x400be6 (some .lenJe) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec
          (memLoad s.external (s.regValue .rsp + 4) 32) (0x20000000 : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), fun t =>
        accepts_of (n := 32) kind (word_value inv.endpoint.refined.machine active rsp p
          ((cmp_zf al).mp t) (by decide)) fun _ => rfl⟩

/-- A length check's `je`: taken, the monitor accepts the length. -/
theorem lenJeStep {h h' h0 : List Edge} {s u : KernelState} {i es} (f : JumpForm) (a : BitVec 64)
    (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = a) (sess : Sess h h')
    (c : Clause .lenJe h0 h s (cap s))
    (form : (∃ d, f = .jcc8 4 d) ∨ (∃ d, f = .jcc32 4 d) := by first
      | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩)
    (checked : f.check a = true := by decide +kernel)
    (lookT : locTable.lookup (f.target a).toNat = some .checked := by decide)
    (lookF : locTable.lookup (BitVec.add a (BitVec.ofNat 64 f.length)).toNat = none := by decide)
    (range : 0x400000 ≤ a.toNat ∧ a.toNat < 0x407000 := by decide) : Mem s u ∧ Lands h0 h' u :=
  jccStep f 4 a (some .checked) none m active step pc sess
    (fun t => by obtain ⟨hdr, p, acc⟩ := c; exact ⟨hdr, p, acc t⟩) (fun _ => trivial)
    form checked lookT lookF (by decide) (by decide) range

theorem s_be6 : StepFrom 0x400be6 (some .lenJe) := fun inv active step pc _ sess _ c =>
  lenJeStep (.jcc32 4 0xd1) 0x400be6 inv.endpoint.refined.machine active step pc sess c

/-! ### The kind switch of the reply frames -/

theorem s_bf1 : StepFrom 0x400bf1 (some .parsed) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400bf1 0x400bf9 (some .tagIndex) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p⟩ := c
      have k : Kept .rax s u := kept_of_effect eff rfl
      have rax : (cap u).get .rax =
          ((s.regValue .r12 + 0xffffffffffffff7f).setWidth 32).setWidth 64 := eff.writes
      have r12 : s.regValue .r12 = BitVec.ofNat 64 (kindOf hdr).toNat := p.r12
      have small := (kindOf hdr).toNat_lt
      refine ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), ?_⟩
      rw [rax, r12, show (0xffffffffffffff7f : BitVec 64) = BitVec.ofNat 64 18446744073709551487
        from rfl, lea32]
      omega

theorem s_bf9 : StepFrom 0x400bf9 (some .tagIndex) := fun inv active step pc _ sess _ c =>
  keepRow F400980P0.row400bf9 .rsp 0x400bfc .tagIndex inv.endpoint.refined.machine active step pc sess c

theorem s_bfc : StepFrom 0x400bfc (some .tagIndex) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 7 0xfffffda4) 7 0x400bfc none (some .tagIndex) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial) (fun _ => c)

/-- The switch on the reply kind, under the bound on its index. -/
theorem s_c02 {h h' h0 : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs}
    {es : List Event} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x400c02) (sess : Sess h h')
    (bound : (s.regValue .rax).toNat < 5) (c : Clause .tagIndex h0 h s (cap s)) :
    Mem s u ∧ Lands h0 h' u := by
  obtain ⟨hdr, p, idx⟩ := c
  change (s.regValue .rax).toNat = _ at idx
  have small := (kindOf hdr).toNat_lt
  refine switchStep .mainTag Receive.MainRows.site400c02 SpecialRows.step400c02
    [some (.kind 0x81), some (.kind 0x82), none, some (.kind 0x84), some (.kind 0x85)]
    inv active step pc sess bound fun k lt z => ?_
  change (s.regValue .rax).toNat = k at z
  have lt5 : k < 5 := lt
  have kn : (kindOf hdr).toNat = k + 0x81 := by omega
  match k, lt5, kn with
  | 0, _, kn => exact ⟨hdr, p, UInt8.toNat_inj.mp kn⟩
  | 1, _, kn => exact ⟨hdr, p, UInt8.toNat_inj.mp kn⟩
  | 2, _, _ => exact trivial
  | 3, _, kn => exact ⟨hdr, p, UInt8.toNat_inj.mp kn⟩
  | 4, _, kn => exact ⟨hdr, p, UInt8.toNat_inj.mp kn⟩
  | k + 5, lt5, _ => exact absurd lt5 (by omega)

/-- The bound on an ERR frame's length: `cmp $0x3001,%r14d`. -/
theorem s_c09 : StepFrom 0x400c09 (some (.kind 0x81)) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400c09 0x400c10 (some .lenJb) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec ((s.regValue .r14).setWidth 32)
          (0x3001 : BitVec 32))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      have r14 : s.regValue .r14 = BitVec.ofNat 64 (lenOf hdr) := p.r14
      have lt : lenOf hdr < 2 ^ 32 := fromBE_lt (word_size p.size)
      refine ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), kind,
        fun t => ?_⟩
      have below := (cmp_cf al).mp t
      rw [r14, ofNat64_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at below
      exact below

theorem s_c10 : StepFrom 0x400c10 (some .lenJb) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 2 0xb4) 2 0x400c10 (some .checked) none inv.endpoint.refined.machine
    active step pc sess
    (fun t => by
      obtain ⟨hdr, p, kind, below⟩ := c
      refine ⟨hdr, p, ?_⟩
      have b := below t
      unfold Accepts
      rw [kind]
      exact decide_eq_true (by omega))
    (fun _ => trivial)

/-! ### The lengths of an END and a REQ frame -/

theorem s_c1b : StepFrom 0x400c1b (some (.kind 6)) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P0.row400c1b 0x400c23 (some .lenJe) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec
          (memLoad s.external (s.regValue .rsp + 4) 32) (0x1b000000 : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), fun t =>
        accepts_of (n := 27) kind (word_value inv.endpoint.refined.machine active rsp p
          ((cmp_zf al).mp t) (by decide)) fun _ => rfl⟩

theorem s_c23 : StepFrom 0x400c23 (some .lenJe) := fun inv active step pc _ sess _ c =>
  lenJeStep (.jcc32 4 0x94) 0x400c23 inv.endpoint.refined.machine active step pc sess c

theorem s_c2e : StepFrom 0x400c2e (some (.kind 2)) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P0.row400c2e 0x400c36 (some .lenJe) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec
          (memLoad s.external (s.regValue .rsp + 4) 32) (0x18040000 : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), fun t =>
        accepts_of (n := 1048) kind (word_value inv.endpoint.refined.machine active rsp p
          ((cmp_zf al).mp t) (by decide)) fun _ => rfl⟩

theorem s_c36 : StepFrom 0x400c36 (some .lenJe) := fun inv active step pc _ sess _ c =>
  lenJeStep (.jcc32 4 0x81) 0x400c36 inv.endpoint.refined.machine active step pc sess c

/-! ### The length of a WEIGHTS frame -/

/-- The WEIGHTS state test `cmpb $2,state`: the state byte is the one at the walk's origin, where
it tells whether the monitor is in the weights phase, and the chunk counter is static too. -/
theorem s_c41 {h h' h0 : List Edge} {s0 : KernelState} {w0 : Cursor} {s u : KernelState}
    {w : Cursor} {i : StepInputs} {es : List Event} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = 0x400c41) (sess : Sess h h') (since : Since h0 s0 w0 h s)
    (c : Clause (.kind 3) h0 h s (cap s)) : Mem s u ∧ Lands h0 h' u :=
  rowStep F400980P0.row400c41 0x400c48 (some .wState) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind⟩ := c
      have m := inv.endpoint.refined.machine
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (memLoad s.external
          ((0x400c41 + BitVec.ofNat 64 7 : BitVec 64) +
            (Img.place_f_400980.rel32 Img.Fn.f_400980.code 23).signExtend 64) 8)
          (2 : BitVec 8))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      have rel : (0x400c41 + BitVec.ofNat 64 7 : BitVec 64) +
          (Img.place_f_400980.rel32 Img.Fn.f_400980.code 23).signExtend 64 = 0x5510e0 := by
        decide +kernel
      obtain ⟨ref, _, _⟩ := m.user active
      obtain ⟨b, byte⟩ := Option.isSome_iff_exists.mp
        (m.images.gateBssReadable (Option.get_mem ref.present) (addr := 0x5510e0) (by decide)
          (by decide))
      rw [rel, load8 m active (a := 0x5510e0) (by decide) (by decide) byte] at al
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true ↔ b = 2 := by
        refine (cmp_zf al).trans ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
        have t := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat] at t
        have lt := b.toNat_lt
        apply UInt8.toNat_inj.mp
        change b.toNat % 256 = 2 at t
        change b.toNat = 2
        omega
      have byte0 : Control.gateByte s0 0x5510e0 = some b :=
        (since.static 0x5510e0 (.inr ⟨by omega, by omega⟩)).symm.trans byte
      refine ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), kind,
        fun t kw keys j phase => ?_, fun nt => ?_⟩
      · have record : RecordMemory s0 (rxAt installed h0) (.weights kw keys j) w0.ready w0.next :=
          phase ▸ since.record
        simp only [RecordMemory] at record
        have two : b = 2 := (Option.some.inj ((stateByte record.1).symm.trans byte0)).symm
        exact not_jne_of_zf (ctx := cap u) (zf.mpr two) t
      · have two : b = 2 := zf.mp (zf_of_not_jne nt)
        obtain ⟨kw, keys, j, phase, _, _, lt, counter⟩ := record_weights since.record (two ▸ byte0)
        refine ⟨kw, keys, j, phase, lt, bytesAt_ext ext (since.bytes counter
          (by rw [Receive.littleBytes4_size]; decide) fun i hi => ?_)⟩
        rw [Receive.littleBytes4_size] at hi
        exact .inr ⟨by omega, by omega⟩

theorem s_c48 : StepFrom 0x400c48 (some .wState) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc8 5 0x5b) 5 0x400c48 (some .wOther) (some .wCount) inv.endpoint.refined.machine
    active step pc sess
    (fun t => by obtain ⟨hdr, p, kind, other, _⟩ := c; exact ⟨hdr, p, kind, other t⟩)
    (fun nt => by obtain ⟨hdr, p, kind, _, weights⟩ := c; exact ⟨hdr, p, kind, weights nt⟩)

/-- The last-chunk test `cmpl $0x1aac,counter`: the counter is the phase's chunk index. -/
theorem s_c4a : StepFrom 0x400c4a (some .wCount) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400c4a 0x400c54 (some .wCmp) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind, kw, keys, j, phase, lt, counter⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (memLoad s.external
          ((0x400c4a + BitVec.ofNat 64 10 : BitVec 64) +
            (Img.place_f_400980.rel32 Img.Fn.f_400980.code 24).signExtend 64) 32)
          (0x1aac : BitVec 32))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      have rel : (0x400c4a + BitVec.ofNat 64 10 : BitVec 64) +
          (Img.place_f_400980.rel32 Img.Fn.f_400980.code 24).signExtend 64 = 0x5510d8 := by
        decide +kernel
      have small : j < 2 ^ 32 := by unfold chunkCount at lt; omega
      rw [rel, Receive.memLoad32_of_bytesAt_littleBytes4 (addr := 0x5510d8)
        inv.endpoint.refined.machine active (by decide) (by decide) small counter] at al
      refine ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), kind,
        kw, keys, j, phase, (cmp_zf al).trans ⟨fun e => ?_, fun e => by rw [e]; rfl⟩⟩
      have t := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at t
      exact t

theorem s_c54 : StepFrom 0x400c54 (some .wCmp) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400c54 0x400c59 (some .wA) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind, last⟩ := c
      have k : Kept .rax s u := kept_of_effect eff rfl
      have rax : (cap u).get .rax = (0x100010 : BitVec 32).setWidth 64 := eff.writes
      have fl : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS :=
        eff.agrees.agree .flags (of_decide_eq_true rfl) rfl
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), kind,
        last.keep fl, rax.trans (by decide)⟩

theorem s_c59 : StepFrom 0x400c59 (some .wA) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400c59 0x400c5e (some .wRegs) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind, last, raxS⟩ := c
      have k : Kept .rcx s u := kept_of_effect eff rfl
      have rcx : (cap u).get .rcx = (0xa4110 : BitVec 32).setWidth 64 := eff.writes
      have fl : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS :=
        eff.agrees.agree .flags (of_decide_eq_true rfl) rfl
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), kind,
        last.keep fl, (k.get .rax (by decide)).trans raxS, rcx.trans (by decide)⟩

theorem s_c5e : StepFrom 0x400c5e (some .wRegs) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400c5e 0x400c62 (some .wPick) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind, ⟨kw, keys, j, phase, last⟩, raxS, rcxS⟩ := c
      change s.regValue .rax = _ at raxS
      change s.regValue .rcx = _ at rcxS
      have k : Kept .rax s u := kept_of_effect eff rfl
      have rax : (cap u).get .rax = if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then
          s.regValue .rcx else s.regValue .rax := eff.writes
      refine ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), kind,
        kw, keys, j, phase, ?_⟩
      rw [rax]
      by_cases e : j = 6828
      · have t : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true := last.mpr e
        simp only [t, e, ↓reduceIte, rcxS]
      · have t : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
          cases d : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) with
          | false => rfl
          | true => exact absurd (last.mp d) e
        simp only [t, e, Bool.false_eq_true, ↓reduceIte, raxS]

theorem s_c62 : StepFrom 0x400c62 (some .wPick) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400c62 0x400c65 (some .lenJe) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind, kw, keys, j, phase, pick⟩ := c
      change s.regValue .rax = _ at pick
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec ((s.regValue .rax).setWidth 32)
          ((s.regValue .r14).setWidth 32))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      have r14 : s.regValue .r14 = BitVec.ofNat 64 (lenOf hdr) := p.r14
      have lt : lenOf hdr < 2 ^ 32 := fromBE_lt (word_size p.size)
      refine ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)),
        fun t => accepts_weights kind phase ?_⟩
      have eq := congrArg BitVec.toNat ((cmp_zf al).mp t)
      rw [r14, ofNat64_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, pick] at eq
      by_cases last : j = 6828
      · simp only [last, ↓reduceIte] at eq ⊢
        rw [← eq]
        rfl
      · simp only [last, ↓reduceIte] at eq ⊢
        rw [← eq]
        rfl

theorem s_c65 : StepFrom 0x400c65 (some .lenJe) := fun inv active step pc _ sess _ c =>
  lenJeStep (.jcc8 4 0x56) 0x400c65 inv.endpoint.refined.machine active step pc sess c

/-! ### The length of a LOAD frame -/

theorem s_c6c : StepFrom 0x400c6c (some (.kind 4)) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P1.row400c6c 0x400c74 (some .lenJe) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec
          (memLoad s.external (s.regValue .rsp + 4) 32) (0x61000000 : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), fun t =>
        accepts_of (n := 97) kind (word_value inv.endpoint.refined.machine active rsp p
          ((cmp_zf al).mp t) (by decide)) fun _ => rfl⟩

theorem s_c74 : StepFrom 0x400c74 (some .lenJe) := fun inv active step pc _ sess _ c =>
  lenJeStep (.jcc8 4 0x47) 0x400c74 inv.endpoint.refined.machine active step pc sess c

/-! ### The lengths of the reply frames -/

theorem s_c7b : StepFrom 0x400c7b (some (.kind 0x82)) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P1.row400c7b 0x400c83 (some .lenJe) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec
          (memLoad s.external (s.regValue .rsp + 4) 32) (0x39360000 : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), fun t =>
        accepts_of (n := 13881) kind (word_value inv.endpoint.refined.machine active rsp p
          ((cmp_zf al).mp t) (by decide)) fun _ => rfl⟩

theorem s_c83 : StepFrom 0x400c83 (some .lenJe) := fun inv active step pc _ sess _ c =>
  lenJeStep (.jcc8 4 0x38) 0x400c83 inv.endpoint.refined.machine active step pc sess c

theorem s_c8a : StepFrom 0x400c8a (some (.kind 0x85)) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P1.row400c8a 0x400c92 (some .lenJe) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec
          (memLoad s.external (s.regValue .rsp + 4) 32) (0x15000000 : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), fun t =>
        accepts_of (n := 21) kind (word_value inv.endpoint.refined.machine active rsp p
          ((cmp_zf al).mp t) (by decide)) fun _ => rfl⟩

theorem s_c92 : StepFrom 0x400c92 (some .lenJe) := fun inv active step pc _ sess _ c =>
  lenJeStep (.jcc8 4 0x29) 0x400c92 inv.endpoint.refined.machine active step pc sess c

/-- The length of an empty reply frame: `cmpl $0,4(%rsp)`. -/
theorem s_c99 : StepFrom 0x400c99 (some (.kind 0x84)) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P1.row400c99 0x400c9e (some .lenJe) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec
          (memLoad s.external (s.regValue .rsp + 4) 32) (0 : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), fun t =>
        accepts_of (n := 0) kind ((word_zero_iff inv.endpoint.refined.machine active rsp p).mp
          ((cmp_zf al).mp t)) fun _ => rfl⟩

theorem s_c9e : StepFrom 0x400c9e (some .lenJe) := fun inv active step pc _ sess _ c =>
  lenJeStep (.jcc8 4 0x1d) 0x400c9e inv.endpoint.refined.machine active step pc sess c

/-! ### The length of a WEIGHTS frame outside the weights phase -/

theorem s_ca5 : StepFrom 0x400ca5 (some .wOther) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P1.row400ca5 0x400cad (some .wOtherJe) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind, other⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec
          (memLoad s.external (s.regValue .rsp + 4) 32) (0x10410a00 : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), kind, other,
        fun t => accepts_other kind other (.inl (word_value inv.endpoint.refined.machine active rsp
          p ((cmp_zf al).mp t) (by decide)))⟩

theorem s_cad : StepFrom 0x400cad (some .wOtherJe) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc8 4 0x0e) 4 0x400cad (some .checked) (some .wOther) inv.endpoint.refined.machine
    active step pc sess
    (fun t => by obtain ⟨hdr, p, _, _, acc⟩ := c; exact ⟨hdr, p, acc t⟩)
    (fun _ => by obtain ⟨hdr, p, kind, other, _⟩ := c; exact ⟨hdr, p, kind, other⟩)

theorem s_caf : StepFrom 0x400caf (some .wOther) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P1.row400caf 0x400cb7 (some .lenJne) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, kind, other⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec
          (memLoad s.external (s.regValue .rsp + 4) 32) (0x10001000 : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), fun nt =>
        accepts_other kind other (.inr (word_value inv.endpoint.refined.machine active rsp p
          ((cmp_zf al).mp (zf_of_not_jne nt)) (by decide)))⟩

theorem s_cb7 : StepFrom 0x400cb7 (some .lenJne) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 5 0xfffffce9) 5 0x400cb7 none (some .checked) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial)
    (fun nt => by obtain ⟨hdr, p, acc⟩ := c; exact ⟨hdr, p, acc nt⟩)

/-! ### The length bound and the empty body -/

theorem s_cbd : StepFrom 0x400cbd (some .checked) := fun inv active step pc _ sess _ c =>
  keepRow F400980P1.row400cbd .rsp 0x400cc4 .checked inv.endpoint.refined.machine active step pc sess c

theorem s_cc4 : StepFrom 0x400cc4 (some .checked) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 3 0x4aa) 3 0x400cc4 none (some .checked) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial) (fun _ => c)

theorem s_cca : StepFrom 0x400cca (some .checked) :=
  fun {h h' h0 s u w i es} inv active step pc rsp sess _ c =>
  rowStep F400980P1.row400cca 0x400ccf (some .zeroJe) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, ok⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec
          (memLoad s.external (s.regValue .rsp + 4) 32) (0 : BitVec 32))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), ok,
        (cmp_zf al).trans (word_zero_iff inv.endpoint.refined.machine active rsp p)⟩

theorem s_ccf : StepFrom 0x400ccf (some .zeroJe) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  jccStep (.jcc8 4 0x3f) 4 0x400ccf (some .done) (some .bodySetup) inv.endpoint.refined.machine
    active step pc sess
    (fun t => by
      obtain ⟨hdr, p, ok, flag⟩ := c
      have zero := flag.mp t
      have length : (cap s).get .r14 = 0 := by rw [p.r14, zero]; rfl
      have valid : lengthOk (monAt installed h0).session.phase (kindOf hdr) 0 = true := by
        have v : Accepts h0 hdr := ok
        unfold Accepts at v
        rwa [zero] at v
      have noArr : ¬ Arr (kindOf hdr) := by
        rcases zero_kinds valid with eq | eq <;> rw [eq] <;> unfold Arr <;> decide
      exact ⟨⟨kindOf hdr, p.r12, ⟨kindOf hdr, 0, valid, length⟩, fun lw => (noArr lw).elim⟩,
        .header hdr p.size zero p.fed p.r12 length
          (zero_header_eq p.size p.magic.1 p.magic.2.1 p.magic.2.2 zero) valid⟩)
    (fun nt => by
      obtain ⟨hdr, p, ok, flag⟩ := c
      exact ⟨hdr, p, fun z => nt (flag.mpr z), ok⟩)

/-! ### The body loop's setup -/

theorem s_cd1 : StepFrom 0x400cd1 (some .bodySetup) := fun inv active step pc _ sess _ c =>
  keepRow F400980P1.row400cd1 .r13 0x400cd8 .bodySetup inv.endpoint.refined.machine active step pc
    sess c

theorem s_cd8 : StepFrom 0x400cd8 (some .bodySetup) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400cd8 0x400cdf (some .bodyBase) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, nz, ok⟩ := c
      have k : Kept .rbp s u := kept_of_effect eff rfl
      have rbp : (cap u).get .rbp = (0x4510c0 : BitVec 32).signExtend 64 := eff.writes
      exact ⟨hdr, p.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), nz, ok,
        rbp.trans (by decide)⟩

theorem s_cdf : StepFrom 0x400cdf (some .bodyBase) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400cdf 0x400ce2 (some .bodyTop) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨hdr, p, _, _, _⟩ := c
      have k : Kept .r15 s u := kept_of_effect eff rfl
      exact .inl ⟨hdr, p.fed.move sess, by rw [p.size]; omega,
        (k.get .r12 (by decide)).trans p.r12, (k.get .r14 (by decide)).trans p.r14⟩

end ProvableZdr.Gate.Proof.Pid1Entries

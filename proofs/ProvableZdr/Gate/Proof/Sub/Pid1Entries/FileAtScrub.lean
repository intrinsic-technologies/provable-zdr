import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtFrame
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtRecordSrc

/-! # The model file at the record point: the record scrub

The record scrub `0x40108a .. 0x401146` and the record point `0x400b5d`, and the assembly of
`WeightsFileAtRecord` from the three arms that can leave a WEIGHTS phase behind.

While PID 1's visible context is in the scrub or at the record point, `Scrubbed` holds: the
gate's state byte is not 2, or no child is outstanding and the carried fact holds in its monitor
reading. The second form needs the idle frame, hence no child; the first survives any edge of
another task (`bytes_other`), which is what the three send arms and boot need.

* an instruction of the scrub keeps the index, descriptor and state bytes: by its write
  footprint when it stores nothing, by `ScrubKeeps` at the 28 register-relative stores;
* the scrub is entered by six jumps: three send arms and boot's fall-through into the record
  point come with a state byte that is not 2 (`SendArmsState`); the WEIGHTS, LOAD and FAIL arms
  come with `ArmBelow`, and the invariant's record at the scrub turns the bytes reading into the
  monitor reading;
* at a selected record point the invariant's record turns `Scrubbed` into `Carried`.

The assembly is by level: `ArmBelow pc n` for the three arms gives `RecBelow (n + 1)`, and each
arm gives `RecBelow n → ArmBelow pc n`. Both read only states with `SourceFacts`: the walks are
inductions along one history (`srcAlong`), and an arm reads the record claim only at an earlier
state of its own history, so the level induction gives `WeightsFileAtRecordSrc`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus

/-! ### The stores of the scrub -/

/-- The register-relative stores of the record scrub: the nineteen of the session wipe
(`0x401091 .. 0x4010d8`, at `%rax + 0 .. 18`) and the nine of the body wipe (`0x4010ff`,
`0x401117 .. 0x401132`). -/
def scrubStores : List Nat :=
  [0x401091, 0x401094, 0x401098, 0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac, 0x4010b0,
   0x4010b4, 0x4010b8, 0x4010bc, 0x4010c0, 0x4010c4, 0x4010c8, 0x4010cc, 0x4010d0, 0x4010d4,
   0x4010d8, 0x4010ff, 0x401117, 0x40111a, 0x40111e, 0x401122, 0x401126, 0x40112a, 0x40112e,
   0x401132]

/-- Supplied by open (a store bound by hand, the kept engine's `OwnStepKeeps`). PID 1's own
instruction at a store of the record scrub keeps the chunk index, the descriptor and the state
byte (`0x5510d8 .. 0x5510e0`): the session wipe writes `0x5510e1 .. 0x554721`, the body wipe
writes below `0x4510c0 + r14`, with `r14` the length of the frame just handled. -/
def ScrubKeeps : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    s.RIP.toNat ∈ scrubStores → Engine.step P s (.run i) = .next u es →
    ∀ a, 0x5510d8 ≤ a → a < 0x5510e1 → Control.gateByte u a = Control.gateByte s a

/-! ### The rows of the scrub -/

def scrubTable : List (BitVec 64 × WriteKind) :=
  [(0x40108a, .none), (0x401091, (.regDisp 0 0x0 1)), (0x401094, (.regDisp 0 0x1 1)),
   (0x401098, (.regDisp 0 0x2 1)), (0x40109c, (.regDisp 0 0x3 1)), (0x4010a0, (.regDisp 0 0x4 1)),
   (0x4010a4, (.regDisp 0 0x5 1)), (0x4010a8, (.regDisp 0 0x6 1)), (0x4010ac, (.regDisp 0 0x7 1)),
   (0x4010b0, (.regDisp 0 0x8 1)), (0x4010b4, (.regDisp 0 0x9 1)), (0x4010b8, (.regDisp 0 0xa 1)),
   (0x4010bc, (.regDisp 0 0xb 1)), (0x4010c0, (.regDisp 0 0xc 1)), (0x4010c4, (.regDisp 0 0xd 1)),
   (0x4010c8, (.regDisp 0 0xe 1)), (0x4010cc, (.regDisp 0 0xf 1)), (0x4010d0, (.regDisp 0 0x10 1)),
   (0x4010d4, (.regDisp 0 0x11 1)), (0x4010d8, (.regDisp 0 0x12 1)), (0x4010dc, .none),
   (0x4010e0, .none), (0x4010e6, .none), (0x4010e8, .none),
   (0x4010ed, .none), (0x4010ef, .none), (0x4010f2, .none),
   (0x4010f9, .none), (0x4010fd, .none), (0x4010ff, (.regDisp 0 0x0 1)),
   (0x401102, .none), (0x401105, .none), (0x401108, .none),
   (0x40110a, .none), (0x40110e, .none), (0x401110, .none),
   (0x401117, (.regDisp 0 0x0 1)), (0x40111a, (.regDisp 0 0x1 1)), (0x40111e, (.regDisp 0 0x2 1)),
   (0x401122, (.regDisp 0 0x3 1)), (0x401126, (.regDisp 0 0x4 1)), (0x40112a, (.regDisp 0 0x5 1)),
   (0x40112e, (.regDisp 0 0x6 1)), (0x401132, (.regDisp 0 0x7 1)), (0x401136, .none),
   (0x40113a, .none), (0x40113d, .none), (0x40113f, .none),
   (0x401146, .none)]

theorem scrubWrites : WriteRegion scrubTable :=
  writeRegion_cons W400980P2.write40108a <|
  writeRegion_cons W400980P2.write401091 <|
  writeRegion_cons W400980P2.write401094 <|
  writeRegion_cons W400980P2.write401098 <|
  writeRegion_cons W400980P2.write40109c <|
  writeRegion_cons W400980P2.write4010a0 <|
  writeRegion_cons W400980P2.write4010a4 <|
  writeRegion_cons W400980P2.write4010a8 <|
  writeRegion_cons W400980P2.write4010ac <|
  writeRegion_cons W400980P2.write4010b0 <|
  writeRegion_cons W400980P2.write4010b4 <|
  writeRegion_cons W400980P2.write4010b8 <|
  writeRegion_cons W400980P2.write4010bc <|
  writeRegion_cons W400980P2.write4010c0 <|
  writeRegion_cons W400980P2.write4010c4 <|
  writeRegion_cons W400980P2.write4010c8 <|
  writeRegion_cons W400980P2.write4010cc <|
  writeRegion_cons W400980P2.write4010d0 <|
  writeRegion_cons W400980P2.write4010d4 <|
  writeRegion_cons W400980P2.write4010d8 <|
  writeRegion_cons W400980P2.write4010dc <|
  writeRegion_cons W400980P2.write4010e0 <|
  writeRegion_cons W400980P2.write4010e6 <|
  writeRegion_cons W400980P2.write4010e8 <|
  writeRegion_cons W400980P2.write4010ed <|
  writeRegion_cons W400980P2.write4010ef <|
  writeRegion_cons W400980P2.write4010f2 <|
  writeRegion_cons W400980P2.write4010f9 <|
  writeRegion_cons W400980P2.write4010fd <|
  writeRegion_cons W400980P2.write4010ff <|
  writeRegion_cons W400980P2.write401102 <|
  writeRegion_cons W400980P2.write401105 <|
  writeRegion_cons W400980P2.write401108 <|
  writeRegion_cons W400980P2.write40110a <|
  writeRegion_cons W400980P2.write40110e <|
  writeRegion_cons W400980P2.write401110 <|
  writeRegion_cons W400980P2.write401117 <|
  writeRegion_cons W400980P2.write40111a <|
  writeRegion_cons W400980P2.write40111e <|
  writeRegion_cons W400980P2.write401122 <|
  writeRegion_cons W400980P2.write401126 <|
  writeRegion_cons W400980P2.write40112a <|
  writeRegion_cons W400980P2.write40112e <|
  writeRegion_cons W400980P2.write401132 <|
  writeRegion_cons W400980P2.write401136 <|
  writeRegion_cons W400980P2.write40113a <|
  writeRegion_cons W400980P2.write40113d <|
  writeRegion_cons W400980P2.write40113f <|
  writeRegion_cons W400980P2.write401146 <|
  writeRegion_nil

theorem scrubBack : BackRegion (scrubTable.map Prod.fst) :=
  backRegion_cons (pc := 0x40108a) (backSpec_gate Census.F400980P2.row40108a) <|
  backRegion_cons (pc := 0x401091) (backSpec_gate Census.F400980P2.row401091) <|
  backRegion_cons (pc := 0x401094) (backSpec_gate Census.F400980P2.row401094) <|
  backRegion_cons (pc := 0x401098) (backSpec_gate Census.F400980P2.row401098) <|
  backRegion_cons (pc := 0x40109c) (backSpec_gate Census.F400980P2.row40109c) <|
  backRegion_cons (pc := 0x4010a0) (backSpec_gate Census.F400980P2.row4010a0) <|
  backRegion_cons (pc := 0x4010a4) (backSpec_gate Census.F400980P2.row4010a4) <|
  backRegion_cons (pc := 0x4010a8) (backSpec_gate Census.F400980P2.row4010a8) <|
  backRegion_cons (pc := 0x4010ac) (backSpec_gate Census.F400980P2.row4010ac) <|
  backRegion_cons (pc := 0x4010b0) (backSpec_gate Census.F400980P2.row4010b0) <|
  backRegion_cons (pc := 0x4010b4) (backSpec_gate Census.F400980P2.row4010b4) <|
  backRegion_cons (pc := 0x4010b8) (backSpec_gate Census.F400980P2.row4010b8) <|
  backRegion_cons (pc := 0x4010bc) (backSpec_gate Census.F400980P2.row4010bc) <|
  backRegion_cons (pc := 0x4010c0) (backSpec_gate Census.F400980P2.row4010c0) <|
  backRegion_cons (pc := 0x4010c4) (backSpec_gate Census.F400980P2.row4010c4) <|
  backRegion_cons (pc := 0x4010c8) (backSpec_gate Census.F400980P2.row4010c8) <|
  backRegion_cons (pc := 0x4010cc) (backSpec_gate Census.F400980P2.row4010cc) <|
  backRegion_cons (pc := 0x4010d0) (backSpec_gate Census.F400980P2.row4010d0) <|
  backRegion_cons (pc := 0x4010d4) (backSpec_gate Census.F400980P2.row4010d4) <|
  backRegion_cons (pc := 0x4010d8) (backSpec_gate Census.F400980P2.row4010d8) <|
  backRegion_cons (pc := 0x4010dc) (backSpec_gate Census.F400980P2.row4010dc) <|
  backRegion_cons (pc := 0x4010e0) (backSpec_gate Census.F400980P2.row4010e0) <|
  backRegion_cons (pc := 0x4010e6) (backSpec_jump) <|
  backRegion_cons (pc := 0x4010e8) (backSpec_gate Census.F400980P2.row4010e8) <|
  backRegion_cons (pc := 0x4010ed) (backSpec_jump) <|
  backRegion_cons (pc := 0x4010ef) (backSpec_gate Census.F400980P2.row4010ef) <|
  backRegion_cons (pc := 0x4010f2) (backSpec_gate Census.F400980P2.row4010f2) <|
  backRegion_cons (pc := 0x4010f9) (backSpec_gate Census.F400980P2.row4010f9) <|
  backRegion_cons (pc := 0x4010fd) (backSpec_jump) <|
  backRegion_cons (pc := 0x4010ff) (backSpec_gate Census.F400980P2.row4010ff) <|
  backRegion_cons (pc := 0x401102) (backSpec_gate Census.F400980P2.row401102) <|
  backRegion_cons (pc := 0x401105) (backSpec_gate Census.F400980P2.row401105) <|
  backRegion_cons (pc := 0x401108) (backSpec_jump) <|
  backRegion_cons (pc := 0x40110a) (backSpec_gate Census.F400980P2.row40110a) <|
  backRegion_cons (pc := 0x40110e) (backSpec_jump) <|
  backRegion_cons (pc := 0x401110) (backSpec_gate Census.F400980P2.row401110) <|
  backRegion_cons (pc := 0x401117) (backSpec_gate Census.F400980P2.row401117) <|
  backRegion_cons (pc := 0x40111a) (backSpec_gate Census.F400980P2.row40111a) <|
  backRegion_cons (pc := 0x40111e) (backSpec_gate Census.F400980P2.row40111e) <|
  backRegion_cons (pc := 0x401122) (backSpec_gate Census.F400980P2.row401122) <|
  backRegion_cons (pc := 0x401126) (backSpec_gate Census.F400980P2.row401126) <|
  backRegion_cons (pc := 0x40112a) (backSpec_gate Census.F400980P2.row40112a) <|
  backRegion_cons (pc := 0x40112e) (backSpec_gate Census.F400980P2.row40112e) <|
  backRegion_cons (pc := 0x401132) (backSpec_gate Census.F400980P2.row401132) <|
  backRegion_cons (pc := 0x401136) (backSpec_gate Census.F400980P2.row401136) <|
  backRegion_cons (pc := 0x40113a) (backSpec_gate Census.F400980P2.row40113a) <|
  backRegion_cons (pc := 0x40113d) (backSpec_jump) <|
  backRegion_cons (pc := 0x40113f) (backSpec_gate Census.F400980P2.row40113f) <|
  backRegion_cons (pc := 0x401146) (backSpec_jump) <|
  backRegion_nil


/-- The PCs of the record scrub. -/
def scrubPCs : List Nat := scrubTable.map fun p => p.1.toNat

/-- The scrub and the record point it jumps to. -/
def scrubZone : List Nat := scrubPCs ++ [0x400b5d]

/-- The six jumps into the scrub: document, WEIGHTS, ready, reply, LOAD, FAIL. -/
def scrubSources : List Nat := [0x400d93, 0x400e2a, 0x400e6f, 0x400fa9, 0x401000, 0x401084]

set_option maxRecDepth 32768 in
private theorem sweep_into :
    All.allEntries.all (intoOk (scrubPCs ++ scrubSources ++ [0x400b56]) scrubZone) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem sweep_cont : All.allEntries.all (noContOk scrubZone) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem lists_checked :
    (scrubZone.all fun n => ReleasePC.reached n) = true ∧
    (scrubPCs.all fun n => decide (0x40108a ≤ n) && decide (n ≤ 0x401146)) = true ∧
    (syscallPCs.all fun pc => !scrubZone.contains (BitVec.add pc 2).toNat) = true ∧
    (scrubTable.all fun p => p.2 == .none || scrubStores.contains p.1.toNat) = true ∧
    scrubZone.contains 0x400000 = false := by
  decide +kernel

/-! ### The carried claim -/

/-- The carried fact at a selected record point with source facts, for histories shorter than
`n`. -/
def RecBelow (n : Nat) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → h.length < n → Control.selected s →
    s.RIP = 0x400b5d → Carried h s

/-- An arm's fact at its jump into the record scrub, for histories shorter than `n`: the state
byte is not 2 (no WEIGHTS record follows), or no child is outstanding and the carried fact holds
in one of its two readings. Read at states with source facts. -/
def ArmBelow (pc : BitVec 64) (n : Nat) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → h.length < n → Control.selected s →
    s.RIP = pc →
    Control.gateByte s 0x5510e0 ≠ some 2 ∨
      (outstandingChild h = none ∧ (Kept s ∨ Carried h s))

/-- A selected state off the entry point is not the boot state: its history is nonempty. -/
theorem nonempty_of_rip {h s w} (inv : Invariant installed h s w) (pc : s.RIP ≠ 0x400000) :
    h ≠ [] := by
  have reach := inv.reached
  cases reach with
  | boot _ loaded => exact (pc (boot_machine (img := Img.image) rfl loaded).entry).elim
  | snoc _ _ => simp

/-- The record claim below a level at a record-point visit `since` archives, from the source facts
at the end of the history it is archived in. -/
theorem RecBelow.since {n : Nat} (below : RecBelow n) {h0 s0 w0 h s w}
    (since : Since h0 s0 w0 h s) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (short : h0.length < n) : Carried h0 s0 := by
  obtain ⟨rest, split, _⟩ := since.tail
  have nonempty := nonempty_of_rip since.inv0 (by rw [since.pc0]; decide)
  exact below since.inv0 (src_of_prefix since.inv0 inv src split nonempty) short since.sel0
    since.pc0

/-- What the scrub carries. -/
def Scrubbed (h : List Edge) (s : KernelState) : Prop :=
  Control.gateByte s 0x5510e0 ≠ some 2 ∨ (outstandingChild h = none ∧ Carried h s)

/-- `Scrubbed` while PID 1's visible context is in the scrub or at the record point. -/
def ScrubInv (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ scrubZone → Scrubbed h s

/-- The invariant's record at a selected state of the scrub or at the record point. -/
theorem record_at {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (zone : s.RIP.toNat ∈ scrubZone) (nonempty : h ≠ []) :
    RecordMemory s (rxAt installed h) (monAt installed h).session.phase w.ready w.next := by
  rcases List.mem_append.mp zone with inside | point
  · have bounds := List.all_eq_true.mp lists_checked.2.1 _ inside
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    exact (inv.endpoint.refined.wire nonempty).record ⟨sel.1, sel.2⟩ bounds.1 bounds.2
  · have pc : s.RIP.toNat = 0x400b5d := by simpa using point
    exact inv.endpoint.memory.record ⟨sel.1, sel.2, BitVec.toNat_inj.mp pc⟩

/-- `Kept` at a selected state of the scrub is `Scrubbed`. -/
theorem scrubbed_of_kept {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (zone : s.RIP.toNat ∈ scrubZone) (nonempty : h ≠ []) (noChild : outstandingChild h = none)
    (kept : Kept s) : Scrubbed h s :=
  .inr ⟨noChild, carried_of_kept (record_at inv sel zone nonempty) kept⟩

/-! ### One edge -/

/-- PID 1's own instruction that lands in the scrub or on the record point. -/
theorem scrub_run (arms : SendArmsStateSrc) (wipe : ScrubKeepsSrc) {n : Nat}
    (weights : ArmBelow 0x400e2a n) (load : ArmBelow 0x401000 n) (fail : ArmBelow 0x401084 n)
    {h s w i u es v} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u v) (lt : h.length < n)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (selU : Control.selected u) (zone : u.RIP.toNat ∈ scrubZone) (held : ScrubInv h s) :
    Scrubbed (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have nonempty : h ++ [⟨s, .run i, u, es⟩] ≠ [] := by simp
  have child := child_run h s i u es
  -- an arm: its fact across a jump
  have arm {pc : BitVec 64} (at_ : s.RIP = pc) (spec : WriteSpec pc .none) (back : BackSpec pc)
      (fact : Control.gateByte s 0x5510e0 ≠ some 2 ∨
        (outstandingChild h = none ∧ (Kept s ∨ Carried h s))) :
      Scrubbed (h ++ [⟨s, .run i, u, es⟩]) u := by
    have bytes : ∀ a, Control.gateByte u a = Control.gateByte s a :=
      fun a => (spec inv active at_ step).1 a id
    have stores := back m active at_ step
    rcases fact with state | ⟨noChild, kept | carried⟩
    · exact .inl (by rw [bytes]; exact state)
    · exact scrubbed_of_kept invU selU zone nonempty (child.trans noChild)
        (kept_run stores (fun a _ _ => bytes a) kept)
    · exact .inr ⟨child.trans noChild, carried_run invU stores (fun j _ => bytes _) carried⟩
  -- a send arm or boot: the state byte is not 2
  have send {pc : BitVec 64} {wk : WriteKind} (at_ : s.RIP = pc) (spec : WriteSpec pc wk)
      (miss : ¬ wk.MayWrite s 0x5510e0) (state : Control.gateByte s 0x5510e0 ≠ some 2) :
      Scrubbed (h ++ [⟨s, .run i, u, es⟩]) u :=
    .inl (by rw [(spec inv active at_ step).1 _ miss]; exact state)
  have source := into_plain_src (scrubPCs ++ scrubSources ++ [0x400b56]) scrubZone sweep_into
    sweep_cont (fun n mem => List.all_eq_true.mp lists_checked.1 n mem) inv src active step selU
    zone
  rcases List.mem_append.mp source with inner | boot
  · rcases List.mem_append.mp inner with inside | jump
    · -- inside the scrub
      obtain ⟨⟨pc, wk⟩, entry, same⟩ := List.mem_map.mp inside
      have at_ : s.RIP = pc := (BitVec.toNat_inj.mp same).symm
      have stores := scrubBack pc (List.mem_map_of_mem (f := Prod.fst) entry) m active at_ step
      have bytes : ∀ a, 0x5510d8 ≤ a → a < 0x5510e1 →
          Control.gateByte u a = Control.gateByte s a := by
        intro a lo hi
        have ok := List.all_eq_true.mp lists_checked.2.2.2.1 _ entry
        rcases (Bool.or_eq_true _ _).mp ok with none | hand
        · have kind : wk = .none := eq_of_beq none
          subst kind
          exact ((scrubWrites _ entry) inv active at_ step).1 a id
        · exact wipe inv src active (by rw [at_]; exact List.contains_iff_mem.mp hand) step a lo hi
      have here := held _ (selected_visible active)
        (List.mem_append_left _ (by change s.RIP.toNat ∈ scrubPCs; exact inside))
      rcases here with state | ⟨noChild, carried⟩
      · exact .inl (by rw [bytes 0x5510e0 (by decide) (by decide)]; exact state)
      · exact .inr ⟨child.trans noChild,
          carried_run invU stores (fun j small => bytes _ (by omega) (by omega)) carried⟩
    · -- one of the six jumps
      simp only [scrubSources, List.mem_cons, List.not_mem_nil, or_false] at jump
      rcases jump with pc | pc | pc | pc | pc | pc
      · have at_ : s.RIP = 0x400d93 := BitVec.toNat_inj.mp pc
        exact send at_ W400980P1.write400d93 id (arms inv src active (.inl at_))
      · have at_ : s.RIP = 0x400e2a := BitVec.toNat_inj.mp pc
        exact arm at_ W400980P1.write400e2a backSpec_jump (weights inv src lt active at_)
      · have at_ : s.RIP = 0x400e6f := BitVec.toNat_inj.mp pc
        exact send at_ W400980P1.write400e6f id (arms inv src active (.inr (.inl at_)))
      · have at_ : s.RIP = 0x400fa9 := BitVec.toNat_inj.mp pc
        exact send at_ W400980P2.write400fa9 id (arms inv src active (.inr (.inr (.inl at_))))
      · have at_ : s.RIP = 0x401000 := BitVec.toNat_inj.mp pc
        exact arm at_ W400980P2.write401000 backSpec_jump (load inv src lt active at_)
      · have at_ : s.RIP = 0x401084 := BitVec.toNat_inj.mp pc
        exact arm at_ W400980P2.write401084 backSpec_jump (fail inv src lt active at_)
  · -- boot's fall-through into the record point
    have pc : s.RIP.toNat = 0x400b56 := by simpa using boot
    have at_ : s.RIP = 0x400b56 := BitVec.toNat_inj.mp pc
    refine send at_ W400980P0.write400b56 ?_ (arms inv src active (.inr (.inr (.inr at_))))
    rintro ⟨j, small, eq⟩
    obtain rfl : j = 0 := by omega
    revert eq
    decide

/-- An edge that is not PID 1's own instruction, with PID 1 visible in the scrub or at the
record point afterwards. -/
theorem scrub_other {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s) (held : ScrubInv h s) :
    ScrubInv (h ++ [⟨s, d, u, es⟩]) u := by
  intro ctx vis zone
  have mi := src.machine
  obtain ⟨frame, _⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  rcases frame.visible ctx vis with seen | ⟨task, entry, value, found, carries, rfl⟩
  · rcases held ctx seen zone with state | ⟨noChild, carried⟩
    · refine .inl ?_
      rw [bytes_other src.extra inv mi step notOwn seen (a := 0x5510e0) ⟨by decide, by decide⟩]
      exact state
    · have idle := idle_visible inv mi noChild step notOwn seen
      exact .inr ⟨idle.child, carried_idle idle carried⟩
  · obtain ⟨pc, site, rip⟩ := completed_rip mi found carries value
    have ok := List.all_eq_true.mp lists_checked.2.2.1 pc site
    rw [rip] at zone
    rw [List.contains_iff_mem.mpr zone] at ok
    cases ok

/-! ### The levels -/

/-- `Scrubbed` in the scrub and at the record point, for histories of length at most `n`. -/
theorem scrub_level (arms : SendArmsStateSrc) (wipe : ScrubKeepsSrc) {n : Nat}
    (weights : ArmBelow 0x400e2a n) (load : ArmBelow 0x401000 n) (fail : ArmBelow 0x401084 n)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (small : h.length ≤ n) : ScrubInv h s := by
  refine srcAlong (A := fun h s => h.length ≤ n → ScrubInv h s) ?_ ?_ inv src small
  · intro b s _ loaded _ ctx vis zone
    obtain ⟨_, t, found, user⟩ := boot_pid1_process loaded
    have entry := (boot_machine (img := Img.image) rfl loaded).entry
    rw [Control.bootContext entry ⟨t, found, user⟩ ctx vis] at zone
    have out := lists_checked.2.2.2.2
    have mem : scrubZone.contains 0x400000 = true := List.contains_iff_mem.mpr zone
    rw [mem] at out
    cases out
  · intro h s w d u es v invS srcS invU _ step ih small
    have lt : h.length < n := by
      simp only [List.length_append, List.length_cons, List.length_nil] at small
      omega
    have held : ScrubInv h s := ih invS srcS (Nat.le_refl _) (Nat.le_of_lt lt)
    by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, active⟩ := own
      intro ctx vis zone
      rcases Census.pid1_run_row_or_syscall invS active step with
        row | ⟨task, entry, found, phase, _⟩
      · have selU := selected_of_row row active
        cases visible_selected selU vis
        exact scrub_run arms wipe weights load fail invS srcS invU lt active step selU zone held
      · rw [hidden_of_carries found (.inl phase)] at vis
        cases vis
    · exact scrub_other invS srcS step (fun i eq sel => own ⟨i, eq, sel⟩) held

/-- The record claim one level up. -/
theorem rec_level (arms : SendArmsStateSrc) (wipe : ScrubKeepsSrc) {n : Nat}
    (weights : ArmBelow 0x400e2a n) (load : ArmBelow 0x401000 n) (fail : ArmBelow 0x401084 n) :
    RecBelow (n + 1) := by
  intro h s w inv src lt sel pc
  have zone : s.RIP.toNat ∈ scrubZone := by rw [pc]; exact List.mem_append_right _ (by simp)
  have record := inv.endpoint.memory.record ⟨sel.1, sel.2, pc⟩
  rcases scrub_level arms wipe weights load fail inv src (Nat.le_of_lt_succ lt) _
      (selected_visible sel) zone with state | ⟨_, carried⟩
  · exact carried_of_state record state
  · exact carried

/-- `WeightsFileAtRecordSrc` from the three arms. Each arm is a statement by level: from the
record claim below `n`, the arm's fact below `n`, both at states with source facts. -/
theorem weightsFileAtRecordSrc_of_arms (arms : SendArmsStateSrc) (wipe : ScrubKeepsSrc)
    (weights : ∀ n, RecBelow n → ArmBelow 0x400e2a n)
    (load : ∀ n, RecBelow n → ArmBelow 0x401000 n)
    (fail : ∀ n, RecBelow n → ArmBelow 0x401084 n) : WeightsFileAtRecordSrc := by
  have all : ∀ n, RecBelow n := by
    intro n
    induction n with
    | zero => intro h s w _ _ lt; exact absurd lt (Nat.not_lt_zero _)
    | succ n ih => exact rec_level arms wipe (weights n ih) (load n ih) (fail n ih)
  intro h s w kw keys j inv src sel pc phase
  exact all _ inv src (Nat.lt_succ_self _) sel pc kw keys j phase

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt

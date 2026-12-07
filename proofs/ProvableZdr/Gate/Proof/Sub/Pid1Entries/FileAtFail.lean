import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtScrub
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtWrap

/-! # The model file at the record point: the FAIL arm

The FAIL arm `0x40105c .. 0x401084` stores the failure header at `0x5510e1`, sends its eight
bytes with one `write` (`0x40107b` calls the wrapper `0x400160`), and jumps into the record scrub
at `0x401084`. It writes none of the index, the descriptor and the state byte, and it does not
touch the model file.

It is entered from eight PCs. Five are in the read site: there the file and the index are those
of the record point the read started from (`FailArrival`, with the record claim below the current
level). Three are failure exits of the request arm, where the state byte is 3
(`RequestFailState`).

The edges while PID 1's saved entry is the FAIL write are the premise `FailWriteFrame`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus

/-! ### The write under `0x40107b` -/

/-- The FAIL write: `0x40107b` calls the write wrapper `0x400160`. -/
def failWrite : Wrapper := ⟨0x40107b, [0x400160, 0x400163, 0x400166, 0x400169], 0x40016e⟩

set_option maxRecDepth 32768 in
theorem failWrite_ok : failWrite.Ok where
  plain := by decide +kernel
  rows := by decide +kernel
  reached := by decide +kernel
  noCall := by decide +kernel
  only := by decide +kernel
  bound := by decide

/-- `FailWriteFrame` with source facts at the edge's source (in place of `MachineInv s`). -/
def FailWriteFrameSrc : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s d = .next u es → Caller h 0x40107b → Control.scrubContext s = none →
    (∀ a, Pid1BssAddress a → Control.gateByte u a = Control.gateByte s a) ∧
    (outstandingChild h = none →
      (∀ off, Receive.ModelFileReady s off → Receive.ModelFileReady u off) ∧
      outstandingChild (h ++ [⟨s, d, u, es⟩]) = none)

/-! ### Tables -/

def failTable : List (BitVec 64 × WriteKind) :=
  [(0x40105c, .none), (0x401061, (.const 0x5510e1 8)), (0x401068, .none),
   (0x40106f, .none), (0x401074, .none), (0x40107b, (.call 5)),
   (0x401080, .none), (0x401084, .none), (0x400160, .none),
   (0x400163, .none), (0x400166, .none), (0x400169, .none),
   (0x400170, .none)]

theorem failWrites : WriteRegion failTable :=
  writeRegion_cons W400980P2.write40105c <|
  writeRegion_cons W400980P2.write401061 <|
  writeRegion_cons W400980P2.write401068 <|
  writeRegion_cons W400980P2.write40106f <|
  writeRegion_cons W400980P2.write401074 <|
  writeRegion_cons W400980P2.write40107b <|
  writeRegion_cons W400980P2.write401080 <|
  writeRegion_cons W400980P2.write401084 <|
  writeRegion_cons W400160.write400160 <|
  writeRegion_cons W400160.write400163 <|
  writeRegion_cons W400160.write400166 <|
  writeRegion_cons W400160.write400169 <|
  writeRegion_cons W400160.write400170 <|
  writeRegion_nil

theorem failBack : BackRegion (failTable.map Prod.fst) :=
  backRegion_cons (pc := 0x40105c) (backSpec_gate Census.F400980P2.row40105c) <|
  backRegion_cons (pc := 0x401061) (backSpec_gate Census.F400980P2.row401061) <|
  backRegion_cons (pc := 0x401068) (backSpec_gate Census.F400980P2.row401068) <|
  backRegion_cons (pc := 0x40106f) (backSpec_gate Census.F400980P2.row40106f) <|
  backRegion_cons (pc := 0x401074) (backSpec_gate Census.F400980P2.row401074) <|
  backRegion_cons (pc := 0x40107b) (backSpec_call (len := 5)) <|
  backRegion_cons (pc := 0x401080) (backSpec_gate Census.F400980P2.row401080) <|
  backRegion_cons (pc := 0x401084) (backSpec_jump) <|
  backRegion_cons (pc := 0x400160) (backSpec_gate Census.F400160.row400160) <|
  backRegion_cons (pc := 0x400163) (backSpec_gate Census.F400160.row400163) <|
  backRegion_cons (pc := 0x400166) (backSpec_gate Census.F400160.row400166) <|
  backRegion_cons (pc := 0x400169) (backSpec_gate Census.F400160.row400169) <|
  backRegion_cons (pc := 0x400170) (backSpec_ret) <|
  backRegion_nil

/-- The arm's instructions in `gate_main`. -/
def failMain : List Nat :=
  [0x40105c, 0x401061, 0x401068, 0x40106f, 0x401074, 0x40107b, 0x401080, 0x401084]

/-- The arm's instructions other than the SYSCALL. -/
def failRun : List Nat := failTable.map fun p => p.1.toNat

/-- The eight sources of the FAIL entry: five in the read site, three in the request arm. -/
def failEntries : List Nat :=
  [0x400d1b, 0x400d2c, 0x400da2, 0x400e83, 0x400fb2] ++ [0x40100a, 0x40102b, 0x40105a]

set_option maxRecDepth 32768 in
private theorem sweep_entry : All.allEntries.all (intoOk failEntries [0x40105c]) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cont_entry : All.allEntries.all (noContOk [0x40105c]) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem sweep_tail : All.allEntries.all (intoOk failMain failMain.tail) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cont_tail : All.allEntries.all (contOk 0x40107b failMain.tail) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem lists_checked :
    (failTable.all fun p =>
      kindMisses 0x5510d8 0x5510e1 p.2 || (p.1 == 0x40107b && p.2 == .call 5)) = true ∧
    (failMain.all fun n => ReleasePC.reached n) = true ∧
    (syscallPCs.all fun pc => !failMain.contains (BitVec.add pc 2).toNat) = true ∧
    (failMain.all fun n => failRun.contains n) = true ∧
    failMain.contains 0x400000 = false := by
  decide +kernel

/-! ### What the arm carries -/

/-- The state byte is not 2, or no child is outstanding and the bytes form of the carried fact
holds. -/
def FailKept (h : List Edge) (s : KernelState) : Prop :=
  Control.gateByte s 0x5510e0 ≠ some 2 ∨ (outstandingChild h = none ∧ Kept s)

/-- `FailKept` while PID 1's visible context is in the arm, and while the write's call is on
top of the call stack. -/
def FailInv (h : List Edge) (s : KernelState) : Prop :=
  (∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ failMain → FailKept h s) ∧
  (Caller h 0x40107b → FailKept h s)

/-- One of the arm's own instructions other than the SYSCALL. -/
theorem failKept_run {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (mem : s.RIP.toNat ∈ failRun) (kept : FailKept h s) :
    FailKept (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨⟨pc, wk⟩, entry, same⟩ := List.mem_map.mp mem
  have at_ : s.RIP = pc := (BitVec.toNat_inj.mp same).symm
  have m := inv.endpoint.refined.machine
  have stores := failBack pc (List.mem_map_of_mem (f := Prod.fst) entry) m active at_ step
  have bytes : ∀ a, 0x5510d8 ≤ a → a < 0x5510e1 →
      Control.gateByte u a = Control.gateByte s a := by
    intro a lo hi
    refine ((failWrites _ entry) inv active at_ step).1 a ?_
    rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp lists_checked.1 _ entry) with
      plain | call
    · exact kind_misses plain lo hi
    · obtain ⟨pcB, kindB⟩ := (Bool.and_eq_true _ _).mp call
      have pcEq : pc = 0x40107b := eq_of_beq pcB
      have kindEq : wk = .call 5 := eq_of_beq kindB
      subst pcEq
      subst kindEq
      exact call_misses
        (main_rsp_src inv src active (by rw [at_]; exact ⟨by decide, by decide, by decide⟩)) lo
  rcases kept with state | ⟨noChild, kept⟩
  · exact .inl (by rw [bytes 0x5510e0 (by decide) (by decide)]; exact state)
  · exact .inr ⟨(child_run h s i u es).trans noChild, kept_run stores bytes kept⟩

/-- The arm's SYSCALL. -/
theorem failKept_issue {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat = 0x40016e) (kept : FailKept h s) :
    FailKept (h ++ [⟨s, .run i, u, es⟩]) u := by
  have at_ : s.RIP = 0x40016e := BitVec.toNat_inj.mp pc
  have bytes : ∀ a, Control.gateByte u a = Control.gateByte s a :=
    fun a => (W400160.write40016e inv active at_ step).1 a id
  have site : s.RIP ∈ syscallPCs := by rw [at_]; decide
  rcases kept with state | ⟨noChild, kept⟩
  · exact .inl (by rw [bytes]; exact state)
  · exact .inr ⟨(child_run h s i u es).trans noChild,
      kept_of_bytes (fun a _ _ => bytes a)
        (fun _ => ready_issue inv.endpoint.refined.machine active site step bytes) kept⟩

/-- An edge that is not PID 1's own instruction, while PID 1 is visible. -/
theorem failKept_other {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    {ctx : Machine.ThreadContext} (vis : Control.scrubContext s = some ctx)
    (kept : FailKept h s) : FailKept (h ++ [⟨s, d, u, es⟩]) u := by
  have mi := src.machine
  rcases kept with state | ⟨noChild, kept⟩
  · refine .inl ?_
    rw [bytes_other src.extra inv mi step notOwn vis (a := 0x5510e0) ⟨by decide, by decide⟩]
    exact state
  · have idle := idle_visible inv mi noChild step notOwn vis
    exact .inr ⟨idle.child, kept_idle idle kept⟩

/-- An edge while PID 1's saved entry is the write. -/
theorem failKept_hidden (frame : FailWriteFrameSrc) {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (caller : Caller h 0x40107b) (hidden : Control.scrubContext s = none)
    (kept : FailKept h s) : FailKept (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨bytes, quiet⟩ := frame inv src step caller hidden
  have range : ∀ a, 0x5510d8 ≤ a → a < 0x5510e1 →
      Control.gateByte u a = Control.gateByte s a :=
    fun a lo hi => bytes a ⟨by omega, by omega⟩
  rcases kept with state | ⟨noChild, kept⟩
  · exact .inl (by rw [range 0x5510e0 (by decide) (by decide)]; exact state)
  · obtain ⟨files, child⟩ := quiet noChild
    exact .inr ⟨child, kept_of_bytes range files kept⟩

/-! ### One edge -/

/-- PID 1's own instruction. -/
theorem fail_run (arrival : FailArrivalSrc) (noChild : FailNoChildSrc)
    (request : RequestFailStateSrc) {n : Nat} (below : RecBelow n)
    {h s w i u es v} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u v)
    (srcU : SourceFacts (h ++ [⟨s, .run i, u, es⟩]) u)
    (small : (h ++ [Edge.mk s (.run i) u es]).length < n)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (skel : Skel failWrite h s) (held : FailInv h s) :
    FailInv (h ++ [⟨s, .run i, u, es⟩]) u := by
  have here := selected_visible active
  -- an instruction of the wrapper other than the SYSCALL, under the call
  have wrapped (c : Caller h 0x40107b) (notSys : s.RIP.toNat ≠ 0x40016e) :
      FailKept (h ++ [⟨s, .run i, u, es⟩]) u := by
    have inW : s.RIP.toNat ∈ failWrite.pcs := skel.inside c _ here
    refine failKept_run inv src active step ?_ (held.2 c)
    simp only [Wrapper.pcs, failWrite, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at inW
    rcases inW with (a | a | a | a) | a | a
    · rw [a]; decide
    · rw [a]; decide
    · rw [a]; decide
    · rw [a]; decide
    · exact (notSys a).elim
    · rw [a]; decide
  refine ⟨?_, ?_⟩
  · intro ctx vis zone
    rcases pid1_run_row_or_syscall inv active step with row | ⟨task, entry, found, phase, _⟩
    · have selU := selected_of_row row active
      cases visible_selected selU vis
      change u.RIP.toNat ∈ failMain at zone
      have notSys : s.RIP.toNat ≠ 0x40016e := by
        intro pc
        obtain ⟨task, entry, found, phase, _⟩ := failWrite_ok.sys_run inv active step pc
        exact Sub.Pid1Stack.noCarries_of_selected selU found (.inl phase)
      rcases List.mem_cons.mp zone with first | tail
      · -- the entry
        have uPC : u.RIP = 0x40105c := BitVec.toNat_inj.mp first
        have from_ := into_plain_src failEntries [0x40105c] sweep_entry cont_entry
          (fun n mem => by rw [List.mem_singleton.mp mem]; decide +kernel)
          inv src active step selU (by rw [first]; exact List.mem_singleton_self _)
        rcases List.mem_append.mp from_ with read | req
        · obtain ⟨h0, s0, w0, tag, body, since, _, _⟩ := arrival inv src active step uPC read
          obtain ⟨rest, split, _⟩ := since.tail
          have lt0 : h0.length < n := by
            have len := congrArg List.length split
            simp only [List.length_append] at len small
            omega
          have record0 := since.inv0.endpoint.memory.record
            ⟨since.sel0.1, since.sel0.2, since.pc0⟩
          have kept0 := kept_of_carried record0 (below.since since invU srcU lt0)
          exact .inr ⟨noChild inv src active step uPC read,
            kept_of_bytes (fun a lo hi => since.static a (.inr ⟨by omega, by omega⟩))
              since.files kept0⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at req
          have state : Control.gateByte s 0x5510e0 = some 3 := by
            rcases req with a | a | a
            · exact request inv src active (.inl (BitVec.toNat_inj.mp a))
            · exact request inv src active (.inr (.inl (BitVec.toNat_inj.mp a)))
            · exact request inv src active (.inr (.inr (BitVec.toNat_inj.mp a)))
          have bytes : ∀ a, Control.gateByte u a = Control.gateByte s a := by
            rcases req with a | a | a
            · exact fun x =>
                (W400980P2.write40100a inv active (BitVec.toNat_inj.mp a) step).1 x id
            · exact fun x =>
                (W400980P2.write40102b inv active (BitVec.toNat_inj.mp a) step).1 x id
            · exact fun x =>
                (W400980P2.write40105a inv active (BitVec.toNat_inj.mp a) step).1 x id
          exact .inl (by rw [bytes, state]; decide)
      · -- past the entry
        rcases into_call failMain failMain.tail 0x40107b sweep_tail cont_tail
            (fun n mem => List.all_eq_true.mp lists_checked.2.1 n (List.mem_cons_of_mem _ mem))
            inv src active step selU tail with inside | c
        · exact failKept_run inv src active step
            (List.contains_iff_mem.mp (List.all_eq_true.mp lists_checked.2.2.2.1 _ inside))
            (held.1 _ here inside)
        · exact wrapped c notSys
    · rw [hidden_of_carries found (.inl phase)] at vis
      cases vis
  · intro c
    rcases caller_snoc skel.below c with ⟨_, old⟩ | ⟨f, _, pc⟩
    · by_cases sys : s.RIP.toNat = 0x40016e
      · exact failKept_issue inv active step sys (held.2 old)
      · exact wrapped old sys
    · have at_ : s.RIP.toNat = 0x40107b := pc
      exact failKept_run inv src active step (by rw [at_]; decide)
        (held.1 _ here (by change s.RIP.toNat ∈ failMain; rw [at_]; decide))

/-- Every other edge. -/
theorem fail_other (frame : FailWriteFrameSrc)
    {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s) (held : FailInv h s) :
    FailInv (h ++ [⟨s, d, u, es⟩]) u := by
  have mi := src.machine
  obtain ⟨nonPid1, keep⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  refine ⟨?_, ?_⟩
  · intro ctx vis zone
    rcases nonPid1.visible ctx vis with seen | ⟨task, entry, value, found, carries, rfl⟩
    · exact failKept_other inv src step notOwn seen (held.1 ctx seen zone)
    · obtain ⟨pc, site, rip⟩ := completed_rip mi found carries value
      have ok := List.all_eq_true.mp lists_checked.2.2.1 pc site
      rw [rip] at zone
      rw [List.contains_iff_mem.mpr zone] at ok
      cases ok
  · intro c
    have old : Caller h 0x40107b := (caller_keep keep _).mp c
    cases vis : Control.scrubContext s with
    | some ctx => exact failKept_other inv src step notOwn vis (held.2 old)
    | none => exact failKept_hidden frame inv src step old vis (held.2 old)

/-! ### The arm -/

/-- The arm's invariant for histories shorter than `n`. -/
theorem fail_level (arrival : FailArrivalSrc) (noChild : FailNoChildSrc)
    (request : RequestFailStateSrc) (frame : FailWriteFrameSrc) {n : Nat}
    (below : RecBelow n) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (small : h.length < n) : FailInv h s := by
  refine srcAlong (A := fun h s => h.length < n → FailInv h s) ?_ ?_ inv src small
  · intro b s _ loaded _
    refine ⟨?_, ?_⟩
    · intro ctx vis zone
      obtain ⟨_, t, found, user⟩ := boot_pid1_process loaded
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      rw [Control.bootContext entry ⟨t, found, user⟩ ctx vis] at zone
      have out := lists_checked.2.2.2.2
      have mem : failMain.contains 0x400000 = true := List.contains_iff_mem.mpr zone
      rw [mem] at out
      cases out
    · rintro ⟨f, head, _⟩
      simp [callStack] at head
  · intro h s w d u es v invS srcS invU srcU step ih small
    have lt : h.length < n := by
      simp only [List.length_append, List.length_cons, List.length_nil] at small
      omega
    have held : FailInv h s := ih invS srcS (Nat.le_refl _) lt
    by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, active⟩ := own
      exact fail_run arrival noChild request below invS srcS invU srcU small active step
        (skel failWrite_ok invS srcS) held
    · exact fail_other frame invS srcS step (fun i eq sel => own ⟨i, eq, sel⟩) held

/-- The FAIL arm at its jump into the record scrub. -/
theorem fail_arm (arrival : FailArrivalSrc) (noChild : FailNoChildSrc)
    (request : RequestFailStateSrc) (frame : FailWriteFrameSrc) :
    ∀ n, RecBelow n → ArmBelow 0x401084 n := by
  intro n below h s w inv src lt sel pc
  rcases (fail_level arrival noChild request frame below inv src lt).1 _
      (selected_visible sel) (by change s.RIP.toNat ∈ failMain; rw [pc]; decide) with
    state | ⟨none, kept⟩
  · exact .inl state
  · exact .inr ⟨none, .inl kept⟩

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt

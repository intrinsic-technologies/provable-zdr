import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtReply
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtScrub
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtWrap
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspBounds

/-! # The model file at the record point: the WEIGHTS tail

The instructions PID 1 runs at the WEIGHTS site while the monitor is in a WEIGHTS phase, from the
`write` wrapper's RET after a chunk that is not the last (`0x400170`) to the WEIGHTS arm's jump
into the record scrub (`0x400e2a`):

* the write loop's tail `0x4031ee .. 0x403221` and the exit `0x402bd8`, `0x402bda`;
* `gate_phase`'s epilogue `0x4057dd .. 0x4057f5`;
* `record_phase`'s epilogue `0x400025 .. 0x400046` with `wipe_images` `0x400047 .. 0x400082`;
* `gate_main`'s body wipe and state check `0x400dc3 .. 0x400e2a`.

One instruction of the tail (`tail_step`) stores bytes only, keeps the descriptor's four bytes, and
lands in the tail, in the record scrub, or on one of the markers `0x400e30`, `0x40114b`. The
three jumps whose other edge leaves the tail are pinned by the WEIGHTS site facts (no retry after
`EINTR`, a chunk is complete, it is not the last); the three RETs return to the continuations the
site facts name. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census WriteCensus

/-! ### Statements -/

/-- The register-relative stores of the WEIGHTS tail. -/
def weightsTailStores : List Nat :=
  [0x403216, 0x4013c0, 0x4013d0, 0x4013d3, 0x4013d7, 0x4013db, 0x4013df, 0x4013e3, 0x4013e7,
   0x4013eb, 0x40003b, 0x40005a, 0x40006d, 0x400080, 0x400dda, 0x400df2, 0x400df5, 0x400df9,
   0x400dfd, 0x400e01, 0x400e05, 0x400e09, 0x400e0d]

/-- Supplier: `Tail.weightsTailKeeps_of`, modulo `BodyLength` and `PhaseStoresKeep`.
PID 1's own instruction at a register-relative store of the WEIGHTS tail keeps the model
descriptor `0x5510dc .. 0x5510df`. -/
def WeightsTailKeeps : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → siteAt h s = .weights →
    s.RIP.toNat ∈ weightsTailStores → Engine.step P s (.run i) = .next u es →
    ∀ a, 0x5510dc ≤ a → a < 0x5510e0 → Control.gateByte u a = Control.gateByte s a

/-! ### The tail -/

/-- The tail's instructions other than its four REP STOS. -/
def tailRows : List (BitVec 64) :=
  [0x400170,
   0x4031ee, 0x4031f2, 0x4031f4, 0x4031f7, 0x4031fd, 0x403200, 0x403206, 0x403209, 0x40320c,
   0x40320e, 0x403214, 0x403216, 0x40321c, 0x403221, 0x402bd8, 0x402bda,
   0x4057dd, 0x4057e4, 0x4057eb, 0x4057ec, 0x4057ee, 0x4057f0, 0x4057f2, 0x4057f4, 0x4057f5,
   0x400025, 0x400028, 0x40002a, 0x40002d, 0x400034, 0x400039, 0x40003e, 0x400043, 0x400046,
   0x400047, 0x400049, 0x400050, 0x400057, 0x40005c, 0x400063, 0x40006a, 0x40006f, 0x400076,
   0x40007d, 0x400082,
   0x400dc3, 0x400dc8, 0x400dca, 0x400dcd, 0x400dd4, 0x400dd8, 0x400dda, 0x400ddd, 0x400de0,
   0x400de3, 0x400de5, 0x400de9, 0x400deb, 0x400df2, 0x400df5, 0x400df9, 0x400dfd, 0x400e01,
   0x400e05, 0x400e09, 0x400e0d, 0x400e11, 0x400e15, 0x400e18, 0x400e1a, 0x400e1d, 0x400e23,
   0x400e2a]

/-- The four REP STOS of the tail: `record_phase`'s stack wipe and `wipe_images`' three. -/
def tailReps : List Nat := [0x40003b, 0x40005a, 0x40006d, 0x400080]

def tailPCs : List Nat := tailRows.map BitVec.toNat ++ tailReps

/-- The instructions handled one by one: the `write` wrapper's RET and three jumps. -/
def tailSpecial : List Nat := [0x400170, 0x4031f2, 0x40320c, 0x403221]

/-- The tail's three RETs to a live frame's continuation. -/
def tailRets : List Nat := [0x4057f5, 0x400046, 0x400082]

/-- Where a tail instruction may go: the tail, the scrub's first instruction, two markers. -/
def tailTargets : List Nat := tailPCs ++ [0x40108a, 0x400e30, 0x40114b]

/-- The instructions of the tail whose write kind misses the descriptor whatever the registers. -/
def tailPlain : List Nat :=
  tailPCs.filter fun n => !weightsTailStores.contains n && n != 0x40003e

/-- The successors of one row of the tail are in `tailTargets`, or it is one of the three RETs. -/
def tailRowOk (pc : BitVec 64) : StepKind → Bool
  | .sys => false
  | .ord _ (.fall nxt) => tailTargets.contains nxt.toNat
  | .ord _ (.branch tgt none) => tailTargets.contains tgt.toNat
  | .ord _ (.branch tgt (some fl)) => tailTargets.contains tgt.toNat && tailTargets.contains fl.toNat
  | .ord _ (.callDirect tgt) => tailTargets.contains tgt.toNat
  | .ord _ (.rep fl) => tailTargets.contains pc.toNat && tailTargets.contains fl.toNat
  | .ord _ .ret => tailRets.contains pc.toNat
  | .ord _ _ => false

/-- A row of the tail (not special) passes `tailRowOk`. -/
def tailOk (p : BitVec 64 × StepKind) : Bool :=
  !(tailPCs.contains p.1.toNat && !tailSpecial.contains p.1.toNat) || tailRowOk p.1 p.2

/-- A write row of the tail's plain instructions misses the descriptor. -/
def tailFdOk (p : BitVec 64 × WriteKind) : Bool :=
  !tailPlain.contains p.1.toNat || kindMisses 0x5510dc 0x5510e0 p.2


set_option maxRecDepth 32768 in
private theorem sweep_tail : All.allEntries.all tailOk = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem sweep_fd : WriteCensus.All.allEntries.all tailFdOk = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem sweep_scrub : All.allEntries.all (plainOk scrubPCs [0x400b5d]) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem lists_checked :
    (tailPCs.all fun n => ReleasePC.reached n) = true ∧
    (scrubPCs.all fun n => ReleasePC.reached n) = true ∧
    Sub.Pid1Stack.rspIn 0x40003e = (0x44bf98, 0x44bf98) := by
  decide +kernel

theorem tail_reached {n : Nat} (mem : n ∈ tailPCs) : ReleasePC.reached n = true :=
  List.all_eq_true.mp lists_checked.1 n mem

theorem scrub_reached {n : Nat} (mem : n ∈ scrubPCs) : ReleasePC.reached n = true :=
  List.all_eq_true.mp lists_checked.2.1 n mem

/-! ### Stores -/

section RecordStosq
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge

private theorem record_stosq_code :
    ∀ x ∈ codeRange 0x40003b [0xf3, 0x48, 0xab], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x3b 3 <;> decide +kernel

private theorem record_stosq_loc :
    Control.locate 0x40003b = some
      ⟨⟨Img.Fn.f_400014.fn, Img.place_f_400014⟩, 2, 10, Img.Fn.f_400014.b2 Img.place_f_400014⟩ := by
  kernel_rfl

/-- `0x40003b` (`rep stosq` in `record_phase`) only stores bytes. -/
theorem record_stosq_back : BackSpec 0x40003b := by
  intro h s i u es m active atPC actual
  obtain ⟨ref, live, _⟩ := m.user active
  have gate := m.gateAt active (by rw [atPC]; decide) (by rw [atPC]; decide)
  have pre : ForAllInputs (RepStosStepPre 0x40003b 8) (attemptState s i.bits) := by
    have g := gate.pre (atPC.symm ▸ record_stosq_loc) i
    rw [atPC] at g
    exact (g.2.2.1 rfl).1
  have fetch : CodeIn (codeRange 0x40003b [0xf3, 0x48, 0xab]) s := m.fetch active record_stosq_code
  have eff := StepEffectRepAt.of_stringModel (pre := RepStosStepPre 0x40003b 8)
    (fun stride => StepEffectRep.repStosStep
      (rep_stosq_zero_effect_step_data 0x40003b 0x48 (by decide))
      (rep_stosq_iter_effect_step_data stride 0x40003b 0x48 (by decide)) fun _ h => h.rcx)
    i.tsc i.pageFaultPresent
  have exactStep := StepExactRepAt.of_stringModel (pre := RepStosStepPre 0x40003b 8)
    (fun stride => StepExactRep.repStosStep
      (rep_stosq_zero_effect_exact_data 0x40003b 0x48 (by decide))
      (rep_stosq_iter_effect_exact_data stride 0x40003b 0x48 (by decide)) fun _ h => h.rcx)
    i.tsc i.pageFaultPresent
  obtain ⟨code, low⟩ := codeAt_of_codeIn (atPC ▸ fetch) (by decide) (by decide)
  have free := refusal_of_codeAt s [0xf3, 0x48, 0xab] (by decide) code low
  obtain ⟨v, ran, _, _, _, ext⟩ := engineStep_of_stepEffectRep s pid1 ref i live (gate.mid i)
    eff exactStep (atPC ▸ fetch) (atPC ▸ pre) free
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans actual)
  exact ⟨_, ext.trans (applyWrites_byteStores _ _)⟩

end RecordStosq

/-- `wipe_images`' three REP STOSB only store bytes. -/
theorem image_wipe_back (site : ByteScrub) (image : site ≠ .terminal) : BackSpec site.pc := by
  intro h s i u es m active atPC actual
  obtain ⟨_, _, ext, _⟩ := image_wipe_run m active site image atPC actual
  exact ⟨_, ext⟩

theorem tailBack : BackRegion tailRows :=
  backRegion_cons (pc := 0x400170) backSpec_ret <|
  backRegion_cons (pc := 0x4031ee) (backSpec_fast Census.F4011a0P08.row4031ee) <|
  backRegion_cons (pc := 0x4031f2) backSpec_jump <|
  backRegion_cons (pc := 0x4031f4) (backSpec_fast Census.F4011a0P08.row4031f4) <|
  backRegion_cons (pc := 0x4031f7) backSpec_jump <|
  backRegion_cons (pc := 0x4031fd) (backSpec_fast Census.F4011a0P08.row4031fd) <|
  backRegion_cons (pc := 0x403200) backSpec_jump <|
  backRegion_cons (pc := 0x403206) (backSpec_fast Census.F4011a0P08.row403206) <|
  backRegion_cons (pc := 0x403209) (backSpec_fast Census.F4011a0P08.row403209) <|
  backRegion_cons (pc := 0x40320c) backSpec_jump <|
  backRegion_cons (pc := 0x40320e) (backSpec_fast Census.F4011a0P08.row40320e) <|
  backRegion_cons (pc := 0x403214) (backSpec_fast Census.F4011a0P08.row403214) <|
  backRegion_cons (pc := 0x403216) (backSpec_fast Census.F4011a0P08.row403216) <|
  backRegion_cons (pc := 0x40321c) (backSpec_fast Census.F4011a0P08.row40321c) <|
  backRegion_cons (pc := 0x403221) backSpec_jump <|
  backRegion_cons (pc := 0x402bd8) (backSpec_fast Census.F4011a0P06.row402bd8) <|
  backRegion_cons (pc := 0x402bda) backSpec_jump <|
  backRegion_cons (pc := 0x4057dd) (backSpec_fast Census.F4011a0P18.row4057dd) <|
  backRegion_cons (pc := 0x4057e4) (backSpec_fast Census.F4011a0P18.row4057e4) <|
  backRegion_cons (pc := 0x4057eb) (backSpec_fast Census.F4011a0P18.row4057eb) <|
  backRegion_cons (pc := 0x4057ec) (backSpec_fast Census.F4011a0P18.row4057ec) <|
  backRegion_cons (pc := 0x4057ee) (backSpec_fast Census.F4011a0P18.row4057ee) <|
  backRegion_cons (pc := 0x4057f0) (backSpec_fast Census.F4011a0P18.row4057f0) <|
  backRegion_cons (pc := 0x4057f2) (backSpec_fast Census.F4011a0P18.row4057f2) <|
  backRegion_cons (pc := 0x4057f4) (backSpec_fast Census.F4011a0P18.row4057f4) <|
  backRegion_cons (pc := 0x4057f5) backSpec_ret <|
  backRegion_cons (pc := 0x400025) (backSpec_gate Census.F400014.row400025) <|
  backRegion_cons (pc := 0x400028) (backSpec_gate Census.F400014.row400028) <|
  backRegion_cons (pc := 0x40002a) (backSpec_gate Census.F400014.row40002a) <|
  backRegion_cons (pc := 0x40002d) (backSpec_gate Census.F400014.row40002d) <|
  backRegion_cons (pc := 0x400034) (backSpec_gate Census.F400014.row400034) <|
  backRegion_cons (pc := 0x400039) (backSpec_gate Census.F400014.row400039) <|
  backRegion_cons (pc := 0x40003e) (backSpec_call (len := 5)) <|
  backRegion_cons (pc := 0x400043) (backSpec_gate Census.F400014.row400043) <|
  backRegion_cons (pc := 0x400046) backSpec_ret <|
  backRegion_cons (pc := 0x400047) (backSpec_gate Census.F400047.row400047) <|
  backRegion_cons (pc := 0x400049) (backSpec_gate Census.F400047.row400049) <|
  backRegion_cons (pc := 0x400050) (backSpec_gate Census.F400047.row400050) <|
  backRegion_cons (pc := 0x400057) (backSpec_gate Census.F400047.row400057) <|
  backRegion_cons (pc := 0x40005c) (backSpec_gate Census.F400047.row40005c) <|
  backRegion_cons (pc := 0x400063) (backSpec_gate Census.F400047.row400063) <|
  backRegion_cons (pc := 0x40006a) (backSpec_gate Census.F400047.row40006a) <|
  backRegion_cons (pc := 0x40006f) (backSpec_gate Census.F400047.row40006f) <|
  backRegion_cons (pc := 0x400076) (backSpec_gate Census.F400047.row400076) <|
  backRegion_cons (pc := 0x40007d) (backSpec_gate Census.F400047.row40007d) <|
  backRegion_cons (pc := 0x400082) backSpec_ret <|
  backRegion_cons (pc := 0x400dc3) (backSpec_gate Census.F400980P1.row400dc3) <|
  backRegion_cons (pc := 0x400dc8) backSpec_jump <|
  backRegion_cons (pc := 0x400dca) (backSpec_gate Census.F400980P1.row400dca) <|
  backRegion_cons (pc := 0x400dcd) (backSpec_gate Census.F400980P1.row400dcd) <|
  backRegion_cons (pc := 0x400dd4) (backSpec_gate Census.F400980P1.row400dd4) <|
  backRegion_cons (pc := 0x400dd8) backSpec_jump <|
  backRegion_cons (pc := 0x400dda) (backSpec_gate Census.F400980P1.row400dda) <|
  backRegion_cons (pc := 0x400ddd) (backSpec_gate Census.F400980P1.row400ddd) <|
  backRegion_cons (pc := 0x400de0) (backSpec_gate Census.F400980P1.row400de0) <|
  backRegion_cons (pc := 0x400de3) backSpec_jump <|
  backRegion_cons (pc := 0x400de5) (backSpec_gate Census.F400980P1.row400de5) <|
  backRegion_cons (pc := 0x400de9) backSpec_jump <|
  backRegion_cons (pc := 0x400deb) (backSpec_gate Census.F400980P1.row400deb) <|
  backRegion_cons (pc := 0x400df2) (backSpec_gate Census.F400980P1.row400df2) <|
  backRegion_cons (pc := 0x400df5) (backSpec_gate Census.F400980P1.row400df5) <|
  backRegion_cons (pc := 0x400df9) (backSpec_gate Census.F400980P1.row400df9) <|
  backRegion_cons (pc := 0x400dfd) (backSpec_gate Census.F400980P1.row400dfd) <|
  backRegion_cons (pc := 0x400e01) (backSpec_gate Census.F400980P1.row400e01) <|
  backRegion_cons (pc := 0x400e05) (backSpec_gate Census.F400980P1.row400e05) <|
  backRegion_cons (pc := 0x400e09) (backSpec_gate Census.F400980P1.row400e09) <|
  backRegion_cons (pc := 0x400e0d) (backSpec_gate Census.F400980P1.row400e0d) <|
  backRegion_cons (pc := 0x400e11) (backSpec_gate Census.F400980P1.row400e11) <|
  backRegion_cons (pc := 0x400e15) (backSpec_gate Census.F400980P1.row400e15) <|
  backRegion_cons (pc := 0x400e18) backSpec_jump <|
  backRegion_cons (pc := 0x400e1a) (backSpec_gate Census.F400980P1.row400e1a) <|
  backRegion_cons (pc := 0x400e1d) backSpec_jump <|
  backRegion_cons (pc := 0x400e23) (backSpec_gate Census.F400980P1.row400e23) <|
  backRegion_cons (pc := 0x400e2a) backSpec_jump <|
  backRegion_nil

/-- A tail instruction only stores bytes. -/
theorem tail_stores {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (inside : s.RIP.toNat ∈ tailPCs) (step : Engine.step P s (.run i) = .next u es) :
    Stores s u := by
  rcases List.mem_append.mp inside with row | rep
  · obtain ⟨pc, mem, same⟩ := List.mem_map.mp row
    exact tailBack pc mem m active (BitVec.toNat_inj.mp same).symm step
  · simp only [tailReps, List.mem_cons, List.not_mem_nil, or_false] at rep
    rcases rep with a | a | a | a
    · exact record_stosq_back m active (BitVec.toNat_inj.mp a) step
    · exact image_wipe_back .p256 (by decide) m active (BitVec.toNat_inj.mp a) step
    · exact image_wipe_back .hkdf (by decide) m active (BitVec.toNat_inj.mp a) step
    · exact image_wipe_back .aes (by decide) m active (BitVec.toNat_inj.mp a) step

/-! ### The descriptor's bytes -/

/-- `0x40003e`'s CALL pushes below `0x44bf98`. -/
private theorem call_slot_misses {s : KernelState} (rsp : (s.regValue .rsp).toNat = 0x44bf98)
    {len : Nat} {a : Nat} (inLo : 0x5510dc ≤ a) : ¬ (WriteKind.call len).MayWrite s a := by
  rintro ⟨j, small, rfl⟩
  have push : pushAddr s = 0x44bf90 := by
    show stackPtr s - 8 = _
    rw [show stackPtr s = s.regValue .rsp from rfl, BitVec.eq_of_toNat_eq (y := 0x44bf98) rsp]
    decide
  rw [push] at inLo
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at inLo
  have lit : (0x44bf90 : BitVec 64).toNat = 0x44bf90 := by decide
  omega

/-- A tail instruction keeps the descriptor's four bytes. -/
theorem tail_fd (keeps : WeightsTailKeepsSrc) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Control.selected s)
    (site : siteAt h s = .weights) (inside : s.RIP.toNat ∈ tailPCs)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ k < 4, Control.gateByte u (0x5510dc + k) = Control.gateByte s (0x5510dc + k) := by
  intro k lt
  by_cases store : s.RIP.toNat ∈ weightsTailStores
  · exact keeps inv src active site store step _ (by omega) (by omega)
  by_cases call : s.RIP.toNat = 0x40003e
  · have at_ : s.RIP = 0x40003e := BitVec.toNat_inj.mp call
    have bound : (Sub.Pid1Stack.rspIn s.RIP.toNat).1 ≤ (s.regValue .rsp).toNat ∧
        (s.regValue .rsp).toNat ≤ (Sub.Pid1Stack.rspIn s.RIP.toNat).2 :=
      Sub.Pid1Stack.rspIn_ctx
        (src.extra.pid1Frames.2.1.visible _ (Control.activeContext active.1 active.2)).1
    rw [call, lists_checked.2.2] at bound
    exact (W400014.write40003e inv active at_ step).1 _
      (call_slot_misses (by omega) (by omega))
  · have plain : s.RIP.toNat ∈ tailPlain := by
      refine List.mem_filter.mpr ⟨inside, ?_⟩
      have notStore : weightsTailStores.contains s.RIP.toNat = false := by
        cases c : weightsTailStores.contains s.RIP.toNat with
        | false => rfl
        | true => exact (store (List.contains_iff_mem.mp c)).elim
      show (!weightsTailStores.contains s.RIP.toNat && s.RIP.toNat != 0x40003e) = true
      rw [notStore]
      simpa using call
    obtain ⟨wk, mem, spec⟩ := WriteCensus.All.writeSpec_of_reached (tail_reached inside)
    have ok := List.all_eq_true.mp sweep_fd _ mem
    simp only [tailFdOk, List.contains_iff_mem.mpr plain, Bool.not_true, Bool.false_or] at ok
    exact (spec inv active rfl step).1 _ (kind_misses ok (by omega) (by omega))

/-! ### Control -/

/-- A tail instruction other than the four special ones lands on `tailTargets`, or is one of the
three RETs and returns to the top frame's continuation. -/
theorem tail_next {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (inside : s.RIP.toNat ∈ tailPCs) (notSpecial : s.RIP.toNat ∉ tailSpecial) :
    u.RIP.toNat ∈ tailTargets ∨
      (s.RIP.toNat ∈ tailRets ∧ ∃ f tail, callStack h = f :: tail ∧ u.RIP = f.continuation) := by
  obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (tail_reached inside)
  have hok := List.all_eq_true.mp sweep_tail (s.RIP, kind) hmem
  have hspec := hspecFn inv active rfl step
  have sel : (tailPCs.contains s.RIP.toNat && !tailSpecial.contains s.RIP.toNat) = true := by
    have notIn : tailSpecial.contains s.RIP.toNat = false := by
      cases c : tailSpecial.contains s.RIP.toNat with
      | false => rfl
      | true => exact (notSpecial (List.contains_iff_mem.mp c)).elim
    rw [List.contains_iff_mem.mpr inside, notIn]
    rfl
  unfold tailOk at hok
  rcases (Bool.or_eq_true _ _).mp hok with skip | hok
  · change (!(tailPCs.contains s.RIP.toNat && !tailSpecial.contains s.RIP.toNat)) = true at skip
    rw [sel] at skip
    cases skip
  change tailRowOk s.RIP kind = true at hok
  have next {n : Nat} (ok : tailTargets.contains n = true) (at_ : u.RIP.toNat = n) :
      u.RIP.toNat ∈ tailTargets := by
    rw [at_]
    exact List.contains_iff_mem.mp ok
  cases kind with
  | sys => cases hok
  | ord se np =>
    obtain ⟨_, _, hnp⟩ := hspec
    cases np with
    | fall nxt =>
      dsimp only [tailRowOk] at hok
      exact .inl (next hok (congrArg BitVec.toNat hnp.1))
    | branch tgt fallOpt =>
      cases fallOpt with
      | none =>
        dsimp only [tailRowOk] at hok
        rcases hnp.2.2.2.2 with ht | ⟨_, hbad, _, _⟩
        · exact .inl (next hok (congrArg BitVec.toNat ht))
        · cases hbad
      | some fl =>
        dsimp only [tailRowOk] at hok
        simp only [Bool.and_eq_true] at hok
        rcases hnp.2.2.2.2 with ht | ⟨f, hf, hrip, _⟩
        · exact .inl (next hok.1 (congrArg BitVec.toNat ht))
        · cases Option.some.inj hf
          exact .inl (next hok.2 (congrArg BitVec.toNat hrip))
    | callDirect tgt =>
      dsimp only [tailRowOk] at hok
      exact .inl (next hok (congrArg BitVec.toNat hnp.1))
    | callIndirect _ => cases hok
    | rep fl =>
      dsimp only [tailRowOk] at hok
      simp only [Bool.and_eq_true] at hok
      rcases hnp.2.2.2 with hsame | hf
      · exact .inl (next hok.1 (congrArg BitVec.toNat hsame))
      · exact .inl (next hok.2 (congrArg BitVec.toNat hf))
    | switch _ => cases hok
    | ret =>
      dsimp only [tailRowOk] at hok
      obtain ⟨lo, hi, opcode⟩ := hnp.1
      obtain ⟨f, tail, head, slot⟩ := retAlignedAt_of_src src inv active lo hi opcode
      have saved := liveFramesAt_of_src src inv f (by rw [head]; exact List.mem_cons_self)
      exact .inr ⟨List.contains_iff_mem.mp hok, f, tail, head,
        hnp.2.trans (saved.stackTop_eq active slot)⟩

/-- One instruction of the tail in a WEIGHTS phase: it only stores bytes, keeps the
descriptor's bytes, and lands in the tail, in the record scrub, or on `0x400e30` or `0x40114b`. -/
theorem tail_step (keeps : WeightsTailKeepsSrc)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s)
    (site : siteAt h s = .weights) (F : Receive.WeightsSiteFacts h s)
    (notWriting : ¬ Receive.WeightsWriting h)
    (step : Engine.step P s (.run i) = .next u es) (inside : s.RIP.toNat ∈ tailPCs) :
    Stores s u ∧
      (∀ k < 4, Control.gateByte u (0x5510dc + k) = Control.gateByte s (0x5510dc + k)) ∧
      (u.RIP.toNat ∈ tailPCs ∨ u.RIP.toNat ∈ scrubPCs ∨ u.RIP.toNat ∈ [0x400e30, 0x40114b]) := by
  have m := inv.endpoint.refined.machine
  refine ⟨tail_stores m active inside step, tail_fd keeps inv src active site inside step, ?_⟩
  have inTail {n : Nat} (mem : n ∈ tailPCs) (at_ : u.RIP.toNat = n) :
      u.RIP.toNat ∈ tailPCs ∨ u.RIP.toNat ∈ scrubPCs ∨ u.RIP.toNat ∈ [0x400e30, 0x40114b] :=
    .inl (at_ ▸ mem)
  by_cases special : s.RIP.toNat ∈ tailSpecial
  · simp only [tailSpecial, List.mem_cons, List.not_mem_nil, or_false] at special
    rcases special with a | a | a | a
    · -- the `write` wrapper's RET returns into the write loop
      have at_ : s.RIP = 0x400170 := BitVec.toNat_inj.mp a
      obtain ⟨_, _, uRIP, _, _, _, _⟩ := Receive.weights_ret_regs (retPC := 0x400170)
        (by decide) m active at_ step
      obtain ⟨rsp, slot⟩ := F.writeRet active at_
      rw [rsp, slot] at uRIP
      exact inTail (n := 0x4031ee) (by decide) (by rw [uRIP]; rfl)
    · -- no retry after `EINTR`
      have at_ : s.RIP = 0x4031f2 := BitVec.toNat_inj.mp a
      obtain ⟨_, _, _, _, uRIP⟩ := Receive.weights_jcc_exact (pc := 0x4031f2)
        (f := .jcc8 4 0xec) (by simp [Receive.weightsJumps]) m active at_ step
      dsimp only at uRIP
      rw [F.eintr active at_] at uRIP
      simp only [Bool.false_eq_true, ↓reduceIte] at uRIP
      exact inTail (n := 0x4031f4) (by decide) (by rw [uRIP]; rfl)
    · -- the chunk is complete
      have at_ : s.RIP = 0x40320c := BitVec.toNat_inj.mp a
      obtain ⟨_, _, _, _, uRIP⟩ := Receive.weights_jcc_exact (pc := 0x40320c)
        (f := .jcc8 5 0xd2) (by simp [Receive.weightsJumps]) m active at_ step
      rcases F.chunkDone active at_ with cond | writing
      · dsimp only at uRIP
        rw [cond] at uRIP
        simp only [Bool.false_eq_true, ↓reduceIte] at uRIP
        exact inTail (n := 0x40320e) (by decide) (by rw [uRIP]; rfl)
      · exact (notWriting writing).elim
    · -- the chunk is not the last
      have at_ : s.RIP = 0x403221 := BitVec.toNat_inj.mp a
      obtain ⟨_, _, _, _, uRIP⟩ := Receive.weights_jcc_exact (pc := 0x403221)
        (f := .jcc32 5 0xfffff9b1) (by simp [Receive.weightsJumps]) m active at_ step
      rcases F.notLast active at_ with cond | writing
      · dsimp only at uRIP
        rw [cond] at uRIP
        simp only [↓reduceIte] at uRIP
        exact inTail (n := 0x402bd8) (by decide) (by rw [uRIP]; rfl)
      · exact (notWriting writing).elim
  · rcases tail_next inv src active step inside special with tgt | ⟨ret, f, tail, head, uRIP⟩
    · rcases List.mem_append.mp tgt with t | other
      · exact .inl t
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
        rcases other with a | a | a
        · exact .inr (.inl (by rw [a]; decide))
        · exact .inr (.inr (by rw [a]; decide))
        · exact .inr (.inr (by rw [a]; decide))
    · have cont {c : BitVec 64}
          (fact : ∃ f tail, callStack h = f :: tail ∧ f.continuation = c) :
          u.RIP = c := by
        obtain ⟨f', tail', head', cont'⟩ := fact
        rw [head] at head'
        cases (List.cons.inj head').1
        exact uRIP.trans cont'
      simp only [tailRets, List.mem_cons, List.not_mem_nil, or_false] at ret
      rcases ret with a | a | a
      · have at_ : s.RIP = 0x4057f5 := BitVec.toNat_inj.mp a
        exact inTail (n := 0x400025) (by decide)
          (by rw [cont (F.phaseRet active at_)]; rfl)
      · have at_ : s.RIP = 0x400046 := BitVec.toNat_inj.mp a
        exact inTail (n := 0x400dc3) (by decide)
          (by rw [cont (F.recordRet active at_)]; rfl)
      · have at_ : s.RIP = 0x400082 := BitVec.toNat_inj.mp a
        exact inTail (n := 0x400043) (by decide)
          (by rw [cont (F.wipeRet active at_)]; rfl)

/-- One instruction of the record scrub lands in the scrub or on the record point. -/
theorem scrub_next {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (inside : s.RIP.toNat ∈ scrubPCs) :
    u.RIP.toNat ∈ scrubPCs ∨ u.RIP.toNat = 0x400b5d := by
  obtain ⟨_, _, next⟩ := plain_run scrubPCs [0x400b5d] sweep_scrub
    (fun n mem => scrub_reached mem) inv active step inside
  rcases next with a | b
  · exact .inl a
  · exact .inr (List.mem_singleton.mp b)

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt

import ProvableZdr.Gate.Proof.Sub.Kept.LibRowsSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSrc
import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyControl

/-! # memcpy never moves its pointer below its destination

`memcpy` (`0x4067f0 .. 0x40681e`) saves its destination in `rax` (`mov %rdi,%rax`) and never
writes `rax` again; only its three `rep movs` move `rdi`, one element per step, upwards. `CopyInv`:
at every reachable state, every visible PID-1 context past the first instruction has
`rax ≤ rdi`, for every caller. A walk over memcpy's PCs in the shape of
`Pid1Entries.Wipe.inv_of`; the only step that needs more than the register effects is a `rep movs`
iteration, where `rdi + width` must not wrap: the provenance table bounds that element inside its
object (`pointerStore_of_table`), and every object of memcpy's three stores starts above `8` and
ends below `2 ^ 64` (`coverOK`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.LibStores
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge X86Proofs CallSetup Census.Prov
open ProvableZdr.Gate.Contracts.Wire (MemcpyPlain MemcpyPart MemcpyRegs memcpyCarry memcpy_plain_step
  memcpy_step_registers memcpy_empty_registers memcpy_step_keeps)

/-! ### Statements -/

/-- memcpy's PCs after `mov %rdi,%rax`, through its last `rep movs`. -/
def copyPCs : List Nat :=
  [0x4067f3, 0x4067f6, 0x4067f9, 0x4067fd, 0x406800, 0x406804, 0x406807, 0x406809, 0x40680c,
   0x40680f, 0x406813, 0x406816, 0x406819, 0x40681c]

/-- The walk's sources: memcpy's entry and `copyPCs`. -/
def copySrcs : List Nat := 0x4067f0 :: copyPCs

/-- Past memcpy's first instruction, `rdi` is not below the destination `rax`. -/
def CopyFact (ctx : ThreadContext) : Prop :=
  ctx.RIP.toNat ∈ copyPCs → (ctx.get .rax).toNat ≤ (ctx.get .rdi).toNat

def CopyInv (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → CopyFact ctx

/-! ### The objects of memcpy's stores -/

/-- The object starts at least 8 bytes in and ends below `2 ^ 64`. -/
def coverOK (alt : PointerAlternative) : Bool :=
  match alt.object.start.base, alt.object.start.offset with
  | .constant c, .ofNat o => decide (8 ≤ c + o) && decide (c + o + alt.object.capacity < 2 ^ 64)
  | .phase, .ofNat o =>
      decide (8 ≤ Control.phaseSP + o) && decide (Control.phaseSP + o + alt.object.capacity < 2 ^ 64)
  | _, _ => false

theorem coverOK_at {alt : PointerAlternative} (ok : coverOK alt = true) {h : List Edge} {a : Nat}
    (start : alt.object.start.At h a) : 8 ≤ a ∧ a + alt.object.capacity < 2 ^ 64 := by
  obtain ⟨b, denotes, addr⟩ := start
  unfold coverOK at ok
  revert ok denotes addr
  cases alt.object.start.base with
  | constant c =>
    cases alt.object.start.offset with
    | ofNat o =>
      intro ok denotes addr
      change b = c at denotes
      subst denotes
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [Int.ofNat_eq_natCast] at addr
      omega
    | negSucc _ => intro ok; cases ok
  | phase =>
    cases alt.object.start.offset with
    | ofNat o =>
      intro ok denotes addr
      change b = Control.phaseSP at denotes
      subst denotes
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [Int.ofNat_eq_natCast] at addr
      omega
    | negSucc _ => intro ok; cases ok
  | argument _ _ _ => intro ok; cases ok

/-- The store of the table at `MemcpyPlain.pc` is a `rep` of width `w` whose objects all pass `coverOK`. -/
def repSiteOK (pc w : Nat) : Bool :=
  match pointerStoreAt pc with
  | some site => decide (site.kind = .rep w) && site.alternatives.all coverOK
  | none => false

set_option maxRecDepth 65536 in
theorem copySites_ok : repSiteOK 0x406807 1 && repSiteOK 0x406813 8 && repSiteOK 0x40681c 1 = true :=
  by decide +kernel

theorem part_site (p : MemcpyPart) : repSiteOK p.pc.toNat p.width = true := by
  have k := copySites_ok
  simp only [Bool.and_eq_true] at k
  cases p
  · exact k.1.1
  · exact k.1.2
  · exact k.2

/-- A `rep movs` iteration of memcpy does not wrap `rdi`. -/
theorem move_nowrapS {h s} (sf : SourceFacts h s) (active : Control.selected s)
    (p : MemcpyPart) (pc : s.RIP = p.pc)
    (nz : s.regValue .rcx ≠ 0) : (s.regValue .rdi).toNat + p.width < 2 ^ 64 := by
  have parts := parts_of_src sf
  have reach : ReleasePC.reached s.RIP.toNat = true := by rw [pc]; cases p <;> decide +kernel
  have facts : HoldsAt gateTable h s (ThreadContext.capture s) :=
    parts.table.1 active (by simp [gateTable, ThreadContext.capture, reach])
  have ok := part_site p
  rw [← pc] at ok
  unfold repSiteOK at ok
  split at ok
  · rename_i site found
    rw [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨kind, alts⟩ := ok
    obtain ⟨alt, altMem, ⟨a, start, _, inside⟩, _⟩ := pointerStore_of_table facts found
    obtain ⟨lo, hi⟩ := coverOK_at (List.all_eq_true.mp alts alt altMem) start
    have wpos : 1 ≤ p.width ∧ p.width ≤ 8 := by cases p <;> decide
    have may : site.kind.MayWrite ((ThreadContext.capture s).install s)
        ((s.regValue .rdi + BitVec.ofNat 64 (p.width - 1)).toNat) := by
      rw [kind]
      simp only [WriteCensus.WriteKind.MayWrite]
      exact ⟨by simpa using nz, p.width - 1, by omega, by simp⟩
    have within := inside _ may
    have e : (s.regValue .rdi + BitVec.ofNat 64 (p.width - 1)).toNat =
        ((s.regValue .rdi).toNat + (p.width - 1)) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.width - 1 < 2 ^ 64)]
    rw [e] at within
    have lt := (s.regValue .rdi).isLt
    by_cases wrap : (s.regValue .rdi).toNat + (p.width - 1) < 2 ^ 64
    · rw [Nat.mod_eq_of_lt wrap] at within
      omega
    · have : ((s.regValue .rdi).toNat + (p.width - 1)) % 2 ^ 64 =
          (s.regValue .rdi).toNat + (p.width - 1) - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · cases ok

/-! ### One instruction -/

theorem plain_keep (op : MemcpyPlain) (ne : op ≠ .save) (r : MemcpyRegs) (c : Bool) :
    (op.update r c).ax = r.ax ∧ (op.update r c).di = r.di := by
  cases op <;> first | exact (ne rfl).elim | exact ⟨rfl, rfl⟩

theorem plain_fact {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (op : MemcpyPlain) (pc : s.RIP = op.pc)
    (old : op ≠ .save → (s.regValue .rax).toNat ≤ (s.regValue .rdi).toNat) :
    (u.regValue .rax).toNat ≤ (u.regValue .rdi).toNat := by
  obtain ⟨_, _, regs, _⟩ := memcpy_plain_step inv.endpoint.refined.machine active op pc i step
  have ax : u.regValue .rax = (op.update (MemcpyRegs.read s) (memcpyCarry s)).ax :=
    congrArg MemcpyRegs.ax regs
  have di : u.regValue .rdi = (op.update (MemcpyRegs.read s) (memcpyCarry s)).di :=
    congrArg MemcpyRegs.di regs
  rw [ax, di]
  by_cases sv : op = .save
  · subst sv
    exact Nat.le_refl _
  · obtain ⟨a, d⟩ := plain_keep op sv (MemcpyRegs.read s) (memcpyCarry s)
    rw [a, d]
    exact old sv

theorem move_factS {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (p : MemcpyPart) (pc : s.RIP = p.pc)
    (old : (s.regValue .rax).toNat ≤ (s.regValue .rdi).toNat) :
    (u.regValue .rax).toNat ≤ (u.regValue .rdi).toNat := by
  have m := inv.endpoint.refined.machine
  obtain ⟨ax, _, _⟩ := memcpy_step_keeps m active p pc i step
  rw [ax]
  by_cases z : s.regValue .rcx = 0
  · obtain ⟨_, rd, _, _⟩ := memcpy_empty_registers m active p pc i step z
    have e : u.regValue .rdi = s.regValue .rdi := rd
    rw [e]
    exact old
  · obtain ⟨_, rd, _, _⟩ := memcpy_step_registers m active p pc i step z
    have e : u.regValue .rdi = s.regValue .rdi + BitVec.ofNat 64 p.width := rd
    rw [e, add_toNat_of_lt (move_nowrapS sf active p pc z)]
    omega

theorem bv_of_nat {x : BitVec 64} {n : Nat} (e : x.toNat = n) (lt : n < 2 ^ 64 := by decide) :
    x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [e]
  simp [Nat.mod_eq_of_lt lt]

theorem copy_stepS {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (src : s.RIP.toNat ∈ copySrcs)
    (old : CopyFact (ThreadContext.capture s)) : CopyFact (ThreadContext.capture u) := by
  intro _
  change (u.regValue .rax).toNat ≤ (u.regValue .rdi).toNat
  have prior : s.RIP.toNat ∈ copyPCs → (s.regValue .rax).toNat ≤ (s.regValue .rdi).toNat := old
  have plain (op : MemcpyPlain) (n : Nat) (e : s.RIP.toNat = n) (eq : op.pc = BitVec.ofNat 64 n)
      (inC : op ≠ .save → n ∈ copyPCs) := plain_fact inv active step op
    ((bv_of_nat e (e ▸ s.RIP.isLt)).trans eq.symm)
    (fun ne => prior (e ▸ inC ne))
  have move (p : MemcpyPart) (n : Nat) (e : s.RIP.toNat = n) (eq : p.pc = BitVec.ofNat 64 n)
      (inC : n ∈ copyPCs) := move_factS inv sf active step p
    ((bv_of_nat e (e ▸ s.RIP.isLt)).trans eq.symm) (prior (e ▸ inC))
  simp only [copySrcs, copyPCs, List.mem_cons, List.not_mem_nil, or_false] at src
  rcases src with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · exact plain .save _ e rfl (fun ne => (ne rfl).elim)
  · exact plain .low _ e rfl (fun _ => by decide)
  · exact plain .neg _ e rfl (fun _ => by decide)
  · exact plain .align _ e rfl (fun _ => by decide)
  · exact plain .cmp _ e rfl (fun _ => by decide)
  · exact plain .choose _ e rfl (fun _ => by decide)
  · exact plain .leadCount _ e rfl (fun _ => by decide)
  · exact move .lead _ e rfl (by decide)
  · exact plain .subtract _ e rfl (fun _ => by decide)
  · exact plain .wordCount _ e rfl (fun _ => by decide)
  · exact plain .divide _ e rfl (fun _ => by decide)
  · exact move .words _ e rfl (by decide)
  · exact plain .remainder _ e rfl (fun _ => by decide)
  · exact plain .tailCount _ e rfl (fun _ => by decide)
  · exact move .tail _ e rfl (by decide)

/-! ### The walk -/

set_option maxRecDepth 32768 in
theorem copySweep : Census.All.allEntries.all (Pid1Entries.intoOk copySrcs copyPCs) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem copyCalls : Census.All.allEntries.all (Pid1Entries.callOk copyPCs) = true := by
  decide +kernel

/-- `copyPCs` are reached gate PCs, no crypto call returns to one and no syscall completes at
one; neither the entry point nor a read continuation is among them. -/
def copyListOK : Bool :=
  (copyPCs.all fun n => ReleasePC.reached n && ReleasePC.cryptoCalls.all fun row => row.2.2 != n) &&
  ((Coverage.syscallRows.map Prod.fst).all fun n =>
    decide (n + 2 < 2 ^ 64) && !copyPCs.contains (n + 2)) &&
  !copyPCs.contains 0x400000 && !copyPCs.contains 0x400b7e && !copyPCs.contains 0x400cf0

set_option maxRecDepth 32768 in
theorem copyList_ok : copyListOK = true := by decide +kernel

theorem copyBounds : ∀ n ∈ copyPCs, ReleasePC.reached n = true ∧
    ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ n := by
  intro n mem
  have k := copyList_ok
  simp only [copyListOK, Bool.and_eq_true] at k
  have ok := List.all_eq_true.mp k.1.1.1.1 n mem
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at ok
  exact ⟨ok.1, ok.2⟩

theorem fact_completed {entry : SyscallEntry} (measured : Coverage.MeasuredEntry entry)
    (v : BitVec 64) : CopyFact (entry.complete v) := by
  obtain ⟨pc, rip, regs, _⟩ := measured
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst :=
    List.mem_map.mpr ⟨_, regs.row, rfl⟩
  have k := copyList_ok
  simp only [copyListOK, Bool.and_eq_true] at k
  have ok := List.all_eq_true.mp k.1.1.1.2 _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  intro target
  rw [Census.syscallComplete_rip, rip, Pid1Entries.Tail.toNat_add_two, Nat.mod_eq_of_lt ok.1]
    at target
  simp_all

theorem copy_boot {b s} (loaded : sBoot installed gateElf b = some s) : CopyInv s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  intro ctx vis
  rw [Control.activeContext sel.1 sel.2] at vis
  cases Option.some.inj vis
  have at_ : (ThreadContext.capture s).RIP.toNat = 0x400000 := by
    change s.RIP.toNat = 0x400000
    rw [bm.entry]
    rfl
  intro target
  rw [at_] at target
  exact absurd target (by decide)

/-- `CopyInv` at every reachable state. -/
theorem copy_invS {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s) : CopyInv s := by
  refine (History.historyOfInvariant (A := fun h s => SourceFacts h s → CopyInv s)
    (fun _ loaded _ => copy_boot loaded) ?_ inv).1 sf
  intro h e held _ w source step sfU
  have sfS : SourceFacts h e.before := src_prefix sfU (tail := []) rfl
  have heldS := held sfS
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    intro ctx vis
    rcases Census.pid1_run_row_or_syscall source active step with
      row | ⟨task, entry, found, phase, _⟩
    · have selU := Pid1Entries.selected_of_row row active
      cases Pid1Entries.visible_selected selU vis
      intro target
      rcases Pid1Entries.Wipe.into_cryptoS copySrcs copyPCs copySweep
          copyCalls copyBounds source sfS active step selU target with src | ⟨f, tail, head, call, landed⟩
      · exact copy_stepS source sfS active step src
          (heldS (ThreadContext.capture s) (Control.activeContext active.1 active.2)) target
      · exfalso
        have k := copyList_ok
        simp only [copyListOK, Bool.and_eq_true] at k
        rcases Pid1Entries.readCall_continuation (h := h) (by rw [head]; exact List.mem_cons_self)
            call with ⟨_, cont⟩ | ⟨_, cont⟩
        · change u.RIP.toNat ∈ copyPCs at target
          rw [landed, cont] at target
          exact absurd target (by decide)
        · change u.RIP.toNat ∈ copyPCs at target
          rw [landed, cont] at target
          exact absurd target (by decide)
    · rw [Pid1Entries.hidden_of_carries found (Or.inl phase)] at vis
      cases vis
  · have mi := sfS.machine
    obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers source mi step
      (fun i eq sel => own ⟨i, eq, sel⟩)
    intro ctx vis
    rcases frame.visible ctx vis with old | ⟨task, entry, v, found, carries, rfl⟩
    · exact heldS ctx old
    · exact fact_completed (Sub.Pid1Stack.measured_of_carries mi found carries) v

end ProvableZdr.Gate.Proof.Sub.Kept.LibStores

import ProvableZdr.Gate.Proof.Sub.SealSite.PlainNoChild
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepPipes
import ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4066d0
import ProvableZdr.Gate.Proof.WriteCensus.SpecialRows
import ProvableZdr.Gate.Census.Rows.F4066d0

/-! The reply plaintext, the cleared record: `Zeroed`.

The request arm clears the record past its tag: `memset(0x5510f5, 0, 0x361d)`, called at 0x402bfc
after `xor esi, esi` at 0x402bfa. `zeroed` proves that at the tag store 0x402c02 those bytes are
zero.

The proof walks from the `xor` to the tag store along the row `Memset1` of the "kept since"
engine, which gives the split of the history and the fact that PID 1 stays on the row. The walk
carries its own content facts (`Mine`) beside the launch track's position facts (`MemsetStage`,
`memset_run_step`): the fill byte is zero, so `rax` is zero from the `imul` on, and every byte
between the record's fifth byte and `rdi` is zero during the three `rep stos`.

Named hypotheses: `Memset1` holds (the engine); the main proof's source facts at every reached state. -/
namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open ProvableZdr.Gate.Proof.CallSetup ProvableZdr.Gate.Proof.Census ProvableZdr.Gate.Proof.WriteCensus
open ProvableZdr.Gate.Proof.Sub.Kept ProvableZdr.Gate.Proof.Launch ProvableZdr.Gate.CryptoBridge X86Proofs.Lift

/-- The bytes of the record past its tag and below `top` are zero. -/
def ZeroBelow (t : KernelState) (top : Nat) : Prop :=
  ∀ a, 0x5510f5 ≤ a → a < top → Control.gateByte t a = some 0

theorem ZeroBelow.of_bytes {t u : KernelState} {top : Nat} (zero : ZeroBelow t top)
    (bytes : ∀ a, Control.gateByte u a = Control.gateByte t a) : ZeroBelow u top :=
  fun a lo hi => (bytes a).trans (zero a lo hi)

theorem storedByte_zero {n : Nat} (k : Nat) : storedByte (0 : BitVec n) k = 0 := by
  apply UInt8.toNat_inj.mp
  simp [storedByte]

/-! ### One `rep stos` step -/

theorem rep_reg_kept {s : KernelState} {width : Nat} {pc : BitVec 64} {len : Nat} (g : BitVec 5)
    (h1 : g ≠ 1) (h7 : g ≠ 7) : Component.reg g ∉ (repStosStepEffect width pc len s).components := by
  unfold repStosStepEffect
  split
  · simp [Effect.components]; exact ⟨h7, h1⟩
  · simp [repStosIterEffect, Effect.components]; exact ⟨h7, h1⟩

theorem rep_spec (p : Receive.WeightsMemsetRep) : WriteSpec p.pc (.rep p.width) := by
  cases p
  · exact SpecialRows.w406704
  · exact SpecialRows.w406709
  · exact SpecialRows.w40670f

/-- One step of a `rep stos` of the `memset` that stores zeros upward from the record's fifth
byte: the zeros reach the new `rdi`, and at the exit `rdi` has advanced by the whole count. -/
theorem rep_fill {h : List Edge} {t u : KernelState} {w w1 : Cursor} {i : StepInputs} {es : List Event}
    (inv : Invariant installed h t w) (inv1 : Invariant installed (h ++ [⟨t, .run i, u, es⟩]) u w1)
    (sel : Control.selected t) (p : Receive.WeightsMemsetRep) (ip : t.RIP = p.pc)
    (run : Engine.step P t (.run i) = .next u es)
    (rax : t.regValue .rax = 0) (lo : 0x5510f5 ≤ (t.regValue .rdi).toNat)
    (room : (t.regValue .rdi).toNat + (t.regValue .rcx).toNat * p.width ≤ 0x554712)
    (zero : ZeroBelow t (t.regValue .rdi).toNat) :
    u.regValue .rax = 0 ∧ ZeroBelow u (u.regValue .rdi).toNat ∧
    (u.RIP = p.pc ∨ u.RIP = p.pc + BitVec.ofNat 64 p.code.length) ∧
    (u.RIP = p.pc + BitVec.ofNat 64 p.code.length →
      (u.regValue .rdi).toNat = (t.regValue .rdi).toNat + (t.regValue .rcx).toNat * p.width) := by
  have m := inv.endpoint.refined.machine
  obtain ⟨_, selU, holds, _, _⟩ := Receive.weights_memset_stos_step m sel p ip i run
  have frame := (rep_spec p inv sel ip run).1
  have raxK : u.regValue .rax = t.regValue .rax :=
    holds.agrees.agree (.reg 0) (rep_reg_kept 0 (by decide) (by decide)) rfl
  have raxU : u.regValue .rax = 0 := raxK.trans rax
  by_cases z : t.regValue .rcx = 0
  · have rcx0 : X86Proofs.rcx.read (attemptState t i.bits) = 0 := z
    simp only [repStosStepEffect, rcx0, ↓reduceIte] at holds
    have ripU : u.RIP = p.pc + BitVec.ofNat 64 p.code.length := holds.rip
    have rdiU : u.regValue .rdi = t.regValue .rdi := holds.writes.1
    refine ⟨raxU, ?_, .inr ripU, ?_⟩
    · intro a alo ahi
      rw [frame a (fun may => may.1 z)]
      exact zero a alo (by rw [rdiU] at ahi; exact ahi)
    · intro _
      rw [rdiU, z]
      simp
  · have rcxNz : X86Proofs.rcx.read (attemptState t i.bits) ≠ 0 := z
    have pos : 1 ≤ (t.regValue .rcx).toNat := by
      have ne : (t.regValue .rcx).toNat ≠ 0 := fun h0 => z (BitVec.eq_of_toNat_eq h0)
      omega
    simp only [repStosStepEffect, rcxNz, ↓reduceIte] at holds
    have width : 8 * p.width / 8 = p.width := Nat.mul_div_cancel_left _ (by decide)
    have one : p.width ≤ (t.regValue .rcx).toNat * p.width := Nat.le_mul_of_pos_left _ pos
    have rdiW : u.regValue .rdi = t.regValue .rdi + BitVec.ofNat 64 (8 * p.width / 8) := holds.writes.1
    have value : (Operand.reg 0 : Operand (8 * p.width)).read (attemptState t i.bits) = 0 := by
      cases p
      · change (t.regValue .rax).setWidth 8 = 0
        rw [rax]; rfl
      · change t.regValue .rax = 0
        exact rax
      · change (t.regValue .rax).setWidth 8 = 0
        rw [rax]; rfl
    have memW : memLoad u.external (t.regValue .rdi) (8 * p.width) =
        (Operand.reg 0 : Operand (8 * p.width)).read (attemptState t i.bits) := holds.writes.2.2
    rw [value] at memW
    have ripW : u.RIP = (if t.regValue .rcx - 1 = 0 then p.pc + BitVec.ofNat 64 p.code.length else p.pc) :=
      holds.rip
    have rdiU : (u.regValue .rdi).toNat = (t.regValue .rdi).toNat + p.width := by
      rw [rdiW, width, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := p.width) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have zeroU : ZeroBelow u (u.regValue .rdi).toNat := by
      intro a alo ahi
      rw [rdiU] at ahi
      by_cases old : a < (t.regValue .rdi).toNat
      · rw [frame a (fun may => store_misses (lo := (t.regValue .rdi).toNat) rfl (by omega) (.inl old) may.2)]
        exact zero a alo old
      · have byte := Receive.weights_bss_word_byte inv1.endpoint.refined.machine selU (t.regValue .rdi)
          (0 : BitVec (8 * p.width)) memW (a - (t.regValue .rdi).toNat) (by rw [width]; omega) (by omega)
          (by omega)
        rw [show (t.regValue .rdi).toNat + (a - (t.regValue .rdi).toNat) = a by omega, storedByte_zero] at byte
        exact byte
    refine ⟨raxU, zeroU, ?_, ?_⟩
    · by_cases last : t.regValue .rcx - 1 = 0
      · exact .inr (ripW.trans (ite_eq_left_of_eq_true _ _ (eq_true last)))
      · exact .inl (ripW.trans (ite_eq_right_of_eq_false _ _ (eq_false last)))
    · intro out
      by_cases last : t.regValue .rcx - 1 = 0
      · have single : (t.regValue .rcx).toNat = 1 := by bv_omega
        rw [rdiU, single, Nat.one_mul]
      · exfalso
        have stay : u.RIP = p.pc := ripW.trans (ite_eq_right_of_eq_false _ _ (eq_false last))
        rw [stay] at out
        cases p <;> exact absurd out (by decide)

/-! ### The walk's content facts -/

/-- The PCs of the `memset`. -/
theorem memset_pc {dst count : Nat} {s : KernelState} (st : MemsetStage dst count s) :
    0x4066d0 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x406714 := by
  cases st <;> first
    | (rename_i a _ _ _; rw [a]; decide)
    | (rename_i a _ _; rw [a]; decide)
    | (rename_i a _; rw [a]; decide)
    | (rename_i a; rw [a]; decide)

/-- What the walk knows inside the `memset` beyond the launch track's `MemsetStage`: the fill
byte is zero, then the count register of the `movzx`, then `rax` and the bytes below `rdi`, and
after the last `rep stos` the whole range. -/
structure Mine (t : KernelState) : Prop where
  sil : t.RIP.toNat ≤ 0x4066d6 → (t.regValue .rsi).setWidth 8 = (0 : BitVec 8)
  count : 0x4066da ≤ t.RIP.toNat → t.RIP.toNat ≤ 0x4066e4 → t.regValue .rcx = 0
  fill : 0x4066e8 ≤ t.RIP.toNat → t.RIP.toNat ≤ 0x40670f →
    t.regValue .rax = 0 ∧ ZeroBelow t (t.regValue .rdi).toNat
  full : 0x406711 ≤ t.RIP.toNat → ZeroBelow t 0x554712

theorem Mine.early {t : KernelState} {c : Nat} (ip : t.RIP.toNat = c) (hi : c ≤ 0x4066d6)
    (v : (t.regValue .rsi).setWidth 8 = (0 : BitVec 8)) : Mine t :=
  ⟨fun _ => v, fun lo _ => by omega, fun lo _ => by omega, fun lo => by omega⟩

theorem Mine.mid {t : KernelState} {c : Nat} (ip : t.RIP.toNat = c) (lo : 0x4066da ≤ c) (hi : c ≤ 0x4066e4)
    (v : t.regValue .rcx = 0) : Mine t :=
  ⟨fun _ => by omega, fun _ _ => v, fun lo _ => by omega, fun lo => by omega⟩

theorem Mine.filling {t : KernelState} {c : Nat} (ip : t.RIP.toNat = c) (lo : 0x4066e8 ≤ c)
    (hi : c ≤ 0x40670f) (rax : t.regValue .rax = 0) (zero : ZeroBelow t (t.regValue .rdi).toNat) : Mine t :=
  ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => ⟨rax, zero⟩, fun lo => by omega⟩

theorem Mine.filled {t : KernelState} {c : Nat} (ip : t.RIP.toNat = c) (lo : 0x406711 ≤ c)
    (zero : ZeroBelow t 0x554712) : Mine t :=
  ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => zero⟩

/-- A step between two filling positions that keeps `rax`, `rdi` and the bytes. -/
theorem Mine.keep {t u : KernelState} (mine : Mine t) {c n : Nat} (tip : t.RIP.toNat = c)
    (uip : u.RIP.toNat = n) (lo : 0x4066e8 ≤ c) (hi : c ≤ 0x40670f) (lo' : 0x4066e8 ≤ n) (hi' : n ≤ 0x40670f)
    (rax : u.regValue .rax = t.regValue .rax) (rdi : u.regValue .rdi = t.regValue .rdi)
    (bytes : ∀ a, Control.gateByte u a = Control.gateByte t a) : Mine u := by
  obtain ⟨rax0, zero⟩ := mine.fill (by omega) (by omega)
  exact .filling uip lo' hi' (rax.trans rax0) (by rw [rdi]; exact zero.of_bytes bytes)

/-- The walk from the `xor esi, esi` to the tag store: at the CALL, inside the `memset`, back at
the tag store, and one step past it. -/
inductive Walk (t : KernelState) : Prop where
  | call (solo : Solo pid1 t) (ip : t.RIP = 0x402bfc) (rsp : t.regValue .rsp = 0x4479d0)
      (rdi : t.regValue .rdi = 0x5510f5) (rdx : t.regValue .rdx = 0x361d) (rsi : t.regValue .rsi = 0)
  | body (solo : Solo pid1 t) (ms : MemsetStage 0x5510f5 0x361d t) (rbx r12 r13 r14 r15 : BitVec 64)
      (regs : MemsetCalleeRegs t rbx r12 r13 r14 r15) (sw : SlotWord t 0x402c02) (mine : Mine t)
  | done (solo : Solo pid1 t) (ip : t.RIP = 0x402c02) (zero : ZeroBelow t 0x554712)
  | off (solo : Solo pid1 t) (ip : t.RIP = 0x402c0c)

theorem Walk.solo {t : KernelState} (walk : Walk t) : Solo pid1 t := by
  cases walk <;> assumption

/-! ### The start: the `xor` at 0x402bfa -/

theorem notSelected {s : KernelState} (on : Control.selected s)
    (c : KernelData.PendingSyscall s.external pid1) : False := by
  have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have user := on.2
  rw [task] at user
  simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at user

/-- What the launch track's stage invariant gives at the `xor esi, esi` before the first
`memset`. -/
structure AtXor (s : KernelState) : Prop where
  solo : Solo pid1 s
  rsp : s.regValue .rsp = 0x4479d0
  rdi : s.regValue .rdi = 0x5510f5
  rdx : s.regValue .rdx = 0x361d

set_option hygiene false in
local macro "away " mem:term : tactic =>
  `(tactic| (have listed := $mem; rw [ip] at listed; exact absurd listed (by decide +kernel)))

set_option maxRecDepth 8192 in
theorem at_xor {h : List Edge} {s : KernelState} (on : Control.selected s) (prep : PrepInv h s)
    (ip : s.RIP = 0x402bfa) : AtXor s := by
  have ctx := Control.activeContext on.1 on.2
  have nat : s.RIP.toNat = 0x402bfa := by rw [ip]; rfl
  cases prep with
  | withChild _ _ _ none =>
    exact (none _ ctx (by change s.RIP.toNat ∈ bodyTrackedPCs; rw [nat]; decide +kernel)).elim
  | outside _ _ none =>
    exact (none _ ctx (by change s.RIP.toNat ∈ allTrackedPCs; rw [nat]; decide +kernel)).elim
  | inRbxPre _ _ _ st =>
    have mem : s.RIP.toNat ∈ rbxPrePCs := st.1
    rw [nat] at mem
    exact absurd mem (by decide +kernel)
  | inRbxBody _ st =>
    have mem : s.RIP.toNat ∈ rbxBodyPCs := st.inPCs
    rw [nat] at mem
    exact absurd mem (by decide +kernel)
  | atClockEntry _ _ pc _ => rw [ip] at pc; exact absurd pc (by decide)
  | inPrep st =>
    cases st with
    | pipes p =>
      cases p with
      | prePipe1 solo _ _ _ rsp _ rdi rdx _ _ =>
        exact ⟨solo, rsp, rdi (by rw [ip]; decide), rdx (by rw [ip]; decide)⟩
      | inMemset1 _ _ st _ _ _ _ _ | inMemset2 _ _ st _ _ _ _ _ =>
        have inside := (memset_pc st).1
        rw [nat] at inside
        exact absurd inside (by decide)
      | inPipe2Pre _ _ _ st _ _ => away st.pc
      | inPipe2Pending _ _ pend _ => obtain ⟨c, _⟩ := pend.call; exact (notSelected on c).elim
      | inPipe2Ret _ _ _ pc _ _ _ _ _ => rw [ip] at pc; exact absurd pc (by decide)
      | postPipe which _ _ _ _ _ body => cases which <;> away body.1
    | format f => cases f with | f1 st => away st.inPCs | f2 st => away st.inPCs
    | writeSetup st => away st.inPCs
    | inWritePre _ _ ex => obtain ⟨_, _, _, _, _, _, _, st, _⟩ := ex; away st.pc
    | inWritePending _ ex =>
      obtain ⟨_, _, _, _, pend⟩ := ex; obtain ⟨c, _⟩ := pend.call; exact (notSelected on c).elim
    | inWriteRet _ _ _ pc _ _ _ _ _ _ => rw [ip] at pc; exact absurd pc (by decide)
    | postWrite _ st => away st.inPCs
    | wipeClose failed st => away st.inPCs
    | inClosePre _ _ ex => obtain ⟨_, _, _, _, _, st, _⟩ := ex; away st.pc
    | inClosePending _ ex =>
      obtain ⟨_, _, _, pend⟩ := ex; obtain ⟨c, _⟩ := pend.call; exact (notSelected on c).elim
    | inCloseRet _ _ pc _ _ _ => rw [ip] at pc; exact absurd pc (by decide)
    | toClock st => away st.inPCs

/-- The `xor esi, esi`: PID 1 is at the CALL with the three arguments of the `memset`. -/
theorem walk_start (source : ReachedSource) {h0 : List Edge} {s0 u0 : KernelState} {i0 : StepInputs}
    {es0 : List Event} {w0 : Cursor} (inv0 : Invariant installed h0 s0 w0) (sel0 : Control.selected s0)
    (ip : s0.RIP = 0x402bfa) (step0 : Engine.step P s0 (.run i0) = .next u0 es0) : Walk u0 := by
  have here := at_xor sel0 (Pid1Prov.prepInv_of_source inv0 (source inv0)) ip
  obtain ⟨eff, _⟩ := F4011a0P06.row402bfa.step inv0.endpoint.refined.machine sel0 ip step0
  have kept := kept_of_effect (d := .rsi) eff rfl
  have r : u0.RIP = 0x402bfc := eff.rip
  have v : u0.regValue .rsi =
      ((s0.regValue .rsi).setWidth 32 ^^^ (s0.regValue .rsi).setWidth 32).setWidth 64 := eff.writes
  rw [BitVec.xor_self] at v
  exact .call (here.solo.of_tables kept.tables) r ((kept.regs .rsp (by decide)).trans here.rsp)
    ((kept.regs .rdi (by decide)).trans here.rdi) ((kept.regs .rdx (by decide)).trans here.rdx) v

/-! ### One later edge -/

/-- An edge on which PID 1 does not run keeps the walk's state. -/
theorem walk_quiet {t u : KernelState} (qv : PrepQuietView t u) (walk : Walk t) : Walk u := by
  have rip : u.RIP = t.RIP := congrArg (·.RIP) qv.view.cpu
  have reg : ∀ r, u.regValue r = t.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  cases walk with
  | call solo ip rsp rdi rdx rsi =>
    exact .call (solo_of_quietView qv solo) (rip.trans ip) ((reg _).trans rsp) ((reg _).trans rdi)
      ((reg _).trans rdx) ((reg _).trans rsi)
  | body solo ms rbx r12 r13 r14 r15 regs sw mine =>
    refine .body (solo_of_quietView qv solo) (ms.of_quietView qv) rbx r12 r13 r14 r15
      (regs.of_quietView qv) (sw.of_quietView qv) ?_
    refine ⟨fun hi => ?_, fun lo hi => ?_, fun lo hi => ?_, fun lo => ?_⟩
    · rw [reg]; exact mine.sil (by rw [← rip]; exact hi)
    · rw [reg]; exact mine.count (by rw [← rip]; exact lo) (by rw [← rip]; exact hi)
    · obtain ⟨rax, zero⟩ := mine.fill (by rw [← rip]; exact lo) (by rw [← rip]; exact hi)
      exact ⟨(reg _).trans rax, by rw [reg]; exact zero.of_bytes qv.gateByte⟩
    · exact (mine.full (by rw [← rip]; exact lo)).of_bytes qv.gateByte
  | done solo ip zero => exact .done (solo_of_quietView qv solo) (rip.trans ip) (zero.of_bytes qv.gateByte)
  | off solo ip => exact .off (solo_of_quietView qv solo) (rip.trans ip)

/-- A step of the `memset` that does not arrive at the return address stays inside it. -/
theorem inside_of {A B C D E F G : Prop} {x y : BitVec 64} (stepped : (A ∧ B ∧ C ∧ D ∧ E) ∨ (F ∧ x = y ∧ G))
    (ne : x ≠ y) : A ∧ B ∧ C ∧ D := by
  rcases stepped with ⟨a, b, c, d, _⟩ | ⟨_, eq, _⟩
  · exact ⟨a, b, c, d⟩
  · exact (ne eq).elim

set_option hygiene false in
/-- An instruction of the `memset` that stores nothing: its effect, the registers it keeps, its
successor, and the bytes; the launch track's step gives the position facts. Leaves `Mine u`. -/
local macro "plain " row:ident wrow:ident d:term:max cur:num next:num : tactic => `(tactic| (
  obtain ⟨eff, _⟩ := ($row).step m sel hpc run
  have kept := kept_of_effect (d := $d) eff rfl
  have r : u.RIP = $next := eff.rip
  have un : u.RIP.toNat = $next := by rw [r]; rfl
  have tn : t.RIP.toNat = $cur := by rw [hpc]; rfl
  have bytes : ∀ a, Control.gateByte u a = Control.gateByte t a :=
    fun a => ($wrow inv sel hpc run).1 a (fun write => write)
  obtain ⟨su, msU, regsU, swU⟩ := inside_of stepped (by rw [r]; decide)
  refine .body su msU _ _ _ _ _ regsU swU ?_))

set_option maxHeartbeats 1600000 in
/-- PID 1's own step. -/
theorem walk_run {h : List Edge} {t u : KernelState} {w w1 : Cursor} {i : StepInputs} {es : List Event}
    (inv : Invariant installed h t w) (inv1 : Invariant installed (h ++ [⟨t, .run i, u, es⟩]) u w1)
    (run : Engine.step P t (.run i) = .next u es) (walk : Walk t) (on : t.RIP ≠ 0x402c0c) : Walk u := by
  have m := inv.endpoint.refined.machine
  have sel := selected_of_solo_prep walk.solo
  cases walk with
  | off _ ip => exact (on ip).elim
  | done solo ip zero =>
    obtain ⟨eff, _⟩ := F4011a0P06.row402c02.step m sel ip run
    have kept := kept_of_effect (d := .rcx) eff rfl
    exact .off (solo.of_tables kept.tables) eff.rip
  | call solo ip rsp rdi rdx rsi =>
    obtain ⟨su, urip, ursp, sw, gpr, _⟩ := prep_memset1_call m solo ip rsp run
    have rdiU : u.regValue .rdi = t.regValue .rdi := gpr 7 (by decide)
    have rdxU : u.regValue .rdx = t.regValue .rdx := gpr 2 (by decide)
    have rsiU : u.regValue .rsi = t.regValue .rsi := gpr 6 (by decide)
    exact .body su (.at0 urip (by rw [rdiU, rdi]; rfl) (by rw [rdxU, rdx]; rfl)) _ _ _ _ _
      ⟨rfl, rfl, rfl, rfl, rfl, ursp⟩ sw (.early (c := 0x4066d0) (by rw [urip]; rfl) (by decide)
        (by rw [rsiU, rsi]; rfl))
  | body solo ms rbx r12 r13 r14 r15 regs sw mine =>
    have stepped := memset_run_step inv solo (by decide) (by intro j hj; left; omega) ms regs sw run
    cases ms with
    | at0 hpc hrdi hrdx =>
      plain F4066d0.row4066d0 W4066d0.write4066d0 .r8 0x4066d0 0x4066d3
      exact .early un (by decide) ((congrArg (·.setWidth 8) (kept.regs .rsi (by decide))).trans
        (mine.sil (by omega)))
    | at1 hpc hrdi hr8 =>
      plain F4066d0.row4066d3 W4066d0.write4066d3 .rdx 0x4066d3 0x4066d6
      exact .early un (by decide) ((congrArg (·.setWidth 8) (kept.regs .rsi (by decide))).trans
        (mine.sil (by omega)))
    | at2 hpc hrdi hr8 =>
      plain F4066d0.row4066d6 W4066d0.write4066d6 .rcx 0x4066d6 0x4066da
      have v : u.regValue .rcx = ((t.regValue .rsi).setWidth 8).setWidth 64 := eff.writes
      rw [mine.sil (by omega)] at v
      exact .mid un (by decide) (by decide) v
    | at3 hpc hrdi hr8 =>
      plain F4066d0.row4066da W4066d0.write4066da .rax 0x4066da 0x4066e4
      exact .mid un (by decide) (by decide) ((kept.regs .rcx (by decide)).trans (mine.count (by omega) (by omega)))
    | at4 hpc hrdi hr8 =>
      plain F4066d0.row4066e4 W4066d0.write4066e4 .rax 0x4066e4 0x4066e8
      have v : u.regValue .rax =
          BitVec.ofInt 64 ((t.regValue .rax).toInt * (t.regValue .rcx).toInt) := eff.writes
      rw [mine.count (by omega) (by omega)] at v
      have rdiU : (u.regValue .rdi).toNat = 0x5510f5 := by rw [kept.regs .rdi (by decide)]; exact hrdi
      exact .filling un (by decide) (by decide) (by rw [v]; simp)
        (fun a lo hi => by rw [rdiU] at hi; omega)
    | at5 hpc hrdi hr8 =>
      plain F4066d0.row4066e8 W4066d0.write4066e8 .rcx 0x4066e8 0x4066ea
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | at6 hpc hrdi hr8 =>
      plain F4066d0.row4066ea W4066d0.write4066ea .rcx 0x4066ea 0x4066ec
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | at7 hpc hrdi hr8 =>
      plain F4066d0.row4066ec W4066d0.write4066ec .rcx 0x4066ec 0x4066ef
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | at8 hpc hrdi hr8 =>
      plain F4066d0.row4066ef W4066d0.write4066ef .rcx 0x4066ef 0x4066f2
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | at9 hpc hrdi hr8 hcf =>
      plain F4066d0.row4066f2 W4066d0.write4066f2 .rcx 0x4066f2 0x4066f6
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | at10 hpc hrdi hr8 hle =>
      plain F4066d0.row4066f6 W4066d0.write4066f6 .r8 0x4066f6 0x4066f9
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | at11 hpc hrdi hsum =>
      plain F4066d0.row4066f9 W4066d0.write4066f9 .rsi 0x4066f9 0x4066fc
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | at12 hpc hrdi hsum heq =>
      plain F4066d0.row4066fc W4066d0.write4066fc .rsi 0x4066fc 0x406700
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | at13 hpc hrdi hsum hrsi =>
      plain F4066d0.row406700 W4066d0.write406700 .r8 0x406700 0x406704
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | align hpc hlo hsum =>
      have tn : t.RIP.toNat = 0x406704 := by rw [hpc]; rfl
      obtain ⟨rax0, zero⟩ := mine.fill (by omega) (by omega)
      obtain ⟨raxU, zeroU, next, _⟩ := rep_fill inv inv1 sel .align hpc run rax0 hlo
        (by change _ + _ * 1 ≤ _; omega) zero
      obtain ⟨su, msU, regsU, swU⟩ := inside_of stepped (by rcases next with r | r <;> rw [r] <;> decide)
      refine .body su msU _ _ _ _ _ regsU swU ?_
      rcases next with r | r
      · exact .filling (c := 0x406704) (by rw [r]; rfl) (by decide) (by decide) raxU zeroU
      · exact .filling (c := 0x406706) (by rw [r]; rfl) (by decide) (by decide) raxU zeroU
    | toWords hpc hlo hsum =>
      plain F4066d0.row406706 W4066d0.write406706 .rcx 0x406706 0x406709
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | words hpc hlo hsum =>
      have tn : t.RIP.toNat = 0x406709 := by rw [hpc]; rfl
      obtain ⟨rax0, zero⟩ := mine.fill (by omega) (by omega)
      obtain ⟨raxU, zeroU, next, _⟩ := rep_fill inv inv1 sel .words hpc run rax0 hlo
        (by change _ + _ * 8 ≤ _; omega) zero
      obtain ⟨su, msU, regsU, swU⟩ := inside_of stepped (by rcases next with r | r <;> rw [r] <;> decide)
      refine .body su msU _ _ _ _ _ regsU swU ?_
      rcases next with r | r
      · exact .filling (c := 0x406709) (by rw [r]; rfl) (by decide) (by decide) raxU zeroU
      · exact .filling (c := 0x40670c) (by rw [r]; rfl) (by decide) (by decide) raxU zeroU
    | toTail hpc hlo hsum =>
      plain F4066d0.row40670c W4066d0.write40670c .rcx 0x40670c 0x40670f
      exact mine.keep tn un (by decide) (by decide) (by decide) (by decide) (kept.regs .rax (by decide))
        (kept.regs .rdi (by decide)) bytes
    | tail hpc hlo hsum =>
      have tn : t.RIP.toNat = 0x40670f := by rw [hpc]; rfl
      obtain ⟨rax0, zero⟩ := mine.fill (by omega) (by omega)
      obtain ⟨raxU, zeroU, next, out⟩ := rep_fill inv inv1 sel .tail hpc run rax0 hlo
        (by change _ + _ * 1 ≤ _; omega) zero
      obtain ⟨su, msU, regsU, swU⟩ := inside_of stepped (by rcases next with r | r <;> rw [r] <;> decide)
      refine .body su msU _ _ _ _ _ regsU swU ?_
      rcases next with r | r
      · exact .filling (c := 0x40670f) (by rw [r]; rfl) (by decide) (by decide) raxU zeroU
      · have top : (u.regValue .rdi).toNat = 0x554712 := by
          have reached := out r
          change _ = _ + _ * 1 at reached
          omega
        rw [top] at zeroU
        exact .filled (c := 0x406711) (by rw [r]; rfl) (by decide) zeroU
    | epilogue hpc =>
      plain F4066d0.row406711 W4066d0.write406711 .rax 0x406711 0x406714
      exact .filled un (by decide) ((mine.full (by omega)).of_bytes bytes)
    | atRet hpc =>
      have tn : t.RIP.toNat = 0x406714 := by rw [hpc]; rfl
      obtain ⟨_, pop, _⟩ := gate_ret_execution m sel (by rw [hpc]; decide) (by rw [hpc]; decide)
        (by rw [hpc]; decide) run
      rcases stepped with ⟨_, _, _, _, keep, _⟩ | ⟨su, urip, _, _, _, _, _, _, ext, _⟩
      · rw [pop] at keep
        cases keep
      · exact .done su urip ((mine.full (by omega)).of_bytes fun a => by simp only [Control.gateByte, ext])

/-! ### The row and the result -/

/-- From the `xor esi, esi` to the tag store: the CALL, the `memset` it enters, and the tag
store. The row keeps no register and no byte: it gives the walk its history. -/
def Memset1 : Row where
  anchors := [.at 0x402bfa]
  live := [.at 0x402bfc, ⟨0x4066d0, 0x406714, [0x402bfc]⟩, .at 0x402c02]

/-- PID 1 at 0x402c0c is on no position of `Memset1`. -/
theorem off_row {h : List Edge} {t : KernelState} (ip : t.RIP = 0x402c0c)
    (on : ∃ p ∈ Memset1.live ++ Memset1.anchors, onSpan h (ThreadContext.capture t) p) : False := by
  obtain ⟨p, mem, lo, hi, _⟩ := on
  change p.lo ≤ t.RIP.toNat at lo
  change t.RIP.toNat ≤ p.hi at hi
  have nat : t.RIP.toNat = 0x402c0c := by rw [ip]; rfl
  simp only [Memset1, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> simp only [] at lo hi <;> omega

/-- At the tag store the record past its tag is zero. -/
theorem zeroed (source : ReachedSource) (memset : RowHolds Memset1) : Zeroed := by
  intro h s w inv sel pc k lo hi
  have nat : s.RIP.toNat = 0x402c02 := by rw [pc]; rfl
  have since := memset inv _ (.inl (Control.activeContext sel.1 sel.2))
    ⟨.at 0x402c02, by simp [Memset1], by change 0x402c02 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x402c02; omega, List.nil_prefix⟩
  have walk : Walk s := by
    refine since_carried (r := Memset1) rfl inv since ?_ ?_
    · intro h0 s0 u0 i0 es0 w0 w1 inv0 sel0 anchor step0 _
      obtain ⟨p, mem, lo, hi, _⟩ := anchor
      change p.lo ≤ s0.RIP.toNat at lo
      change s0.RIP.toNat ≤ p.hi at hi
      simp only [Memset1, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      exact walk_start source inv0 sel0 (BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)) step0
    · intro h1 x w0 w1 inv0 inv1 stay walk
      obtain ⟨t, d, u, es⟩ := x
      have solo := walk.solo
      have selT := selected_of_solo_prep solo
      have edge : Engine.step P t d = .next u es :=
        reached_edge inv1.reached ⟨t, d, u, es⟩ (by simp)
      have on : t.RIP ≠ 0x402c0c := by
        intro ip
        exact off_row ip (stay _ (.inl (Control.activeContext selT.1 selT.2))
          (by change ReleasePC.reached t.RIP.toNat = true; rw [ip]; decide +kernel))
      cases d with
      | run i => exact walk_run inv0 inv1 edge walk on
      | _ =>
        exact walk_quiet (nonrun_solo_silent_prep (source inv0).machine solo (by intro i eq; cases eq) edge).1
          walk
  cases walk with
  | call _ ip => rw [pc] at ip; exact absurd ip (by decide)
  | body _ ms =>
    have inside := (memset_pc ms).1
    omega
  | done _ _ zero => exact zero (0x5510f1 + k) (by omega) (by omega)
  | off _ ip => rw [pc] at ip; exact absurd ip (by decide)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain

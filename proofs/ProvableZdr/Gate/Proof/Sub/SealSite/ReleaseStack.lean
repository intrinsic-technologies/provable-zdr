import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseIssue
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes
import ProvableZdr.Gate.Proof.ReceiveChunks

/-! The release sleep's timespec is the session's deadline words.

`gate_main` copies the 16 bytes at `0x4510b0` to `[rsp+0x10] = 0x44bfb0`: `mov rax,[0x4510b8]`
(`0x400f2f`), `mov [rsp+0x18],rax` (`0x400f36`), `mov rax,[0x4510b0]` (`0x400f3b`),
`mov [rsp+0x10],rax` (`0x400f42`), and passes `0x44bfb0` to the sleep (`ReleaseIssue`). At a PID-1
context on the release loop, the 16 stack bytes are the 16 bytes at `0x4510b0` before PID 1's last
step at `0x400f2f`: `stackRow` keeps the stack bytes through the loop, `copyRowB`/`copyRowC`/
`copyRowD` hop back one instruction each. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov
open X86.Syntax (Reg)

namespace Sub.SealSite
open Sub.Kept Pid1Entries.Phase

/-! ## The rows -/

/-- The stack timespec, from `mov [rsp+0x10],rax` through the release loop. -/
def stackRow : Row where
  anchors := [.at 0x400f42]
  live := [⟨0x400f47, 0x400f56, []⟩, ⟨0x400330, 0x40034b, [0x400f56]⟩, ⟨0x400f5b, 0x400f5f, []⟩]
  bytes := [(0x44bfb0, 0x44bfc0)]

/-- RAX and the upper stack word from `mov rax,[0x4510b0]`. -/
def copyRowB : Row where
  anchors := [.at 0x400f3b]
  live := [.at 0x400f42]
  regs := [.rax]
  bytes := [(0x44bfb8, 0x44bfc0)]

/-- The upper stack word and the deadline words from `mov [rsp+0x18],rax`. -/
def copyRowC : Row where
  anchors := [.at 0x400f36]
  live := [.at 0x400f3b]
  bytes := [(0x44bfb8, 0x44bfc0), (0x4510b0, 0x4510c0)]

/-- RAX and the deadline words from `mov rax,[0x4510b8]`. -/
def copyRowD : Row where
  anchors := [.at 0x400f2f]
  live := [.at 0x400f36]
  regs := [.rax]
  bytes := [(0x4510b0, 0x4510c0)]

set_option maxRecDepth 100000 in
theorem stackRow_closed : stackRow.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem copyRowB_closed : copyRowB.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem copyRowC_closed : copyRowC.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem copyRowD_closed : copyRowD.closed = true := by decide +kernel

theorem stackRow_calls : ∀ p ∈ stackRow.live, CallMisses stackRow p := by
  intro p mem
  simp only [stackRow, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact calls_quiet (by decide +kernel) (by decide +kernel)
  · exact sleep_calls stackRow
  · exact calls_quiet (by decide +kernel) (by decide +kernel)

theorem point_calls {r : Row} {pc : Nat} (eq : r.live = [.at pc])
    (sys : noSys (.at pc) = true) (crypto : noCrypto (.at pc) = true) :
    ∀ p ∈ r.live, CallMisses r p := by
  intro p mem
  rw [eq, List.mem_singleton] at mem
  subst mem
  exact calls_quiet sys crypto

/-! ## One hop of a row with one anchor -/

/-- The kept-since fact of a row with one anchor and no returns, with the anchor step unpacked. -/
theorem since_at {r : Row} (closed : r.closed = true) (noDead : r.dead = []) (noHand : r.byHand = [])
    (noRet : r.returns = []) (calls : ∀ p ∈ r.live, CallMisses r p) {pc : Nat} {chain : List Nat}
    (anchors : r.anchors = [Span.at pc chain])
    {h s w} (inv : Invariant installed h s w) {ctx : ThreadContext} (here : Here s ctx)
    (on : ∃ p ∈ r.live, onSpan h ctx p) :
    ∃ h0 t0 w0 rest i, h = h0 ++ t0 :: rest ∧ Invariant installed h0 t0.before w0 ∧
      Control.selected t0.before ∧ t0.decision = .run i ∧
      Engine.step P t0.before (.run i) = .next t0.after t0.events ∧
      t0.before.RIP.toNat = pc ∧ chain <+: callSites h0 ∧
      (∀ reg ∈ r.regs, ctx.get reg = t0.after.regValue reg) ∧
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte t0.after a) ∧
      (∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ t0 :: pre) ctx' p) ∧
      ∀ pre x post j, rest = pre ++ x :: post → x.decision = .run j → Control.selected x.before →
        ¬ r.Anchored (h0 ++ t0 :: pre) x := by
  have holds := Row.holds r closed (fun _ m => by rw [noHand] at m; cases m) calls
    (fun _ m => by rw [noDead] at m; cases m) inv
  obtain ⟨h0, t0, w0, rest, i0, hEq, inv0, dec0, sel0, anch0, regs, bytes, stay, last⟩ :=
    holds ctx here on
  obtain ⟨ip0, ch0⟩ : t0.before.RIP.toNat = pc ∧ chain <+: callSites h0 := by
    rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · rw [anchors, List.mem_singleton] at pm
      subst pm
      exact rip_of_on pon
    · rw [noRet] at pm; cases pm
  have step0 := (after_edge (hEq ▸ inv.reached)).1
  rw [dec0] at step0
  exact ⟨h0, t0, w0, rest, i0, hEq, inv0, sel0, dec0, step0, ip0, ch0, regs, bytes, stay, last⟩

/-! ## No later step at the copy -/

/-- PID 1's own step at the deadline copy `0x400f2f`. -/
def Own2f (y : Edge) : Prop :=
  (∃ i, y.decision = .run i) ∧ Control.selected y.before ∧ y.before.RIP = 0x400f2f

/-- A row whose spans miss `0x400f2f` sees no own step there in its stay. -/
theorem no2f_of_stay {r : Row}
    (off : (r.live ++ r.anchors).all
      (fun p => !(decide (p.lo ≤ 0x400f2f) && decide (0x400f2f ≤ p.hi))) = true)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge}
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true → ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ x ∈ rest, ¬ Own2f x := by
  rintro x mem ⟨_, sel, ip⟩
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  have rip : (ThreadContext.capture x.before).RIP.toNat = 0x400f2f := by
    change x.before.RIP.toNat = 0x400f2f
    rw [ip]; rfl
  obtain ⟨p, pm, onp⟩ := stay a x b eq _ (here_capture sel) (by rw [rip]; decide +kernel)
  exact not_on_of_all off rip ⟨p, pm, onp⟩

/-- A row anchored at `0x400f2f` sees no own step there after its last anchor step. -/
theorem no2f_of_last {r : Row} (anc : Span.at 0x400f2f ∈ r.anchors) {h0 : List Edge} {e0 : Edge}
    {rest : List Edge}
    (last : ∀ pre x post j, rest = pre ++ x :: post → x.decision = .run j → Control.selected x.before →
      ¬ r.Anchored (h0 ++ e0 :: pre) x) :
    ∀ x ∈ rest, ¬ Own2f x := by
  rintro x mem ⟨⟨j, dec⟩, sel, ip⟩
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  apply last a x b j eq dec sel
  have ipN : x.before.RIP.toNat = 0x400f2f := by rw [ip]; rfl
  refine .inl ⟨by rw [ipN]; decide +kernel, _, anc, ?_, ?_, List.nil_prefix⟩
  · show 0x400f2f ≤ x.before.RIP.toNat
    omega
  · show x.before.RIP.toNat ≤ 0x400f2f
    omega

/-! ## The steps -/

theorem ld_400f2f {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f2f) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rax = memLoad s.external 0x4510b8 64 :=
  (Census.F400980P2.row400f2f.step inv.endpoint.refined.machine sel pc step).1.writes

theorem ld_400f3b {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f3b) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rax = memLoad s.external 0x4510b0 64 :=
  (Census.F400980P2.row400f3b.step inv.endpoint.refined.machine sel pc step).1.writes

/-- RSP is `0x44bfa0` at a selected PID 1 where the stack table says so. -/
theorem rsp_main {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) {pc : Nat}
    (ip : s.RIP.toNat = pc) (e : Sub.Pid1Stack.rspIn pc = (0x44bfa0, 0x44bfa0)) :
    s.regValue .rsp = 0x44bfa0 := by
  have r := Sub.Pid1Stack.rsp_in_of_selected (parts_of_inv inv).frames.2.1 sel
  rw [ip, e] at r
  exact BitVec.eq_of_toNat_eq (by simp only at r; show _ = 0x44bfa0; omega)

theorem st_400f36 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f36) (step : Engine.step P s (.run i) = .next u es) :
    memLoad u.external 0x44bfb8 64 = s.regValue .rax := by
  have wrote : memLoad u.external (s.regValue .rsp + (0x18 : BitVec 8).signExtend 64) 64 =
      s.regValue .rax :=
    (Census.F400980P2.row400f36.step inv.endpoint.refined.machine sel pc step).1.writes
  rw [rsp_main inv sel (by rw [pc]) (by decide)] at wrote
  exact wrote

theorem st_400f42 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f42) (step : Engine.step P s (.run i) = .next u es) :
    memLoad u.external 0x44bfb0 64 = s.regValue .rax := by
  have wrote : memLoad u.external (s.regValue .rsp + (0x10 : BitVec 8).signExtend 64) 64 =
      s.regValue .rax :=
    (Census.F400980P2.row400f42.step inv.endpoint.refined.machine sel pc step).1.writes
  rw [rsp_main inv sel (by rw [pc]) (by decide)] at wrote
  exact wrote

/-- A `regDisp` store of the write census keeps every byte outside its `wd` bytes. -/
theorem keep_outside {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64} {wd : Nat}
    (spec : WriteCensus.WriteSpec pc (.regDisp reg disp wd))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es) {lo : Nat}
    (place : (WriteCensus.gpr64 s reg).toNat + disp.toNat = lo) (fits : lo + wd < 2 ^ 64)
    (a : Nat) (apart : a < lo ∨ lo + wd ≤ a) : Control.gateByte u a = Control.gateByte s a := by
  apply (spec inv sel ip step).1 a
  rintro ⟨j, hj, rfl⟩
  have one : (WriteCensus.gpr64 s reg + disp).toNat =
      (WriteCensus.gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [add_toNat_of_lt (by rw [one]; omega), one] at apart
  omega

theorem keep_400f36 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f36) (step : Engine.step P s (.run i) = .next u es) (a : Nat)
    (apart : a < 0x44bfb8 ∨ 0x44bfc0 ≤ a) : Control.gateByte u a = Control.gateByte s a := by
  have rsp := rsp_main inv sel (by rw [pc]) (by decide)
  refine keep_outside WriteCensus.W400980P2.write400f36 inv sel pc step (lo := 0x44bfb8) ?_
    (by decide) a (by omega)
  rw [show WriteCensus.gpr64 s (4 : Fin 16) = s.regValue .rsp from rfl, rsp]
  rfl

theorem keep_400f42 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f42) (step : Engine.step P s (.run i) = .next u es) (a : Nat)
    (apart : a < 0x44bfb0 ∨ 0x44bfb8 ≤ a) : Control.gateByte u a = Control.gateByte s a := by
  have rsp := rsp_main inv sel (by rw [pc]) (by decide)
  refine keep_outside WriteCensus.W400980P2.write400f42 inv sel pc step (lo := 0x44bfb0) ?_
    (by decide) a (by omega)
  rw [show WriteCensus.gpr64 s (4 : Fin 16) = s.regValue .rsp from rfl, rsp]
  rfl

theorem keep_400f2f {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f2f) (step : Engine.step P s (.run i) = .next u es) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a :=
  (WriteCensus.W400980P2.write400f2f inv sel pc step).1 a (fun write => write)

theorem keep_400f3b {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f3b) (step : Engine.step P s (.run i) = .next u es) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a :=
  (WriteCensus.W400980P2.write400f3b inv sel pc step).1 a (fun write => write)

/-! ## The chain -/

theorem on_point {h : List Edge} {s : KernelState} {pc : Nat} (ip : s.RIP.toNat = pc) :
    onSpan h (ThreadContext.capture s) (Span.at pc) :=
  ⟨by show pc ≤ s.RIP.toNat; omega, by show s.RIP.toNat ≤ pc; omega, List.nil_prefix⟩

/-- The 16 stack bytes at a PID-1 context on the release loop are the 16 deadline bytes before
PID 1's last step at `0x400f2f`, which all read. -/
theorem stack_chain {h s w} (inv : Invariant installed h s w) {ctx : ThreadContext} (here : Here s ctx)
    (on : ∃ p ∈ stackRow.live, onSpan h ctx p) :
    ∃ H e3 R w3 i, h = H ++ e3 :: R ∧ Invariant installed H e3.before w3 ∧ Control.selected e3.before ∧
      e3.before.RIP = 0x400f2f ∧ e3.decision = .run i ∧ (∀ y ∈ R, ¬ Own2f y) ∧
      ∀ j < 16, Control.gateByte s (0x44bfb0 + j) = Control.gateByte e3.before (0x4510b0 + j) ∧
        (Control.gateByte e3.before (0x4510b0 + j)).isSome := by
  -- the store of the lower word
  obtain ⟨h4, e4, w4, rest4, i4, hEq4, inv4, sel4, dec4, step4, ip4, _, _, bytes4, stay4, _⟩ :=
    since_at stackRow_closed rfl rfl rfl stackRow_calls rfl inv here on
  have pc4 : e4.before.RIP = 0x400f42 := BitVec.eq_of_toNat_eq ip4
  -- the load of the lower word
  obtain ⟨h2, e2, w2, rest2, i2, hEq2, inv2, sel2, dec2, step2, ip2, _, regs2, bytes2, stay2, _⟩ :=
    since_at copyRowB_closed rfl rfl rfl (point_calls rfl (by decide +kernel) (by decide +kernel)) rfl
      inv4 (here_capture sel4) ⟨_, List.mem_singleton_self _, on_point ip4⟩
  have pc2 : e2.before.RIP = 0x400f3b := BitVec.eq_of_toNat_eq ip2
  -- the store of the upper word
  obtain ⟨h1, e1, w1, rest1, i1, hEq1, inv1, sel1, dec1, step1, ip1, _, _, bytes1, stay1, _⟩ :=
    since_at copyRowC_closed rfl rfl rfl (point_calls rfl (by decide +kernel) (by decide +kernel)) rfl
      inv2 (here_capture sel2) ⟨_, List.mem_singleton_self _, on_point ip2⟩
  have pc1 : e1.before.RIP = 0x400f36 := BitVec.eq_of_toNat_eq ip1
  -- the load of the upper word
  obtain ⟨h3, e3, w3, rest3, i3, hEq3, inv3, sel3, dec3, step3, ip3, _, regs3, bytes3, _, last3⟩ :=
    since_at copyRowD_closed rfl rfl rfl (point_calls rfl (by decide +kernel) (by decide +kernel)) rfl
      inv1 (here_capture sel1) ⟨_, List.mem_singleton_self _, on_point ip1⟩
  have pc3 : e3.before.RIP = 0x400f2f := BitVec.eq_of_toNat_eq ip3
  -- the states after the stores
  obtain ⟨_, invA1⟩ := after_inv inv2 hEq1
  obtain ⟨_, invA4⟩ := after_inv inv hEq4
  have selA1 := selected_after Census.F400980P2.row400f36 inv1 sel1 step1 pc1
  have selA4 := selected_after Census.F400980P2.row400f42 inv4 sel4 step4 pc4
  -- the values
  have rax2 : e4.before.regValue .rax = memLoad e2.before.external 0x4510b0 64 := by
    have r := regs2 .rax (by simp [copyRowB])
    change e4.before.regValue .rax = _ at r
    rw [r, ld_400f3b inv2 sel2 pc2 step2]
  have rax3 : e1.before.regValue .rax = memLoad e3.before.external 0x4510b8 64 := by
    have r := regs3 .rax (by simp [copyRowD])
    change e1.before.regValue .rax = _ at r
    rw [r, ld_400f2f inv3 sel3 pc3 step3]
  have lowS : ∀ k < 8, Control.gateByte e4.after (0x44bfb0 + k) =
      some (storedByte (memLoad e2.before.external 0x4510b0 64) k) := by
    intro k hk
    rw [← rax2]
    exact Receive.stored_word_bytes invA4.endpoint.refined.machine selA4 0x44bfb0 _
      (st_400f42 inv4 sel4 pc4 step4) (by decide) (by decide) k hk
  have highS : ∀ k < 8, Control.gateByte e1.after (0x44bfb8 + k) =
      some (storedByte (memLoad e3.before.external 0x4510b8 64) k) := by
    intro k hk
    rw [← rax3]
    exact Receive.stored_word_bytes invA1.endpoint.refined.machine selA1 0x44bfb8 _
      (st_400f36 inv1 sel1 pc1 step1) (by decide) (by decide) k hk
  have lowD : ∀ k < 8, Control.gateByte e2.before (0x4510b0 + k) =
      some (storedByte (memLoad e2.before.external 0x4510b0 64) k) := by
    intro k hk
    have b := Receive.weights_bss_word_byte inv2.endpoint.refined.machine sel2 0x4510b0
      (memLoad e2.before.external 0x4510b0 64) rfl k (by omega)
      (by change 0x408000 ≤ 0x4510b0 + k; omega) (by change 0x4510b0 + k < 0x554728; omega)
    exact b
  have highD : ∀ k < 8, Control.gateByte e3.before (0x4510b8 + k) =
      some (storedByte (memLoad e3.before.external 0x4510b8 64) k) := by
    intro k hk
    have b := Receive.weights_bss_word_byte inv3.endpoint.refined.machine sel3 0x4510b8
      (memLoad e3.before.external 0x4510b8 64) rfl k (by omega)
      (by change 0x408000 ≤ 0x4510b8 + k; omega) (by change 0x4510b8 + k < 0x554728; omega)
    exact b
  -- the deadline bytes are unchanged from the copy's start to the second load
  have dl : ∀ j < 16, Control.gateByte e2.before (0x4510b0 + j) =
      Control.gateByte e3.before (0x4510b0 + j) := by
    intro j hj
    rw [bytes1 _ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by omega, by omega⟩,
      keep_400f36 inv1 sel1 pc1 step1 _ (by omega),
      bytes3 _ ⟨_, List.mem_singleton_self _, by omega, by omega⟩,
      keep_400f2f inv3 sel3 pc3 step3]
  -- splits
  have hSplit : h = h3 ++ e3 :: (rest3 ++ e1 :: (rest1 ++ e2 :: (rest2 ++ e4 :: rest4))) := by
    rw [hEq4, hEq2, hEq1, hEq3]; simp
  refine ⟨h3, e3, rest3 ++ e1 :: (rest1 ++ e2 :: (rest2 ++ e4 :: rest4)), w3, i3, hSplit, inv3, sel3,
    pc3, dec3, ?_, ?_⟩
  · intro y mem
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with m | rfl | m | rfl | m | rfl | m
    · exact no2f_of_last (r := copyRowD) (by simp [copyRowD]) last3 y m
    · rintro ⟨_, _, ip⟩; rw [pc1] at ip; exact absurd ip (by decide)
    · exact no2f_of_stay (r := copyRowC) (by decide +kernel) stay1 y m
    · rintro ⟨_, _, ip⟩; rw [pc2] at ip; exact absurd ip (by decide)
    · exact no2f_of_stay (r := copyRowB) (by decide +kernel) stay2 y m
    · rintro ⟨_, _, ip⟩; rw [pc4] at ip; exact absurd ip (by decide)
    · exact no2f_of_stay (r := stackRow) (by decide +kernel) stay4 y m
  · intro j hj
    by_cases lo : j < 8
    · have left : Control.gateByte s (0x44bfb0 + j) =
          some (storedByte (memLoad e2.before.external 0x4510b0 64) j) := by
        rw [bytes4 _ ⟨_, List.mem_singleton_self _, by omega, by omega⟩, lowS j lo]
      rw [← dl j hj, left, lowD j lo]
      exact ⟨rfl, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, j = 8 + k := ⟨j - 8, by omega⟩
      have left : Control.gateByte s (0x44bfb0 + (8 + k)) =
          some (storedByte (memLoad e3.before.external 0x4510b8 64) k) := by
        rw [bytes4 _ ⟨_, List.mem_singleton_self _, by omega, by omega⟩,
          keep_400f42 inv4 sel4 pc4 step4 _ (by omega),
          bytes2 _ ⟨_, List.mem_singleton_self _, by omega, by omega⟩,
          keep_400f3b inv2 sel2 pc2 step2,
          bytes1 _ ⟨_, List.mem_cons_self, by omega, by omega⟩,
          show 0x44bfb0 + (8 + k) = 0x44bfb8 + k by omega, highS k (by omega)]
      have right : Control.gateByte e3.before (0x4510b0 + (8 + k)) =
          some (storedByte (memLoad e3.before.external 0x4510b8 64) k) := by
        rw [show 0x4510b0 + (8 + k) = 0x4510b8 + k by omega, highD k (by omega)]
      rw [left, right]
      exact ⟨rfl, rfl⟩

/-! ## The timespec -/

/-- Sixteen readable bytes copied to another address read as the same timespec. -/
theorem timespec_shift {s t : KernelState} {a b : Nat}
    (same : ∀ j < 16, Control.gateByte s (a + j) = Control.gateByte t (b + j))
    {pa pb : BitVec 64} (ha : pa.toNat = a) (hb : pb.toNat = b) {r : Nat}
    (read : timespec t pb = some r) : timespec s pa = some r := by
  unfold timespec at read ⊢
  rw [hb] at read
  rw [ha]
  cases hm : memory t pid1 b 16 with
  | none => rw [hm] at read; cases read
  | some bs =>
    have size : bs.size = 16 := Receive.memory_size hm
    have old : bytesAt t b bs := by unfold bytesAt; rw [size]; exact hm
    have src : ∀ j (hj : j < bs.size), Control.gateByte s (a + j) = some bs[j] := fun j hj =>
      (same j (by omega)).trans (Contracts.Wire.gateByte_of_bytesAt old ⟨j, hj⟩)
    have first := src 0 (by omega)
    obtain ⟨task, found, space, mapped⟩ : ∃ task, s.external.task? pid1 = some task ∧
        ∃ space, s.external.space? task.space = some space := by
      unfold Control.gateByte at first
      cases ht : s.external.task? pid1 with
      | none => simp [ht] at first
      | some task =>
        cases hs : s.external.space? task.space with
        | none => simp [ht, hs] at first
        | some space => exact ⟨task, rfl, space, hs⟩
    have new : bytesAt s a bs := Receive.bytesAt_of_observed_bytes found mapped (fun i => by
      have hlt : i.val < bs.size := by
        rw [show bs.size = bs.data.toList.length from Array.length_toList.symm]; exact i.isLt
      have hget : bs.data.toList[i] = bs.data[i.val]'hlt := Array.getElem_toList hlt
      rw [hget]
      exact src i.val hlt)
    unfold bytesAt at new
    rw [size] at new
    rw [new]
    rw [hm] at read
    exact read

end Sub.SealSite
end ProvableZdr.Gate.Proof

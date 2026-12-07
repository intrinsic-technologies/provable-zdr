import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxPost
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxCore
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxStatement
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr

/-! # `map_max`'s live states

`Live A t`: a state of `map_max`'s own frame (no younger frame), before the inner CALL (`PreAt`)
or after `head` returned to `H` (`HeadDone`, a `Post` position). With the arguments `ArgsOK A`:
* `live_entry`: the outer CALL gives `Pre.b0`;
* `live_step`: an own instruction other than the inner CALL and the RETs keeps `Live`;
* `Live.of_view`: an edge that leaves PID 1's view intact keeps it;
* `preBd_of`: at the inner CALL, `head`'s arguments (`PreBd`);
* `live_after_head`: `head`'s relation gives `Post.c2`;
* `live_exit`: the RET gives `MapMaxR`'s conclusion.
Without the arguments (`w_step`): an own instruction other than the inner CALL and the RETs keeps
the stack, PID 1 selected and `RIP` inside `map_max`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess X86.Helpers CallSetup
open ProvableZdr.Gate.Proof.AttestEnc CryptoBridge

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-! ### Facts -/

/-- The arguments at the CALL state `A.s`, whose `rsp` is `gate_phase`'s. -/
def ArgsOK (A : Act) : Prop :=
  ArgsF A.s A.o 0x10 A.d A.b A.raw A.pos ∧ A.s.regValue .rsp = 0x4479d0

theorem ArgsOK.bounds {A : Act} (ok : ArgsOK A) :
    0x4479d0 ≤ A.o ∧ A.o + 0x10 ≤ 0x554728 ∧ 0x4479d0 ≤ A.d ∧ A.d + 0x20 ≤ 0x554728 ∧
      0x4479d0 ≤ A.b ∧ A.b + A.raw.size ≤ 0x554728 ∧ Apart A.o 0x10 A.d 0x20 ∧
      Apart A.b A.raw.size A.o 0x10 ∧ Apart A.b A.raw.size A.d 0x20 := by
  obtain ⟨⟨_, _, _, _, ro, rd, rb, oh, dh, bh, od, bo, bd⟩, sp⟩ := ok
  have n : (A.s.regValue .rsp).toNat = 0x4479d0 := by rw [sp]; rfl
  rw [n] at ro rd rb
  exact ⟨ro, oh, rd, dh, rb, bh, od, bo, bd⟩

theorem ArgsOK.out {A : Act} (ok : ArgsOK A) : OutOk A :=
  ⟨ok.bounds.1, ok.bounds.2.1⟩

/-- At the inner CALL: `Pre.bd` and `head`'s arguments. -/
def PreBd (A : Act) (t : KernelState) : Prop :=
  Pre.bd.holds A t ∧ t.regValue .rsi = BitVec.ofNat 64 A.d ∧ Saved5 A t ∧ PreMem A t ∧
    ArgsF t 0x4479a8 0x18 A.d A.b A.raw A.pos

/-- After `head` returned to `H`: the saved `rbx`, and the bytes outside `Dec.pos` and the
stack `[0x4475a0, 0x4479d0)` are the CALL state's. -/
def HeadDone (A : Act) (H : KernelState) : Prop :=
  AttestWord H 0x4479c0 (A.s.regValue .rbx) ∧
    ∀ x, ¬ (A.d + 0x10 ≤ x ∧ x < A.d + 0x18) → ¬ (0x4475a0 ≤ x ∧ x < 0x4479d0) →
      Control.gateByte H x = Control.gateByte A.s x

/-- A live state of `map_max`'s frame. -/
def Live (A : Act) (t : KernelState) : Prop :=
  PreAt A t ∨ ∃ H, HeadDone A H ∧ (∃ q : Post, q.holds A H t) ∧ Saved5 A t

/-! ### Reads through equal bytes -/

theorem decAt_of_same {u s : KernelState} {hh : List Edge} (m : Control.MachineControl hh u)
    (sel : Control.selected u) {d b : Nat} {raw : ByteArray} {p : Nat}
    (same : ∀ x, (d ≤ x ∧ x < d + 0x20) ∨ (b ≤ x ∧ x < b + raw.size) →
      Control.gateByte u x = Control.gateByte s x)
    (dec : DecAt s d b raw p) : DecAt u d b raw p := by
  obtain ⟨w0, w1, w2, z, bs⟩ := dec
  exact ⟨mapMax_wordAt_of_same m sel (fun j hj => same _ (.inl ⟨by omega, by omega⟩)) w0,
    mapMax_wordAt_of_same m sel (fun j hj => same _ (.inl ⟨by omega, by omega⟩)) w1,
    mapMax_wordAt_of_same m sel (fun j hj => same _ (.inl ⟨by omega, by omega⟩)) w2,
    (same _ (.inl ⟨by omega, by omega⟩)).trans z,
    mapMax_bytesAt_of_same m sel (fun j hj => same _ (.inr ⟨by omega, by omega⟩)) bs⟩

theorem decAt_of_ext {s u : KernelState} (e : u.external = s.external) {d b : Nat} {raw : ByteArray}
    {p : Nat} (dec : DecAt s d b raw p) : DecAt u d b raw p := by
  obtain ⟨w0, w1, w2, z, bs⟩ := dec
  exact ⟨mapMax_bytesAt_of_ext e w0, mapMax_bytesAt_of_ext e w1, mapMax_bytesAt_of_ext e w2,
    (gateByte_of_ext e _).trans z, mapMax_bytesAt_of_ext e bs⟩

/-! ### PID 1's view -/

theorem Pre.holds_congr {A : Act} {t u : KernelState} (hrip : u.RIP = t.RIP)
    (hreg : ∀ r, u.regValue r = t.regValue r)
    (hb : ∀ x, Control.gateByte u x = Control.gateByte t x) (p : Pre) :
    p.holds A u ↔ p.holds A t := by
  cases p <;> simp only [Pre.holds, AttestWord, hrip, hreg, hb]

theorem Post.holds_congr {A : Act} {H t u : KernelState} (hrip : u.RIP = t.RIP)
    (hreg : ∀ r, u.regValue r = t.regValue r) (hfl : u.RFLAGS = t.RFLAGS)
    (hb : ∀ x, Control.gateByte u x = Control.gateByte t x) (p : Post) :
    p.holds A H u ↔ p.holds A H t := by
  cases p <;> simp only [Post.holds, Fx, Same, Out, OkW, AttestWord, hrip, hreg, hfl, hb]

theorem Live.of_view {A : Act} {t u : KernelState} (v : SameProcessView t u) (l : Live A t) :
    Live A u := by
  have hrip : u.RIP = t.RIP := (congrArg (fun x : KernelState => x.RIP) v.cpu).trans rfl
  have hreg : ∀ r, u.regValue r = t.regValue r :=
    fun r => (congrArg (fun x : KernelState => x.regValue r) v.cpu).trans rfl
  have hfl : u.RFLAGS = t.RFLAGS := (congrArg (fun x : KernelState => x.RFLAGS) v.cpu).trans rfl
  have hb := gateByte_of_view v
  rcases l with ⟨⟨p, hp⟩, rsi, kept, mem⟩ | ⟨H, hd, ⟨q, hq⟩, kept⟩
  · exact .inl ⟨⟨p, (Pre.holds_congr hrip hreg hb p).mpr hp⟩, (hreg _).trans rsi,
      kept.of_regs fun r _ _ _ _ => hreg r, fun x hx => (hb x).trans (mem x hx)⟩
  · exact .inr ⟨H, hd, ⟨q, (Post.holds_congr hrip hreg hfl hb q).mpr hq⟩,
      kept.of_regs fun r _ _ _ _ => hreg r⟩

/-! ### Own steps with the arguments -/

theorem post_step {A : Act} {H : KernelState} {h t w i u es g} (ok : OutOk A)
    (saved : AttestWord H 0x4479c0 (A.s.regValue .rbx))
    (inv : Invariant installed h t w) (on : Control.selected t) (mu : Control.MachineControl g u)
    (p : Post) (src : p.holds A H t) (kept : Saved5 A t) (n6 : p ≠ .f6) (n4 : p ≠ .g4)
    (step : Engine.step P t (.run i) = .next u es) : Next A H ⟨t, .run i, u, es⟩ := by
  cases p with
  | c2 => exact step_c2 inv on src kept step
  | c7e => exact step_c7e inv on src kept step
  | c7o => exact step_c7o inv on src kept step
  | c9 => exact step_c9 inv on src kept step
  | ce => exact step_ce inv on src kept step
  | d0 => exact step_d0 inv on src kept step
  | d2 => exact step_d2 inv on src kept step
  | d7 => exact step_d7 inv on src kept step
  | d9 => exact step_d9 inv on src kept step
  | de => exact step_de inv on src kept step
  | e2 => exact step_e2 inv on src kept step
  | e4 => exact step_e4 ok inv on src kept step
  | e8 => exact step_e8 inv on src kept step
  | ea => exact step_ea ok inv on src kept step
  | ed => exact step_ed inv on src kept step
  | ef => exact step_ef ok inv on mu src kept step
  | f1 => exact step_f1 inv on src kept step
  | f5 => exact step_f5 ok saved inv on src kept step
  | f6 => exact (n6 rfl).elim
  | f7 => exact step_f7 ok inv on mu src kept step
  | fb => exact step_fb inv on src kept step
  | fd => exact step_fd ok inv on mu src kept step
  | ff => exact step_ff inv on src kept step
  | g3 => exact step_g3 ok saved inv on src kept step
  | g4 => exact (n4 rfl).elim

theorem live_step {A : Act} {h t w i u es g} (ok : ArgsOK A) (inv : Invariant installed h t w)
    (on : Control.selected t) (mu : Control.MachineControl g u) (l : Live A t)
    (notCall : t.RIP.toNat ≠ 0x4062bd) (notRet : t.RIP.toNat ≠ 0x4062f6 ∧ t.RIP.toNat ≠ 0x406304)
    (step : Engine.step P t (.run i) = .next u es) : Live A u := by
  rcases l with ⟨⟨p, hp⟩, rsi, kept, mem⟩ | ⟨H, hd, ⟨q, hq⟩, kept⟩
  · have nb : p ≠ .bd := by
      rintro rfl
      exact notCall (by rw [hp.1]; rfl)
    exact .inl (pre_step inv on mu p hp rsi kept mem nb step).2.2
  · have n6 : q ≠ .f6 := by
      rintro rfl
      exact notRet.1 (by rw [hq.1]; rfl)
    have n4 : q ≠ .g4 := by
      rintro rfl
      exact notRet.2 (by rw [hq.1]; rfl)
    obtain ⟨_, _, q', hq', kept'⟩ := post_step ok.out hd.1 inv on mu q hq kept n6 n4 step
    exact .inr ⟨H, hd, ⟨q', hq'⟩, kept'⟩

/-- At the inner CALL `Live` is `Pre.bd`. -/
theorem live_bd {A : Act} {t : KernelState} (l : Live A t) (pc : t.RIP.toNat = 0x4062bd) :
    PreAt A t := by
  rcases l with pa | ⟨H, _, ⟨q, hq⟩, _⟩
  · exact pa
  · exfalso
    cases q <;> (have rip := hq.1; rw [rip] at pc; exact absurd pc (by decide))

/-- At a RET `Live` is `f6` or `g4`. -/
theorem live_ret {A : Act} {t : KernelState} (l : Live A t)
    (pc : t.RIP.toNat = 0x4062f6 ∨ t.RIP.toNat = 0x406304) :
    ∃ H, HeadDone A H ∧ Saved5 A t ∧ (Post.f6.holds A H t ∨ Post.g4.holds A H t) := by
  rcases l with ⟨⟨p, hp⟩, _, _, _⟩ | ⟨H, hd, ⟨q, hq⟩, kept⟩
  · exfalso
    cases p <;> (have rip := hp.1; rw [rip] at pc; exact absurd pc (by decide))
  · refine ⟨H, hd, kept, ?_⟩
    cases q
    case f6 => exact .inl hq
    case g4 => exact .inr hq
    all_goals (exfalso; have rip := hq.1; rw [rip] at pc; exact absurd pc (by decide))

/-- At the inner CALL: `head`'s arguments. -/
theorem preBd_of {A : Act} {h t w} (ok : ArgsOK A) (inv : Invariant installed h t w)
    (on : Control.selected t) (pa : PreAt A t) (pc : t.RIP.toNat = 0x4062bd) : PreBd A t := by
  obtain ⟨⟨p, hp⟩, rsi, kept, mem⟩ := pa
  have bd : Pre.bd.holds A t := by
    cases p
    case bd => exact hp
    all_goals (exfalso; have rip := hp.1; rw [rip] at pc; exact absurd pc (by decide))
  obtain ⟨_, sp, _, di, _⟩ := id bd
  obtain ⟨oLo, oHi, dLo, dHi, bLo, bHi, od, bo, bdd⟩ := ok.bounds
  obtain ⟨⟨_, _, dec, posLe, _⟩, _⟩ := ok
  have m := inv.endpoint.refined.machine
  have spN : (t.regValue .rsp).toNat = 0x4479a0 := by rw [sp]; rfl
  refine ⟨bd, rsi, kept, mem, by rw [di]; rfl, by rw [rsi]; exact ofNat_toNat (by omega),
    decAt_of_same m on (fun x hx => mem x (.inr (by omega))) dec, posLe, ?_⟩
  unfold Sep
  rw [spN]
  exact ⟨by omega, by omega, by omega, by omega, dHi, bHi, .inl (by omega), .inr (by omega), bdd⟩

/-! ### `head`'s return -/

theorem live_after_head {A : Act} {g H : KernelState} (ok : ArgsOK A) (pb : PreBd A g)
    (hr : HeadR g H) (rip : H.RIP = g.RIP + 5) : Live A H := by
  obtain ⟨⟨pc, sp, bx, _, saved⟩, _, kept, mem, args⟩ := pb
  obtain ⟨oLo, oHi, dLo, dHi, bLo, bHi, od, bo, bdd⟩ := ok.bounds
  obtain ⟨cs, frame, res⟩ := hr _ _ _ _ _ args
  have spH : H.regValue .rsp = 0x4479a0 := (cs .rsp (by simp)).trans sp
  have bxH : H.regValue .rbx = BitVec.ofNat 64 A.o := (cs .rbx (by simp)).trans bx
  have keptH : Saved5 A H := ⟨(cs .rbp (by simp)).trans kept.1, (cs .r12 (by simp)).trans kept.2.1,
    (cs .r13 (by simp)).trans kept.2.2.1, (cs .r14 (by simp)).trans kept.2.2.2.1,
    (cs .r15 (by simp)).trans kept.2.2.2.2⟩
  have spN : (g.regValue .rsp).toNat = 0x4479a0 := by rw [sp]; rfl
  have keepG : ∀ x, ¬ (0x4479a8 ≤ x ∧ x < 0x4479a8 + 0x18) → ¬ (A.d + 0x10 ≤ x ∧ x < A.d + 0x18) →
      ¬ (0x4479a0 - 0x400 ≤ x ∧ x < 0x4479a0) → Control.gateByte H x = Control.gateByte g x := by
    intro x h1 h2 h3
    exact frame x h1 h2 (by rw [spN]; exact h3)
  have hd : HeadDone A H :=
    ⟨fun j hj => (keepG _ (by omega) (by omega) (by omega)).trans (saved j hj),
      fun x h1 h2 => (keepG x (by omega) h1 (by omega)).trans (mem x (by omega))⟩
  refine .inr ⟨H, hd, ⟨.c2, by rw [rip, pc]; rfl, ⟨spH, bxH⟩, fun _ => rfl, ?_⟩, keptH⟩
  rcases res with ⟨tag, m, v, p, maj, word, dec, val⟩ | tag1
  · refine .inr ⟨tag, m, maj, fun five => ⟨v, p, ?_⟩⟩
    have hv := val (.inr (.inr five))
    rw [five] at hv
    have lt := (mapMax_cborHead_bounds hv).2.2
    have m5 : m = 5 := UInt8.toNat_inj.mp (by rw [five]; rfl)
    exact ⟨by rw [← m5]; exact maj, mapMax_attest_of_word lt word, lt, dec, hv⟩
  · exact .inl tag1

/-! ### The outer CALL -/

theorem live_entry {A : Act} {h c j} {e : Edge} (ok : ArgsOK A) (es : e.before = A.s)
    (inv : Invariant installed h e.before c) (sel : Control.selected e.before)
    (site : e.before.RIP.toNat = 0x402f52 ∨ e.before.RIP.toNat = 0x402fd3)
    (step : Engine.step P e.before (.run j) = .next e.after e.events) : Live A e.after := by
  have sp0 : e.before.regValue .rsp = 0x4479d0 := by rw [es]; exact ok.2
  obtain ⟨⟨di, si, _, _, _⟩, _⟩ := ok
  rw [← es] at di si
  have m := inv.endpoint.refined.machine
  obtain ⟨_, rip, sp, _, regs, frame⟩ := gate_call_direct_mem (target := 0x4062b0) m sel
    (by rcases site with h | h <;> rw [h] <;> decide +kernel)
    (by rcases site with h | h <;> rw [h] <;> decide +kernel) step (by rw [sp0]; decide)
  have spN : (e.before.regValue .rsp - 8).toNat = 0x4479c8 := by rw [sp0]; rfl
  have ofN : ∀ r : X86.Syntax.Reg, ∀ n : Nat, (e.before.regValue r).toNat = n →
      e.before.regValue r = BitVec.ofNat 64 n := fun r n hn => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt (BitVec.isLt _)]
  have b2s : ∀ r, e.before.regValue r = A.s.regValue r := fun r => by rw [es]
  refine .inl ⟨⟨.b0, rip, by rw [sp, sp0]; rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [regs .rdi (by decide), ofN .rdi _ di]
  · rw [regs .rbx (by decide), es]
  · rw [regs .rsi (by decide), ofN .rsi _ si]
  · exact ⟨(regs .rbp (by decide)).trans (b2s _), (regs .r12 (by decide)).trans (b2s _),
      (regs .r13 (by decide)).trans (b2s _), (regs .r14 (by decide)).trans (b2s _),
      (regs .r15 (by decide)).trans (b2s _)⟩
  · intro x hx
    rw [← es]
    exact frame x (by rw [spN]; omega)

/-! ### The RET -/

theorem live_exit {A : Act} {h t w i u es} (ok : ArgsOK A) (inv : Invariant installed h t w)
    (on : Control.selected t) (l : Live A t)
    (pc : t.RIP.toNat = 0x4062f6 ∨ t.RIP.toNat = 0x406304)
    (step : Engine.step P t (.run i) = .next u es) (ext : u.external = t.external)
    (spRet : u.regValue .rsp = A.s.regValue .rsp) :
    CalleeSaved A.s u ∧ FrameK A.s u A.o 0x10 A.d 0x1000 ∧
      ((Control.gateByte u A.o = some 0 ∧ ∃ v p, CborHead A.raw A.pos 5 = some (v, p) ∧ v ≤ 1 ∧
          wordAt u (A.o + 8) v ∧ DecAt u A.d A.b A.raw p) ∨
        Control.gateByte u A.o = some 1) := by
  obtain ⟨oLo, oHi, dLo, dHi, bLo, bHi, od, bo, bdd⟩ := ok.bounds
  have m := inv.endpoint.refined.machine
  obtain ⟨H, ⟨_, hframe⟩, kept, fin⟩ := live_ret l pc
  have regs : ∀ r : X86.Syntax.Reg, r ≠ .rsp → u.regValue r = t.regValue r := by
    intro r hr
    rcases pc with p | p
    · exact Sub.Kept.RegRows.R4062b0.reg4062f6 inv on p step r (by simpa using hr)
    · exact Sub.Kept.RegRows.R4062b0.reg406304 inv on p step r (by simpa using hr)
  have bxT : t.regValue .rbx = A.s.regValue .rbx := by
    rcases fin with f | f
    · exact f.2.2.1
    · exact f.2.2.1
  have out : Out A H t := by
    rcases fin with f | f
    · exact f.2.2.2.1
    · exact f.2.2.2.1
  have saved : CalleeSaved A.s u := by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (regs _ (by decide)).trans bxT
    · exact (regs _ (by decide)).trans kept.1
    · exact (regs _ (by decide)).trans kept.2.1
    · exact (regs _ (by decide)).trans kept.2.2.1
    · exact (regs _ (by decide)).trans kept.2.2.2.1
    · exact (regs _ (by decide)).trans kept.2.2.2.2
    · exact spRet
  have spN : (A.s.regValue .rsp).toNat = 0x4479d0 := by rw [ok.2]; rfl
  have frameK : FrameK A.s u A.o 0x10 A.d 0x1000 := by
    intro x h1 h2 h3
    rw [spN] at h3
    exact (gateByte_of_ext ext x).trans ((out x h1).trans (hframe x h2 (by omega)))
  refine ⟨saved, frameK, ?_⟩
  rcases fin with ⟨_, _, _, _, tag⟩ | ⟨_, _, _, _, ⟨v, p, map, le, word⟩, tag⟩
  · exact .inr ((gateByte_of_ext ext _).trans tag)
  · refine .inl ⟨(gateByte_of_ext ext _).trans tag, v, p, map.2.2.2.2, le,
      mapMax_bytesAt_of_ext ext (mapMax_word_of_attest m on map.2.2.1 word), ?_⟩
    refine decAt_of_ext ext (decAt_of_same m on (fun x hx => out x ?_) map.2.2.2.1)
    rcases hx with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · rcases od with q | q <;> omega
    · rcases bo with q | q <;> omega

/-! ### Without the arguments: the PCs of `map_max` -/

/-- `map_max`'s instructions. -/
def mmPCs : List Nat :=
  [0x4062b0, 0x4062b1, 0x4062b5, 0x4062b8, 0x4062bd, 0x4062c2, 0x4062c7, 0x4062c9, 0x4062ce,
    0x4062d0, 0x4062d2, 0x4062d7, 0x4062d9, 0x4062de, 0x4062e2, 0x4062e4, 0x4062e8, 0x4062ea,
    0x4062ed, 0x4062ef, 0x4062f1, 0x4062f5, 0x4062f6, 0x4062f7, 0x4062fb, 0x4062fd, 0x4062ff,
    0x406303, 0x406304]

/-- One own step inside `map_max`: the stack kept, PID 1 selected, `RIP` inside. -/
def WOut (e : Edge) : Prop :=
  stackChange e = .keep ∧ Control.selected e.after ∧ e.after.RIP.toNat ∈ mmPCs

theorem w_fall {pc next : BitVec 64} {se : Census.StackEffect}
    (spec : Census.StepSpec pc (.ord se (.fall next)))
    (keepSe : ∀ {s u i es}, se.Holds s u i es → stackChange ⟨s, .run i, u, es⟩ = .keep)
    (mem : next.toNat ∈ mmPCs) {h t w i u es} (inv : Invariant installed h t w)
    (sel : Control.selected t) (pc : t.RIP = pc) (step : Engine.step P t (.run i) = .next u es) :
    WOut ⟨t, .run i, u, es⟩ := by
  obtain ⟨row, holds, nx⟩ := spec inv sel pc step
  exact ⟨keepSe holds, ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩,
    by rw [show u.RIP = next from nx.1]; exact mem⟩

theorem w_branch {pc target : BitVec 64} {fo : Option (BitVec 64)} {se : Census.StackEffect}
    (spec : Census.StepSpec pc (.ord se (.branch target fo)))
    (keepSe : ∀ {s u i es}, se.Holds s u i es → stackChange ⟨s, .run i, u, es⟩ = .keep)
    (m1 : target.toNat ∈ mmPCs) (m2 : ∀ f, fo = some f → f.toNat ∈ mmPCs)
    {h t w i u es} (inv : Invariant installed h t w)
    (sel : Control.selected t) (pc : t.RIP = pc) (step : Engine.step P t (.run i) = .next u es) :
    WOut ⟨t, .run i, u, es⟩ := by
  obtain ⟨row, holds, nx⟩ := spec inv sel pc step
  refine ⟨keepSe holds, ⟨row.current.trans sel.1, by rw [row.task]; exact sel.2⟩, ?_⟩
  rcases nx.2.2.2.2 with hu | ⟨f, hf, hu, _⟩
  · rw [hu]; exact m1
  · rw [hu]; exact m2 f hf

theorem w_step {h t w i u es} (inv : Invariant installed h t w) (sel : Control.selected t)
    (pc : t.RIP.toNat ∈ mmPCs) (notCall : t.RIP.toNat ≠ 0x4062bd)
    (notRet : t.RIP.toNat ≠ 0x4062f6 ∧ t.RIP.toNat ≠ 0x406304)
    (step : Engine.step P t (.run i) = .next u es) : WOut ⟨t, .run i, u, es⟩ := by
  simp only [mmPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc |
    pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · exact w_fall Census.F4062b0.step4062b0 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062b1 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062b5 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062b8 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact (notCall pc).elim
  · exact w_fall Census.F4062b0.step4062c2 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_branch Census.F4062b0.step4062c7 (fun h => h.2) (by decide)
      (fun f hf => by cases hf; decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062c9 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_branch Census.F4062b0.step4062ce (fun h => h.2) (by decide)
      (fun f hf => by cases hf) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062d0 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062d2 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_branch Census.F4062b0.step4062d7 (fun h => h.2) (by decide)
      (fun f hf => by cases hf; decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062d9 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062de (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_branch Census.F4062b0.step4062e2 (fun h => h.2) (by decide)
      (fun f hf => by cases hf; decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062e4 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_branch Census.F4062b0.step4062e8 (fun h => h.2) (by decide)
      (fun f hf => by cases hf) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062ea (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062ed (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062ef (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062f1 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062f5 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact (notRet.1 pc).elim
  · exact w_fall Census.F4062b0.step4062f7 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062fb (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062fd (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step4062ff (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact w_fall Census.F4062b0.step406303 (fun h => h.2) (by decide) inv sel (BitVec.eq_of_toNat_eq pc) step
  · exact (notRet.2 pc).elim

/-- The inner CALL pushes `⟨e, 5⟩`, PID 1 stays selected. -/
theorem call_step {h t w i u es} (inv : Invariant installed h t w) (sel : Control.selected t)
    (pc : t.RIP.toNat = 0x4062bd) (step : Engine.step P t (.run i) = .next u es) :
    stackChange ⟨t, .run i, u, es⟩ = .push ⟨⟨t, .run i, u, es⟩, 5⟩ ∧ Control.selected u := by
  obtain ⟨row, ⟨_, push⟩, _⟩ := Census.F4062b0.step4062bd inv sel (BitVec.eq_of_toNat_eq pc) step
  exact ⟨push, row.current.trans sel.1, by rw [row.task]; exact sel.2⟩

/-- A RET of `map_max` pops. -/
theorem ret_step {h t w i u es} (inv : Invariant installed h t w) (sel : Control.selected t)
    (pc : t.RIP.toNat = 0x4062f6 ∨ t.RIP.toNat = 0x406304)
    (step : Engine.step P t (.run i) = .next u es) : stackChange ⟨t, .run i, u, es⟩ = .pop := by
  rcases pc with pc | pc
  · exact (Census.F4062b0.step4062f6 inv sel (BitVec.eq_of_toNat_eq pc) step).2.1.2
  · exact (Census.F4062b0.step406304 inv sel (BitVec.eq_of_toNat_eq pc) step).2.1.2

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft

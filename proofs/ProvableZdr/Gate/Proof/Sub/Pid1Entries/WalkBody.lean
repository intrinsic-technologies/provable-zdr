import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkParse
import ProvableZdr.Gate.Contracts.Wire.ReadFrameProtocol
import ProvableZdr.Gate.Contracts.Wire.ClassifiedDecision

/-! # The read-section walk: the body loop and the arm heads

The steps from `0x400ce2` (the body loop's top) to the kind test in front of each phase's arm.
At the loop's first pass the body read's facts come from the main proof's wire cut `readLoop`; the
rest of the loop repeats the header loop with `r15` and the receive buffer. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Contracts.Wire
open Sub.SealSite (Kept kept_of_effect regIx writesOnly)

set_option quotPrecheck false
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch

/-! ### A frame's header in front of its body -/

theorem extract_append_left {a b : ByteArray} {i j : Nat} (le : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append]
  have empty : b.extract (i - a.size) (j - a.size) = .empty :=
    ByteArray.extract_eq_empty_iff.mpr (by omega)
  rw [empty, ByteArray.append_empty]

theorem lead_append_size (t : UInt8) (n : Nat) (c : ByteArray) :
    ((ReadPart.body t n).lead ++ c).size = 8 + c.size := by
  rw [ByteArray.size_append, lead_size]

theorem lead_append_magic (t : UInt8) (n : Nat) (c : ByteArray) :
    ((ReadPart.body t n).lead ++ c).extract 0 3 = "ZG1".toUTF8 := by
  have magic : "ZG1".toUTF8 = ⟨#[0x5a, 0x47, 0x31]⟩ := by decide
  rw [extract_append_left (by rw [lead_size]; decide), lead_eq, magic]
  rfl

theorem lead_append_kind (t : UInt8) (n : Nat) (c : ByteArray) :
    ((ReadPart.body t n).lead ++ c)[3]! = t := by
  have lt : 3 < ((ReadPart.body t n).lead ++ c).size := by
    rw [lead_append_size]
    omega
  have inside : 3 < (ReadPart.body t n).lead.size := by
    rw [lead_size]
    decide
  have at3 : ∀ (L : ByteArray) (hl : 3 < L.size) (b0 b1 b2 b4 b5 b6 b7 : UInt8),
      L = ⟨#[b0, b1, b2, t, b4, b5, b6, b7]⟩ → L[3] = t := by
    rintro _ _ _ _ _ _ _ _ _ rfl
    rfl
  rw [getElem!_pos ((ReadPart.body t n).lead ++ c) 3 lt, ByteArray.getElem_append_left inside]
  exact at3 _ inside _ _ _ _ _ _ _ (lead_eq t n)

theorem kindOf_getElem (A : ByteArray) : kindOf A = A[3]! := by
  obtain ⟨d⟩ := A
  by_cases lt : 3 < d.size
  · have big : 3 < (ByteArray.mk d).size := lt
    rw [getElem!_pos (ByteArray.mk d) 3 big]
    show d[3]! = d[3]
    exact getElem!_pos d 3 lt
  · have small : ¬ 3 < (ByteArray.mk d).size := lt
    rw [getElem!_neg (ByteArray.mk d) 3 small]
    show d[3]! = default
    exact getElem!_neg d 3 lt

theorem kindOf_lead_append (t : UInt8) (n : Nat) (c : ByteArray) :
    kindOf ((ReadPart.body t n).lead ++ c) = t := by
  rw [kindOf_getElem, lead_append_kind]

theorem lenOf_lead_append (t : UInt8) {n : Nat} (small : n < 2 ^ 32) (c : ByteArray) :
    lenOf ((ReadPart.body t n).lead ++ c) = n := by
  unfold lenOf
  rw [extract_append_left (by rw [lead_size]; exact Nat.le_refl 8)]
  exact lenOf_lead t small

/-! ### The monitor on a header with part of its body -/

private theorem dispatch_empty {s : Session} (reading : Receiving s.phase) (f : Frame) :
    (Dispatch {s with pending := .empty} f).pending = .empty := by
  obtain ⟨life, phase, pending, actions⟩ := s
  cases reading <;> rw [read_dispatch_eq]
  all_goals repeat' first | rfl | split

/-- An accepted header and fewer body bytes than it announces: the monitor buffers them. -/
theorem buffered_of_fed {h0 h : List Edge} {t : UInt8} {n : Nat} {data : ByteArray}
    (recv : Receiving (monAt installed h0).session.phase)
    (ok : lengthOk (monAt installed h0).session.phase t n = true) (small : n < 2 ^ 32)
    (short : data.size < n) (fed : Fed h0 h ((ReadPart.body t n).lead ++ data)) :
    Buffered h0 h ((ReadPart.body t n).lead ++ data) := by
  have part := partial_body (s := {(monAt installed h0).session with pending := .empty}) recv
    ((ReadPart.body t n).lead ++ data)
    (by
      change 8 ≤ (ByteArray.empty ++ ((ReadPart.body t n).lead ++ data)).size
      rw [ByteArray.empty_append, lead_append_size]
      omega)
    (by
      change (ByteArray.empty ++ ((ReadPart.body t n).lead ++ data)).extract 0 3 = _
      rw [ByteArray.empty_append]
      exact lead_append_magic t n data)
    (by
      change handlerAccepts
        (lengthHandler (ByteArray.empty ++ ((ReadPart.body t n).lead ++ data))[3]!)
        (monAt installed h0).session.phase
        (Hpke.fromBE ((ByteArray.empty ++ ((ReadPart.body t n).lead ++ data)).extract 4 8)) = true
      rw [ByteArray.empty_append, lead_append_kind, header_length]
      have len : Hpke.fromBE (((ReadPart.body t n).lead ++ data).extract 4 8) = n :=
        lenOf_lead_append t small data
      rw [len]
      exact ok)
    (by
      change (ByteArray.empty ++ ((ReadPart.body t n).lead ++ data)).size <
        8 + Hpke.fromBE ((ByteArray.empty ++ ((ReadPart.body t n).lead ++ data)).extract 4 8)
      rw [ByteArray.empty_append, lead_append_size]
      have len : Hpke.fromBE (((ReadPart.body t n).lead ++ data).extract 4 8) = n :=
        lenOf_lead_append t small data
      rw [len]
      omega)
  refine ⟨?_, fed.2⟩
  rw [fed.1, part]
  change _ = {(monAt installed h0).session with pending := (ReadPart.body t n).lead ++ data}
  simp only [ByteArray.empty_append]

/-- At the body loop's top after the header: the main proof's wire cut gives the pending body read. -/
theorem bodyTop_pending {h h0 : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (active : Control.selected s) (pc : s.RIP = 0x400ce2)
    (site : siteAt h s = .readFrame) (recv : Receiving (monAt installed h0).session.phase)
    (c : Clause .bodyTop h0 h s (cap s)) : BodyPending h0 h (cap s) := by
  refine c.elim (fun ⟨A, fed, bound, r12, r14⟩ => ?_) id
  have nonempty := nonempty_at_wire_site inv (by rw [site]; decide)
  obtain ⟨p, base, copied, ch, ppc, cursor, _, _, regs, _⟩ :=
    (inv.endpoint.refined.wire nonempty).readLoop false active (by rw [pc]; decide)
  cases p with
  | header => exact absurd ppc (by decide)
  | body t n =>
    obtain ⟨okH, small⟩ := cursor.header t n rfl
    have pend := cursor.pending
    have short : copied.size < n := cursor.remaining
    obtain ⟨_, _, r15⟩ := regs
    have r15' : (s.regValue .r15).toNat = n - copied.size := r15
    have parse := read_parse (s := {(monAt installed h0).session with pending := .empty}) recv A
      (by
        change (ByteArray.empty ++ A).size ≤ 8 + Hpke.fromBE ((ByteArray.empty ++ A).extract 4 8)
        rw [ByteArray.empty_append]
        exact bound)
    rw [← fed.1] at parse
    have big : 8 ≤ (monAt installed h).session.pending.size := by
      rw [pend, lead_append_size]
      omega
    cases parse with
    | reject _ _ _ cleared =>
      rw [cleared] at big
      exact absurd big (by decide)
    | dispatch _ _ _ _ run =>
      rw [run, dispatch_empty recv] at big
      exact absurd big (by decide)
    | buffer _ same =>
      have buf : Buffered h0 h A := by
        refine ⟨?_, fed.2⟩
        rw [same]
        change _ = {(monAt installed h0).session with pending := A}
        simp only [ByteArray.empty_append]
      have eqA : A = (ReadPart.body t n).lead ++ copied :=
        (congrArg Session.pending buf.1).symm.trans pend
      subst eqA
      have phase : (monAt installed h).session.phase = (monAt installed h0).session.phase := by
        have same := congrArg Session.phase buf.1
        exact same
      rw [phase] at okH
      refine ⟨t, n, copied, buf, okH, small, short, ?_, ?_, ?_⟩
      · rw [r12, kindOf_lead_append]
      · rw [r14, lenOf_lead_append t small]
      · change (s.regValue .r15).toNat + copied.size = n
        omega

/-! ### The body loop -/

/-- The body loop's top; the first pass uses the wire cut, so it needs the site. -/
theorem s_ce2 {h h' h0 : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs}
    {es : List Event} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x400ce2) (sess : Sess h h')
    (site : siteAt h s = .readFrame) (recv : Receiving (monAt installed h0).session.phase)
    (c : Clause .bodyTop h0 h s (cap s)) : Mem s u ∧ Lands h0 h' u :=
  keepRow F400980P1.row400ce2 .rdi 0x400ce5 .bodyPend inv.endpoint.refined.machine active step pc
    sess (bodyTop_pending inv active pc site recv c)

theorem s_ce5 : StepFrom 0x400ce5 (some .bodyPend) := fun inv active step pc _ sess _ c =>
  keepRow F400980P1.row400ce5 .rsi 0x400ce8 .bodyPend inv.endpoint.refined.machine active step pc sess c

theorem s_ce8 : StepFrom 0x400ce8 (some .bodyPend) := fun inv active step pc _ sess _ c =>
  keepRow F400980P1.row400ce8 .rdx 0x400ceb .bodyPend inv.endpoint.refined.machine active step pc sess c

theorem s_cf0 : StepFrom 0x400cf0 (some .bodyRet) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400cf0 0x400cf4 (some .bodyEintr) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (s.regValue .rax)
          ((0xfc : BitVec 8).signExtend 64))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      refine ⟨BodyRet.move sess ext (k.get .rax (by decide)) (k.get .r12 (by decide))
        (k.get .r14 (by decide)) (k.get .r15 (by decide)) c, fun t => ?_⟩
      have eq : s.regValue .rax = _ := (cmp_zf al).mp t
      change (u.regValue .rax).toInt = -4
      rw [k.regs _ (by decide), eq]
      rfl

theorem s_cf4 : StepFrom 0x400cf4 (some .bodyEintr) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc8 4 0xec) 4 0x400cf4 (some .bodyTop) (some .bodyRet) inv.endpoint.refined.machine
    active step pc sess
    (fun t => by
      obtain ⟨⟨k, n, copied, ok, small, short, r12, r14, r15, eintr, _⟩, minus⟩ := c
      exact .inr ⟨k, n, copied, (eintr (minus t)).1, ok, small, short, r12, r14, r15⟩)
    (fun _ => c.1)

theorem s_cf6 : StepFrom 0x400cf6 (some .bodyRet) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400cf6 0x400cf9 (some .bodySign) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (testFlags (s.regValue .rax &&& s.regValue .rax)).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      refine ⟨BodyRet.move sess ext (k.get .rax (by decide)) (k.get .r12 (by decide))
        (k.get .r14 (by decide)) (k.get .r15 (by decide)) c, fun nt => ?_⟩
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax &&& s.regValue .rax == 0) :=
        al.2.2.2.1
      have sf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb :=
        al.2.2.2.2.1
      have of_ : (StatusFlags.ofRFLAGS u.RFLAGS).OF = false := al.2.2.2.2.2
      rw [BitVec.and_self] at zf sf
      change (u.regValue .rax).toInt > 0
      rw [k.regs _ (by decide)]
      have cond : condHolds 14 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
        cases c : condHolds 14 (StatusFlags.ofRFLAGS u.RFLAGS) with
        | false => rfl
        | true => exact (nt c).elim
      have both : ((StatusFlags.ofRFLAGS u.RFLAGS).ZF ||
          ((StatusFlags.ofRFLAGS u.RFLAGS).SF != (StatusFlags.ofRFLAGS u.RFLAGS).OF)) = false := cond
      rw [zf, sf, of_] at both
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, bne_eq_false_iff_eq] at both
      exact toInt_pos both.1 both.2

theorem s_cf9 : StepFrom 0x400cf9 (some .bodySign) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 14 0xfffffca7) 14 0x400cf9 none (some .bodyCmp) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial) (fun nt => ⟨c.1, c.2 nt⟩)

theorem s_cff : StepFrom 0x400cff (some .bodyCmp) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400cff 0x400d02 (some .bodyBound) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (s.regValue .r15)
          (s.regValue .rax))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      have rax : (cap u).get .rax = (cap s).get .rax := k.regs _ (by decide)
      have r15 : (cap u).get .r15 = (cap s).get .r15 := k.regs _ (by decide)
      refine ⟨BodyRet.move sess ext rax (k.get .r12 (by decide)) (k.get .r14 (by decide)) r15 c.1,
        by rw [rax]; exact c.2, fun nt => ?_⟩
      rw [rax, r15]
      exact Nat.le_of_not_lt fun lt => nt ((cmp_cf al).mpr lt)

theorem s_d02 : StepFrom 0x400d02 (some .bodyBound) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 2 0xfffffc9e) 2 0x400d02 none (some .bodyAdd) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial) (fun nt => ⟨c.1, c.2.1, c.2.2 nt⟩)

theorem s_d08 : StepFrom 0x400d08 (some .bodyAdd) := fun inv active step pc _ sess _ c =>
  keepRow F400980P1.row400d08 .rbp 0x400d0b .bodyAdd inv.endpoint.refined.machine active step pc sess c

theorem s_d0b : StepFrom 0x400d0b (some .bodyAdd) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400d0b 0x400d0e (some .bodyNext) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨⟨t, n, copied, ok, small, _, r12, r14, sum, _, pos⟩, positive, bound⟩ := c
      obtain ⟨bs, size, fed, buffer⟩ := pos positive
      have k : Kept .r15 s u := kept_of_effect eff rfl
      have r15 : (cap u).get .r15 = s.regValue .r15 - s.regValue .rax := eff.writes
      have al : (StatusFlagsOutcome.ofStatusFlags (subSpec (s.regValue .r15)
          (s.regValue .rax)).2).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r15 - s.regValue .rax == 0) :=
        al.2.2.2.1
      have some := toNat_pos_of_toInt positive
      change 0 < (s.regValue .rax).toNat at some
      change (s.regValue .rax).toNat ≤ (s.regValue .r15).toNat at bound
      change (s.regValue .r15).toNat + copied.size = n at sum
      change bs.size = (s.regValue .rax).toNat at size
      refine ⟨⟨t, n, copied ++ bs, ok, small, ?_, (k.get .r12 (by decide)).trans r12,
        (k.get .r14 (by decide)).trans r14, ?_, fed.move sess, bytesAt_ext ext buffer⟩, ?_⟩
      · rw [ByteArray.size_append]
        omega
      · rw [r15, BitVec.toNat_sub_of_le (BitVec.le_def.mpr bound), ByteArray.size_append]
        omega
      · rw [r15]
        change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = true ↔ _
        rw [zf]
        simp

theorem s_d0e : StepFrom 0x400d0e (some .bodyNext) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess recv c =>
  jccStep (.jcc8 5 0xd2) 5 0x400d0e (some .bodyTop) (some .done) inv.endpoint.refined.machine
    active step pc sess
    (fun t => by
      obtain ⟨⟨k, n, data, ok, small, _, r12, r14, sum, fed, _⟩, flag⟩ := c
      have nz : (cap s).get .r15 ≠ 0 := flag.mp t
      have left : 0 < ((cap s).get .r15).toNat := by
        rcases Nat.eq_zero_or_pos ((cap s).get .r15).toNat with z | q
        · exact (nz (BitVec.eq_of_toNat_eq z)).elim
        · exact q
      have short : data.size < n := by omega
      exact .inr ⟨k, n, data, buffered_of_fed recv ok small short fed, ok, small, short, r12, r14,
        sum⟩)
    (fun nt => by
      obtain ⟨⟨k, n, data, ok, small, _, r12, r14, sum, fed, buffer⟩, flag⟩ := c
      have zero : (cap s).get .r15 = 0 := Classical.byContradiction fun ne => nt (flag.mpr ne)
      rw [zero] at sum
      have full : data.size = n := by simpa using sum
      subst full
      exact ⟨⟨k, r12, ⟨k, data.size, ok, r14⟩, fun _ => ⟨data, ok, fed, buffer, r14⟩⟩,
        .body k data ok small fed r12 r14⟩)

/-! ### The phase switch -/

theorem s_d10 : StepFrom 0x400d10 (some .done) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400d10 0x400d17 (some .state) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      have m := inv.endpoint.refined.machine
      have k : Kept .rax s u := kept_of_effect eff rfl
      have rel : (0x400d10 + BitVec.ofNat 64 7 : BitVec 64) +
          (Img.place_f_400980.rel32 Img.Fn.f_400980.code 27).signExtend 64 = 0x5510e0 := by
        decide +kernel
      have rax : (cap u).get .rax = (memLoad s.external ((0x400d10 + BitVec.ofNat 64 7 : BitVec 64) +
          (Img.place_f_400980.rel32 Img.Fn.f_400980.code 27).signExtend 64) 8).setWidth 64 :=
        eff.writes
      rw [rel] at rax
      obtain ⟨ref, _, _⟩ := m.user active
      have present : (Control.gateByte s 0x5510e0).isSome = true :=
        m.images.gateBssReadable (Option.get_mem ref.present) (by decide) (by decide)
      obtain ⟨b, byte⟩ := Option.isSome_iff_exists.mp present
      have load := load8 m active (a := 0x5510e0) (by decide) (by decide) byte
      refine ⟨DoneRead.move c sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), b,
        (gateByte_ext ext _).trans byte, ?_⟩
      rw [rax, load]
      exact ofNat8_setWidth b

theorem s_d17 : StepFrom 0x400d17 (some .state) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400d17 0x400d1b (some .stateJa) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨done, b, byte, rax⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have flags : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (s.regValue .rax) (3 : BitVec 64))).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      refine ⟨done.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)), b,
        (gateByte_ext ext _).trans byte, (k.get .rax (by decide)).trans rax, fun taken => ?_⟩
      change (!((StatusFlags.ofRFLAGS u.RFLAGS).CF || (StatusFlags.ofRFLAGS u.RFLAGS).ZF)) = true at taken
      have both : (StatusFlags.ofRFLAGS u.RFLAGS).CF = false ∧
          (StatusFlags.ofRFLAGS u.RFLAGS).ZF = false := by simpa using taken
      obtain ⟨cf, zf⟩ := both
      have ge : ¬ (s.regValue .rax).toNat < (3 : BitVec 64).toNat := by
        intro lt
        rw [(cmp_cf flags).mpr lt] at cf
        contradiction
      have ne : (s.regValue .rax).toNat ≠ (3 : BitVec 64).toNat := by
        intro eq
        rw [(cmp_zf flags).mpr (BitVec.eq_of_toNat_eq eq)] at zf
        contradiction
      change s.regValue .rax = _ at rax
      rw [rax, BitVec.toNat_ofNat] at ge ne
      change ¬ b.toNat % 2^64 < 3 at ge
      change b.toNat % 2^64 ≠ 3 at ne
      have := b.toNat_lt
      omega

theorem s_d1b : StepFrom 0x400d1b (some .state) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 7 0x33b) 7 0x400d1b none (some .state) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial) (fun _ => c)

theorem s_d1b_flags : StepFrom 0x400d1b (some .stateJa) := fun inv active step pc rsp sess recv c =>
  s_d1b inv active step pc rsp sess recv (by
    obtain ⟨done, b, byte, reg, _⟩ := c
    exact ⟨done, b, byte, reg⟩)

/-- The switch on the session's state byte, under the bound on its index. -/
theorem s_d21 {h h' h0 : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs}
    {es : List Event} (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x400d21) (sess : Sess h h')
    (bound : (s.regValue .rax).toNat < 4) (c : Clause .state h0 h s (cap s)) :
    Mem s u ∧ Lands h0 h' u := by
  obtain ⟨done, b, byte, rax⟩ := c
  change s.regValue .rax = _ at rax
  have small := b.toNat_lt
  refine switchStep .mainPhase Receive.MainRows.site400d21 SpecialRows.step400d21
    [some .attestArm, some .loadArm, some .weightsArm, some .reqArm]
    inv active step pc sess bound fun k lt z => ?_
  change (s.regValue .rax).toNat = k at z
  rw [rax, BitVec.toNat_ofNat] at z
  have lt4 : k < 4 := lt
  have bk : b.toNat = k := by omega
  match k, lt4, bk with
  | 0, _, bk =>
    have zero : b = 0 := UInt8.toNat_inj.mp bk
    rw [zero] at byte
    exact ⟨done, byte⟩
  | 1, _, bk =>
    have one : b = 1 := UInt8.toNat_inj.mp bk
    rw [one] at byte
    exact ⟨done, byte⟩
  | 2, _, bk =>
    have two : b = 2 := UInt8.toNat_inj.mp bk
    rw [two] at byte
    exact ⟨done, byte⟩
  | 3, _, bk =>
    have three : b = 3 := UInt8.toNat_inj.mp bk
    rw [three] at byte
    exact ⟨done, byte⟩
  | k + 4, lt4, _ => exact absurd lt4 (by omega)

/-! ### The arm heads -/

/-! ### The REQ/END arm head -/

theorem setWidth_32_64_32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

/-- `mov %r12d,%eax`. -/
theorem s_e7a : StepFrom 0x400e7a (some .reqArm) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400e7a 0x400e7d (some .reqMov) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨done, byte⟩ := c
      have k : Kept .rax s u := kept_of_effect eff rfl
      have rax : (cap u).get .rax = ((s.regValue .r12).setWidth 32).setWidth 64 := eff.writes
      refine ⟨done.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)),
        (gateByte_ext ext _).trans byte, ?_⟩
      rw [rax, k.get .r12 (by decide), setWidth_32_64_32]
      try rfl

/-- `or $4,%eax`. -/
theorem s_e7d : StepFrom 0x400e7d (some .reqMov) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400e7d 0x400e80 (some .reqOr) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨done, byte, low⟩ := c
      have k : Kept .rax s u := kept_of_effect eff rfl
      have rax : (cap u).get .rax = ((s.regValue .rax).setWidth 32 ||| 4).setWidth 64 := eff.writes
      refine ⟨done.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)),
        (gateByte_ext ext _).trans byte, ?_⟩
      rw [rax, k.get .r12 (by decide), setWidth_32_64_32]
      change (s.regValue .rax).setWidth 32 ||| 4 = (s.regValue .r12).setWidth 32 ||| 4
      change (s.regValue .rax).setWidth 32 = (s.regValue .r12).setWidth 32 at low
      rw [low]

private theorem not_jne_iff_zf {ctx : Ctx} :
    ¬ Taken 5 ctx ↔ (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = true := by
  change (¬ (!(StatusFlags.ofRFLAGS ctx.RFLAGS).ZF) = true) ↔ _
  cases (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF <;> decide

/-- `cmp $6,%eax`. -/
theorem s_e80 : StepFrom 0x400e80 (some .reqOr) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400e80 0x400e83 (some .reqJne) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨done, byte, low⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec ((s.regValue .rax).setWidth 32)
          (6 : BitVec 32))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      refine ⟨done.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)),
        (gateByte_ext ext _).trans byte, ?_⟩
      rw [k.get .r12 (by decide)]
      change (s.regValue .rax).setWidth 32 = (s.regValue .r12).setWidth 32 ||| 4 at low
      change (¬ Taken 5 (cap u)) ↔ (s.regValue .r12).setWidth 32 ||| 4 = 6
      rw [← low]
      exact not_jne_iff_zf.trans (cmp_zf al)

/-- A kind whose low half, with bit 2 set, is 6 is REQ or END. -/
theorem kind_req {t : UInt8} {r : BitVec 64} (r12 : r = BitVec.ofNat 64 t.toNat)
    (low : r.setWidth 32 ||| 4 = 6) : t = 2 ∨ t = 6 := by
  rw [r12, ofNat64_setWidth] at low
  have nat := congrArg BitVec.toNat low
  rw [BitVec.toNat_or, BitVec.toNat_ofNat] at nat
  have lt := t.toNat_lt
  have table : ∀ n < 256, n % 2^32 ||| (4 : BitVec 32).toNat = (6 : BitVec 32).toNat →
      n = 2 ∨ n = 6 := by decide +kernel
  rcases table t.toNat lt nat with e | e
  · exact .inl (UInt8.toNat_inj.mp e)
  · exact .inr (UInt8.toNat_inj.mp e)

/-- The REQ/END arm's kind test: on fall-through a REQ or END frame has arrived in state 3. -/
theorem s_e83 : StepFrom 0x400e83 (some .reqJne) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 5 0x1d3) 5 0x400e83 none (some .request) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial)
    (fun nt => by
      obtain ⟨⟨⟨t, r12, _, frame⟩, _⟩, byte, kind⟩ := c
      have req := kind_req r12 (kind.mp nt)
      have arr : Arr t := Arr.of_req req
      obtain ⟨body, ok, fed, mem, len⟩ := frame arr
      exact ⟨t, req, r12, body, ok, fed, mem, len, byte⟩)

/-- A kind register whose low half is `v` holds the kind `v`. -/
theorem kind_of_low {t v : UInt8} {r : BitVec 64} (r12 : r = BitVec.ofNat 64 t.toNat)
    (low : r.setWidth 32 = BitVec.ofNat 32 v.toNat) : t = v := by
  rw [r12, ofNat64_setWidth] at low
  have nat := congrArg BitVec.toNat low
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at nat
  have := t.toNat_lt
  have := v.toNat_lt
  exact UInt8.toNat_inj.mp (by omega)

/-- The ATTEST arm's kind test `cmp $1,%r12d`. -/
theorem s_d28 : StepFrom 0x400d28 (some .attestArm) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400d28 0x400d2c (some .attestJne) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨done, byte⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec ((s.regValue .r12).setWidth 32)
          (1 : BitVec 32))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      refine ⟨done.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)),
        (gateByte_ext ext _).trans byte, ?_⟩
      rw [k.get .r12 (by decide)]
      exact not_jne_iff_zf.trans (cmp_zf al)

/-- The ATTEST arm's kind test: on fall-through an ATTEST frame has arrived in state 0. -/
theorem s_d2c : StepFrom 0x400d2c (some .attestJne) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 5 0x32a) 5 0x400d2c none (some .attest) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial)
    (fun nt => by
      obtain ⟨⟨⟨t, r12, _, frame⟩, _⟩, byte, kind⟩ := c
      have t1 : t = 1 := kind_of_low r12 (kind.mp nt)
      subst t1
      obtain ⟨body, ok, fed, mem, len⟩ := frame Arr.attest
      exact ⟨body, ok, fed, mem, len, byte⟩)

theorem s_fae : StepFrom 0x400fae (some .loadArm) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P2.row400fae 0x400fb2 (some .loadJne) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨done, byte⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec ((s.regValue .r12).setWidth 32)
          (4 : BitVec 32))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      refine ⟨done.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)),
        (gateByte_ext ext _).trans byte, ?_⟩
      rw [k.get .r12 (by decide)]
      exact not_jne_iff_zf.trans (cmp_zf al)

theorem s_fb2 : StepFrom 0x400fb2 (some .loadJne) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 5 0xa4) 5 0x400fb2 none (some .load) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial)
    (fun nt => by
      obtain ⟨⟨⟨t, r12, _, frame⟩, _⟩, byte, kind⟩ := c
      have t4 : t = 4 := kind_of_low r12 (kind.mp nt)
      subst t4
      obtain ⟨body, ok, fed, mem, len⟩ := frame (.inr (.inr (.inl rfl)))
      exact ⟨body, ok, fed, mem, len, byte⟩)

theorem s_d9e : StepFrom 0x400d9e (some .weightsArm) :=
  fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P1.row400d9e 0x400da2 (some .weightsJne) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨done, byte⟩ := c
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec ((s.regValue .r12).setWidth 32)
          (3 : BitVec 32))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      refine ⟨done.move sess ext (k.get .r12 (by decide)) (k.get .r14 (by decide)),
        (gateByte_ext ext _).trans byte, ?_⟩
      rw [k.get .r12 (by decide)]
      exact not_jne_iff_zf.trans (cmp_zf al)

theorem s_da2 : StepFrom 0x400da2 (some .weightsJne) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 5 0x2b4) 5 0x400da2 none (some .weights) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial)
    (fun nt => by
      obtain ⟨⟨⟨t, r12, _, frame⟩, _⟩, byte, kind⟩ := c
      have t3 : t = 3 := kind_of_low r12 (kind.mp nt)
      subst t3
      obtain ⟨body, ok, fed, mem, len⟩ := frame (.inr (.inl rfl))
      exact ⟨body, ok, fed, mem, len, byte⟩)

end ProvableZdr.Gate.Proof.Pid1Entries

import ProvableZdr.Gate.Proof.Sub.SealSite.DocSize
import ProvableZdr.Gate.Proof.Sub.SealSite.FrameFail
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseWake
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Census.Rows.F400980P1

/-! The recorded frames at the READY and DOC writes (`FrameWriteSource`, the `0x400e5f` and
`0x400d88` parts).

After `record_phase` returns PID 1 tests RAX and sets up the write. Row `rdyMain` (anchor: the
`test` at `0x400e4a`) carries the encoded READY frame at 0x5510e1 from the record's return, where
`ReadyRecordAt` (a premise of the READY arm) names it, to `0x400e5f`. Its stay holds no SYSCALL and
the anchor step is PID 1's own, so no PID-1 call completes after the return and the session still
sends that frame. Row `rdyRdx` gives RDX = 0x1d, the frame's size.

The DOC write is the same with the header built in between: `docMain` (anchor: the `test` at
`0x400d4d`) carries RAX, the body at 0x5510e9 and the phase from `DocRecordAt`; `docMagic` and
`docLength` the two header stores, `docSwap` the byte-swapped length in ECX; `docCopy` finds the
`mov ecx,eax` before the `bswap`, after which PID 1's next own step is that `bswap`, which leaves the
row, so the idle edges keep its context; `docSize` gives R15 = RAX + 8. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census Census.Prov

namespace Sub.SealSite
open Sub.Kept Pid1Entries.Phase

/-- Copy of `Sub.SealSite.unwritten` (private, `Header.lean`): an instruction whose census row
writes no memory keeps every PID-1 byte. -/
private theorem unwritten' {pc : BitVec 64} (spec : WriteCensus.WriteSpec pc .none) {h s w i u es}
    (inv : Invariant installed h s w) (on : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a :=
  (spec inv on ip run).1 a (fun write => write)

/-- The anchor step and a row's stay make no PID-1 call that completes. -/
theorem row_quiet (parts : PartsOfInv) {r : Row}
    (off : Coverage.syscallRows.all (fun row =>
      !((r.live ++ r.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s w w0}
    (inv : Invariant installed (h0 ++ e0 :: rest) s w) (inv0 : Invariant installed h0 e0.before w0)
    (sel0 : Control.selected e0.before)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ e0 :: rest, QuietEdge y := by
  have quietRest := stay_nocall parts off inv rfl stay
  intro y mem c call pid
  rcases List.mem_cons.mp mem with eq | m
  · subst eq
    obtain ⟨task, entry, _, found, carries, -⟩ := call_site (parts inv0).machine call pid
    exact (not_carries_of_shown (Control.activeContext sel0.1 sel0.2) found carries).elim
  · exact (quietRest y m c call pid).elim

/-! ## READY -/

/-- PID 1 selected at the READY record's return (`0x400e4a`): the session sends a frame whose
encoding, 0x1d bytes, is at 0x5510e1. Supplied by the READY arm. -/
def ReadyRecordAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s → s.RIP = 0x400e4a →
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧ bytesAt s 0x5510e1 f.encode ∧
      f.encode.size = 0x1d

/-- The `test` after the READY record (anchor) up to `0x400e5f`: the frame bytes. -/
def rdyMain : Row where
  anchors := [.at 0x400e4a]
  live := [⟨0x400e4d, 0x400e5f, []⟩]
  bytes := [(0x5510e1, 0x5510fe)]

/-- `mov edx,0x1d` (anchor) and `mov rsi`: RDX. -/
def rdyRdx : Row where
  anchors := [.at 0x400e5a]
  live := [.at 0x400e5f]
  regs := [.rdx]

set_option maxRecDepth 100000 in
theorem rdyMain_closed : rdyMain.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rdyRdx_closed : rdyRdx.closed = true := by decide +kernel

/-- FrameWriteSource at `0x400e5f`: the record holds the READY frame the session sends, its size
in RDX. -/
theorem ready_write_sending (parts : PartsOfInv) (ready : ReadyRecordAt) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400e5f) :
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧
      bytesAt s 0x5510e1 f.encode ∧ s.regValue .rdx = BitVec.ofNat 64 f.encode.size := by
  have holds := Row.holds_of_parts rdyMain rdyMain_closed (by simp [rdyMain])
    (fun p mem => by
      simp only [rdyMain, List.mem_singleton] at mem
      subst mem
      exact calls_quiet (by decide +kernel) (by decide +kernel))
    (by simp [rdyMain]) inv (parts inv) (parts.past inv)
  have on : ∃ p ∈ rdyMain.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e4d, 0x400e5f, []⟩, by simp [rdyMain],
      by show 0x400e4d ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400e5f; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, dec0, sel0, anch0, -, bytes0, stay0, -⟩ :=
    holds _ (here_capture sel) on
  have ip0 : e0.before.RIP = 0x400e4a := by
    rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [rdyMain, List.mem_singleton] at pm
      subst pm
      exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
    · simp [rdyMain] at pm
  obtain ⟨f, next, phase0, rec0, size⟩ := ready inv0 (parts inv0).machine sel0 ip0
  have inv' : Invariant installed (h0 ++ e0 :: rest) s w := split ▸ inv
  have step0 := (after_edge inv'.reached).1
  rw [dec0] at step0
  have quiet := row_quiet parts (r := rdyMain) (by decide +kernel) inv' inv0 sel0 stay0
  refine ⟨f, next, ?_, ?_, ?_⟩
  · rw [split]
    exact quiet_stretch (e0 :: rest) phase0 quiet
  · refine bytesAt_of_same rec0 (by rw [size]; decide) fun k hk => ?_
    rw [size] at hk
    rw [bytes0 _ ⟨(0x5510e1, 0x5510fe), by simp [rdyMain], by simp, by simp; omega⟩]
    exact unwritten' WriteCensus.W400980P1.write400e4a inv0 sel0 ip0 step0 _
  · have holdsD := Row.holds_of_regs rdyRdx rdyRdx_closed (by simp [rdyRdx]) rfl (by simp [rdyRdx])
      inv (parts inv) (parts.past inv)
    have onD : ∃ p ∈ rdyRdx.live, onSpan h (ThreadContext.capture s) p :=
      ⟨.at 0x400e5f, by simp [rdyRdx],
        by show 0x400e5f ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ 0x400e5f; rw [pc]; decide, List.nil_prefix⟩
    obtain ⟨h1, e1, w1, rest1, i1, split1, inv1, dec1, sel1, anch1, regs1, -, -, -⟩ :=
      holdsD _ (here_capture sel) onD
    have rdx1 : s.regValue .rdx = e1.after.regValue .rdx := regs1 .rdx (by simp [rdyRdx])
    have ip1 : e1.before.RIP = 0x400e5a := by
      rcases anch1 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
      · simp only [rdyRdx, List.mem_singleton] at pm
        subst pm
        exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
      · simp [rdyRdx] at pm
    have reach1 : Reached installed (h1 ++ e1 :: rest1) s := split1 ▸ inv.reached
    have step1 := (after_edge reach1).1
    rw [dec1] at step1
    obtain ⟨eff1, _⟩ := Census.F400980P1.row400e5a.step inv1.endpoint.refined.machine sel1 ip1 step1
    have val1 : e1.after.regValue .rdx = 0x1d := eff1.writes
    rw [rdx1, val1, size]
    decide


/-! ## DOC -/

/-- On a successful DOC return, the session sends the frame whose body is at 0x5510e9
and whose size is in RAX. -/
def DocRecordAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s → s.RIP.toNat = 0x400d4d →
    (s.regValue .rax).msb = false → ∃ f next, (monAt installed h).session.phase = .sending f next ∧ f.kind = 0x81 ∧
      bytesAt s 0x5510e9 f.body ∧ s.regValue .rax = BitVec.ofNat 64 f.body.size

/-- The `test` after the DOC record (anchor) up to `0x400d88`: RAX and the body bytes. -/
def docMain : Row where
  anchors := [.at 0x400d4d]
  live := [⟨0x400d50, 0x400d88, []⟩]
  regs := [.rax]
  bytes := [(0x5510e9, 0x554722)]

/-- The store of magic and kind at `0x400d56` (anchor) up to `0x400d88`. -/
def docMagic : Row where
  anchors := [.at 0x400d56]
  live := [⟨0x400d60, 0x400d88, []⟩]
  bytes := [(0x5510e1, 0x5510e5)]

/-- The store of the body length at `0x400d64` (anchor) up to `0x400d88`. -/
def docLength : Row where
  anchors := [.at 0x400d64]
  live := [⟨0x400d6a, 0x400d88, []⟩]
  regs := [.rax]
  bytes := [(0x5510e5, 0x5510e9)]

/-- `bswap ecx` (anchor) and the length store. -/
def docSwap : Row where
  anchors := [.at 0x400d62]
  live := [.at 0x400d64]
  regs := [.rcx, .rax]

/-- `mov ecx,eax` (anchor) and `bswap ecx`: PID 1's last `mov ecx,eax` before the `bswap`. -/
def docCopy : Row where
  anchors := [.at 0x400d60]
  live := [.at 0x400d62]

/-- `lea r15,[rax+8]` (anchor) up to `0x400d88`. -/
def docSize : Row where
  anchors := [.at 0x400d6a]
  live := [⟨0x400d6e, 0x400d88, []⟩]
  regs := [.r15, .rax]

set_option maxRecDepth 100000 in
theorem docMain_closed : docMain.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem docMagic_closed : docMagic.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem docLength_closed : docLength.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem docSwap_closed : docSwap.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem docCopy_closed : docCopy.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem docSize_closed : docSize.closed = true := by decide +kernel

/-- The last anchor step of a row with the one anchor `.at pc`, with its engine step. -/
theorem since_anchor {r : Row} {pc : Nat} (anchors : r.anchors = [.at pc]) (returns : r.returns = [])
    {h s w} (inv : Invariant installed h s w) {val} (since : r.Since h s val) :
    ∃ h0 e0 w0 rest i0, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      Control.selected e0.before ∧ e0.before.RIP.toNat = pc ∧
      Engine.step P e0.before (.run i0) = .next e0.after e0.events ∧
      (∀ reg ∈ r.regs, val reg = e0.after.regValue reg) ∧
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte e0.after a) ∧
      (∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
        ReleasePC.reached ctx'.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) := by
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, dec0, sel0, anch0, regs0, bytes0, stay0, -⟩ := since
  have ip0 : e0.before.RIP.toNat = pc := by
    rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · rw [anchors, List.mem_singleton] at pm
      subst pm
      exact (rip_of_on pon).1
    · rw [returns] at pm
      simp at pm
  have reach : Reached installed (h0 ++ e0 :: rest) s := split ▸ inv.reached
  have step0 := (after_edge reach).1
  rw [dec0] at step0
  exact ⟨h0, e0, w0, rest, i0, split, inv0, sel0, ip0, step0, regs0, bytes0, stay0⟩

private theorem on_span {h : List Edge} {s : KernelState} {lo hi : Nat} {pc : BitVec 64}
    (ip : s.RIP = pc) (l : lo ≤ pc.toNat) (u : pc.toNat ≤ hi) :
    onSpan h (ThreadContext.capture s) ⟨lo, hi, []⟩ :=
  ⟨by show lo ≤ s.RIP.toNat; rw [ip]; exact l, by show s.RIP.toNat ≤ hi; rw [ip]; exact u,
    List.nil_prefix⟩

/-- Four bytes written by a 32-bit store in gate BSS (a copy of `Receive.stored_word_bytes` at width
32). -/
private theorem stored32 {h u} (m : Control.MachineControl h u) (active : Control.selected u)
    (a : Nat) (word : BitVec 32) (read : memLoad u.external (BitVec.ofNat 64 a) 32 = word)
    (lo : 0x408000 ≤ a) (hi : a + 4 ≤ 0x554728) :
    ∀ j < 4, Control.gateByte u (a + j) = some (storedByte word j) := by
  intro j hj
  have small : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have byte := Receive.weights_bss_word_byte m active (BitVec.ofNat 64 a) word read j (by omega)
    (by rw [small]; omega) (by rw [small]; omega)
  rwa [small] at byte

/-- The stored bytes of a byte-swapped 32-bit length are its big-endian encoding. -/
private theorem be4_encoding (n : Nat) :
    (List.range 4).map (storedByte (bswapSpec (BitVec.ofNat 32 n))) = (Hpke.be 4 n).data.toList := by
  simp only [Standards.SECG.ECC.Encoding.natToOctets, Array.toList_map, Array.toList_range]
  apply List.map_congr_left
  intro i mem
  have hi : i < 4 := List.mem_range.mp mem
  rw [X86Proofs.storedByte_bswapSpec _ hi]
  apply UInt8.toNat_inj.mp
  simp [storedByte, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul, UInt8.toNat_ofNat',
    show 2 ^ 8 = 256 by decide]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> (simp only [Nat.reducePow, Nat.reduceSub]; omega)

/-- Bytes seen one by one at a selected state. -/
private theorem bytesAt_of_seen {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {addr : Nat} {b : ByteArray}
    (seen : ∀ j < b.size, Control.gateByte s (addr + j) = b.data.toList[j]?) : bytesAt s addr b := by
  obtain ⟨ref, _, sid⟩ := m.user active
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
  intro i
  have hi : i.val < b.size := by simp
  rw [seen i.val hi]
  simp

open X86.Helpers X86.UserProcess X86Proofs.Lift in
/-- A DOC write passed the signed return check. PID 1's first instruction after the
return test is the conditional jump, even when other tasks run in between. -/
private theorem doc_return_nonnegative (parts : PartsOfInv) {h s w h0 e0 w0 rest i0}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400d88)
    (split : h = h0 ++ e0 :: rest) (inv0 : Invariant installed h0 e0.before w0)
    (sel0 : Control.selected e0.before) (ip0 : e0.before.RIP = 0x400d4d)
    (run : Engine.step P e0.before (.run i0) = .next e0.after e0.events)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx, Here x.before ctx →
      ReleasePC.reached ctx.RIP.toNat = true →
      ∃ p ∈ docMain.live ++ docMain.anchors, onSpan (h0 ++ e0 :: pre) ctx p) :
    (e0.before.regValue .rax).msb = false := by
  obtain ⟨eff, _⟩ := Census.F400980P1.row400d4d.step inv0.endpoint.refined.machine sel0 ip0 run
  have afterPc : e0.after.RIP = 0x400d50 := eff.rip
  have sf : (StatusFlags.ofRFLAGS e0.after.RFLAGS).SF =
      (e0.before.regValue .rax &&& e0.before.regValue .rax).msb := eff.flags.2.2.2.2.1
  rw [BitVec.and_self] at sf
  have selAfter := Receive.selected_of_tables sel0 (kept_of_effect (d := .rcx) eff rfl).tables
  have shown := Control.activeContext selAfter.1 selAfter.2
  rcases next_own parts inv rest split shown with same | ⟨mid, z, tail, eq, _, selZ, ⟨j, decZ⟩, cap⟩
  · have ctx := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans same)
    have rip : s.RIP = e0.after.RIP := congrArg ThreadContext.RIP ctx
    rw [pc, afterPc] at rip
    contradiction
  · have ipZ : z.before.RIP = 0x400d50 := (congrArg ThreadContext.RIP cap).trans afterPc
    have flags : z.before.RFLAGS = e0.after.RFLAGS := congrArg ThreadContext.RFLAGS cap
    have splitZ : h = (h0 ++ e0 :: mid) ++ z :: tail := by simp [split, eq]
    obtain ⟨_, invZ⟩ := inv_split inv splitZ
    obtain ⟨stepZ, afterZ⟩ := after_edge (splitZ ▸ inv.reached :
      Reached installed ((h0 ++ e0 :: mid) ++ z :: tail) s)
    rw [decZ] at stepZ
    let js := JumpForm.jcc32 8 0xfffffc50
    obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact js invZ.endpoint.refined.machine selZ
      (by rw [ipZ]; decide) (by rw [ipZ]; decide) (by rw [ipZ]; decide +kernel) stepZ
    cases sign : (e0.before.regValue .rax).msb with
    | false => rfl
    | true =>
      have flag : (StatusFlags.ofRFLAGS z.before.RFLAGS).SF = true := by rw [flags, sf, sign]
      change z.after.RIP = (if condHolds 8 _ then js.target z.before.RIP
        else BitVec.add z.before.RIP (BitVec.ofNat 64 js.length)) at dest
      rw [condHolds_8, flag, ite_eq_left rfl, ipZ] at dest
      have bad : z.after.RIP = 0x4009a6 := dest
      rcases afterZ with ⟨_, rfl⟩ | ⟨x, post, rfl, xb⟩
      · rw [bad] at pc
        contradiction
      · have selected : Control.selected z.after := by unfold Control.selected; rw [ext]; exact selZ
        have hx := here_capture (xb ▸ selected : Control.selected x.before)
        have pos : x.before.RIP.toNat = 0x4009a6 := by rw [xb, bad]; rfl
        apply False.elim
        apply not_on_of_all (L := docMain.live ++ docMain.anchors) (pc := 0x4009a6) (by decide)
          (ctx := ThreadContext.capture x.before) (h := h0 ++ e0 :: (mid ++ [z])) pos
        exact stay (mid ++ [z]) x post (by simp [eq]) _ hx
          (by change ReleasePC.reached x.before.RIP.toNat = true; rw [pos]; exact reached_4009a6)

/-- FrameWriteSource at `0x400d88`: the record holds the DOC frame the session sends, its size in
R15. -/
theorem doc_write_sending (parts : PartsOfInv) (doc : DocRecordAt) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400d88) :
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧
      bytesAt s 0x5510e1 f.encode ∧ s.regValue .r15 = BitVec.ofNat 64 f.encode.size := by
  -- the record: body, size and phase, from the `test` at 0x400d4d
  have holdsM := Row.holds_of_parts docMain docMain_closed (by simp [docMain])
    (fun p mem => by
      simp only [docMain, List.mem_singleton] at mem
      subst mem
      exact calls_quiet (by decide +kernel) (by decide +kernel))
    (by simp [docMain]) inv (parts inv) (parts.past inv)
  obtain ⟨h0, e0, w0, rest, i0, split, inv0, sel0, ip0, step0, regs0, bytes0, stay0⟩ :=
    since_anchor (r := docMain) rfl rfl inv
      (holdsM _ (here_capture sel) ⟨_, List.mem_singleton_self _, on_span pc (by decide) (by decide)⟩)
  have ip0' : e0.before.RIP = 0x400d4d := BitVec.eq_of_toNat_eq ip0
  have sign := doc_return_nonnegative parts inv sel pc split inv0 sel0 ip0' step0 stay0
  obtain ⟨f, next, phase0, kind, body0, size0⟩ := doc inv0 (parts inv0).machine sel0 ip0 sign
  have bound := doc_size_of_sending phase0 kind
  have inv' : Invariant installed (h0 ++ e0 :: rest) s w := split ▸ inv
  have quiet := row_quiet parts (r := docMain) (by decide +kernel) inv' inv0 sel0 stay0
  obtain ⟨effT, _⟩ := Census.F400980P1.row400d4d.step inv0.endpoint.refined.machine sel0 ip0' step0
  have kT := kept_of_effect (d := .rcx) effT rfl
  have rax0 : s.regValue .rax = e0.after.regValue .rax := regs0 .rax (by simp [docMain])
  have raxS : s.regValue .rax = BitVec.ofNat 64 f.body.size := by
    rw [rax0, kT.regs .rax (by decide), size0]
  -- R15 = RAX + 8
  have holdsZ := Row.holds_of_regs docSize docSize_closed (by simp [docSize]) rfl (by simp [docSize])
    inv (parts inv) (parts.past inv)
  obtain ⟨_, eZ, _, _, _, _, invZ, selZ, ipZ, stepZ, regsZ, -, -⟩ :=
    since_anchor (r := docSize) rfl rfl inv
      (holdsZ _ (here_capture sel) ⟨_, List.mem_singleton_self _, on_span pc (by decide) (by decide)⟩)
  obtain ⟨effZ, _⟩ := Census.F400980P1.row400d6a.step invZ.endpoint.refined.machine selZ
    (BitVec.eq_of_toNat_eq ipZ) stepZ
  have kZ := kept_of_effect (d := .r15) effZ rfl
  have leaZ : eZ.after.regValue .r15 = eZ.before.regValue .rax + (0x8 : BitVec 8).signExtend 64 :=
    effZ.writes
  have r15Z : s.regValue .r15 = eZ.after.regValue .r15 := regsZ .r15 (by simp [docSize])
  have raxZ : s.regValue .rax = eZ.after.regValue .rax := regsZ .rax (by simp [docSize])
  have r15S : s.regValue .r15 = s.regValue .rax + 8 := by
    rw [r15Z, raxZ, leaZ, kZ.regs .rax (by decide)]
    rfl
  -- the magic and kind, stored at 0x400d56
  have holdsG := Row.holds_of_parts docMagic docMagic_closed (by simp [docMagic])
    (fun p mem => by
      simp only [docMagic, List.mem_singleton] at mem
      subst mem
      exact calls_quiet (by decide +kernel) (by decide +kernel))
    (by simp [docMagic]) inv (parts inv) (parts.past inv)
  obtain ⟨_, eG, _, restG, _, splitG, invG, selG, ipG, stepG, -, bytesG, -⟩ :=
    since_anchor (r := docMagic) rfl rfl inv
      (holdsG _ (here_capture sel) ⟨_, List.mem_singleton_self _, on_span pc (by decide) (by decide)⟩)
  obtain ⟨effG, _⟩ := Census.F400980P1.row400d56.step invG.endpoint.refined.machine selG
    (BitVec.eq_of_toNat_eq ipG) stepG
  have kG := kept_of_effect (d := .rcx) effG rfl
  have storedG : memLoad eG.after.external
      ((0x400d56 + 10) + (Img.place_f_400980.rel32 Img.Fn.f_400980.code 29).signExtend 64) 32 =
      0x8131475a := effG.writes
  rw [show ((0x400d56 : BitVec 64) + 10) +
      (Img.place_f_400980.rel32 Img.Fn.f_400980.code 29).signExtend 64 = BitVec.ofNat 64 0x5510e1
      by decide +kernel] at storedG
  obtain ⟨_, mG⟩ := machine_after (splitG ▸ inv : Invariant installed (_ ++ eG :: restG) s w)
  have magic := stored32 mG (Receive.selected_of_tables selG kG.tables) 0x5510e1 _ storedG
    (by decide) (by decide)
  -- the length, stored at 0x400d64 from ECX
  have holdsL := Row.holds_of_parts docLength docLength_closed (by simp [docLength])
    (fun p mem => by
      simp only [docLength, List.mem_singleton] at mem
      subst mem
      exact calls_quiet (by decide +kernel) (by decide +kernel))
    (by simp [docLength]) inv (parts inv) (parts.past inv)
  obtain ⟨_, eL, _, restL, _, splitL, invL, selL, ipL, stepL, regsL, bytesL, -⟩ :=
    since_anchor (r := docLength) rfl rfl inv
      (holdsL _ (here_capture sel) ⟨_, List.mem_singleton_self _, on_span pc (by decide) (by decide)⟩)
  have ipL' : eL.before.RIP = 0x400d64 := BitVec.eq_of_toNat_eq ipL
  obtain ⟨effL, _⟩ := Census.F400980P1.row400d64.step invL.endpoint.refined.machine selL ipL' stepL
  have kL := kept_of_effect (d := .rdx) effL rfl
  have storedL : memLoad eL.after.external
      ((0x400d64 + 6) + (Img.place_f_400980.rel32 Img.Fn.f_400980.code 30).signExtend 64) 32 =
      (eL.before.regValue .rcx).setWidth 32 := effL.writes
  rw [show ((0x400d64 : BitVec 64) + 6) +
      (Img.place_f_400980.rel32 Img.Fn.f_400980.code 30).signExtend 64 = BitVec.ofNat 64 0x5510e5
      by decide +kernel] at storedL
  obtain ⟨_, mL⟩ := machine_after (splitL ▸ inv : Invariant installed (_ ++ eL :: restL) s w)
  have raxL0 : s.regValue .rax = eL.after.regValue .rax := regsL .rax (by simp [docLength])
  -- ECX at the store: the byte-swapped low half of RAX
  have holdsW := Row.holds_of_regs docSwap docSwap_closed (by simp [docSwap]) rfl (by simp [docSwap])
    invL (parts invL) (parts.past invL)
  obtain ⟨hW, eW, _, _, _, _, invW, selW, ipW, stepW, regsW, -, -⟩ :=
    since_anchor (r := docSwap) rfl rfl invL
      (holdsW _ (here_capture selL) ⟨_, List.mem_singleton_self _, on_span ipL' (by decide) (by decide)⟩)
  have ipW' : eW.before.RIP = 0x400d62 := BitVec.eq_of_toNat_eq ipW
  obtain ⟨effW, _⟩ := Census.F400980P1.row400d62.step invW.endpoint.refined.machine selW ipW' stepW
  have kW := kept_of_effect (d := .rcx) effW rfl
  have swapW : eW.after.regValue .rcx =
      (bswapSpec ((eW.before.regValue .rcx).setWidth 32)).setWidth 64 := effW.writes
  have rcxL : eL.before.regValue .rcx = eW.after.regValue .rcx := regsW .rcx (by simp [docSwap])
  have raxL : eL.before.regValue .rax = eW.after.regValue .rax := regsW .rax (by simp [docSwap])
  -- the `mov ecx,eax` before the `bswap`; PID 1's next own step is that `bswap`
  have holdsC := Row.holds_of_regs docCopy docCopy_closed (by simp [docCopy]) rfl (by simp [docCopy])
    invW (parts invW) (parts.past invW)
  obtain ⟨hC, eC, _, restC, _, splitC, invC, selC, ipC, stepC, -, -, stayC⟩ :=
    since_anchor (r := docCopy) rfl rfl invW
      (holdsC _ (here_capture selW) ⟨_, List.mem_singleton_self _, on_span ipW' (by decide) (by decide)⟩)
  obtain ⟨effC, _⟩ := Census.F400980P1.row400d60.step invC.endpoint.refined.machine selC
    (BitVec.eq_of_toNat_eq ipC) stepC
  have kC := kept_of_effect (d := .rcx) effC rfl
  have copyC : eC.after.regValue .rcx = ((eC.before.regValue .rax).setWidth 32).setWidth 64 :=
    effC.writes
  have ripC : eC.after.RIP = 0x400d62 := effC.rip
  have selCA := Receive.selected_of_tables selC kC.tables
  have shownC : Control.scrubContext eC.after = some (ThreadContext.capture eC.after) :=
    Control.activeContext selCA.1 selCA.2
  have capW : ThreadContext.capture eW.before = ThreadContext.capture eC.after := by
    rcases Sub.SealSite.next_own parts invW restC splitC shownC with
      left | ⟨mid, z, tail, eq, _, selZ, ⟨j, decZ⟩, capZ⟩
    · exact Option.some.inj ((Control.activeContext selW.1 selW.2).symm.trans left)
    · exfalso
      have ipZ : z.before.RIP = 0x400d62 := by
        have r := congrArg ThreadContext.RIP capZ
        change z.before.RIP = eC.after.RIP at r
        rw [r, ripC]
      have splitZ : hW = (hC ++ eC :: mid) ++ z :: tail := by simp [splitC, eq]
      obtain ⟨_, invZ'⟩ := inv_split invW splitZ
      have reachZ : Reached installed ((hC ++ eC :: mid) ++ z :: tail) eW.before :=
        splitZ ▸ invW.reached
      obtain ⟨stepZ', afterZ⟩ := after_edge reachZ
      rw [decZ] at stepZ'
      obtain ⟨effS, _⟩ := Census.F400980P1.row400d62.step invZ'.endpoint.refined.machine selZ ipZ stepZ'
      have kS := kept_of_effect (d := .rcx) effS rfl
      have ripS : z.after.RIP = 0x400d64 := effS.rip
      rcases afterZ with ⟨_, eqS⟩ | ⟨x, post, rfl, xb⟩
      · rw [← eqS, ipW'] at ripS
        exact absurd ripS (by decide)
      · have selX : Control.selected x.before := xb ▸ Receive.selected_of_tables selZ kS.tables
        obtain ⟨p, mem, onp⟩ := stayC (mid ++ [z]) x post (by simp [eq]) _ (here_capture selX)
          (by show ReleasePC.reached x.before.RIP.toNat = true; rw [xb, ripS]; decide +kernel)
        exact not_on_of_all (L := docCopy.live ++ docCopy.anchors) (pc := 0x400d64) (by decide)
          (by show x.before.RIP.toNat = _; rw [xb, ripS]; rfl) ⟨p, mem, onp⟩
  have rcxW : eW.before.regValue .rcx = eC.after.regValue .rcx :=
    congrArg (fun c => c.get .rcx) capW
  have raxW : eW.before.regValue .rax = eC.after.regValue .rax :=
    congrArg (fun c => c.get .rax) capW
  -- RAX is the same all along
  have raxC : eC.before.regValue .rax = s.regValue .rax := by
    rw [raxL0, kL.regs .rax (by decide), raxL, kW.regs .rax (by decide), raxW,
      kC.regs .rax (by decide)]
  have word : (eL.before.regValue .rcx).setWidth 32 = bswapSpec (BitVec.ofNat 32 f.body.size) := by
    rw [rcxL, swapW, rcxW, copyC, raxC, raxS]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [word] at storedL
  have length := stored32 mL (Receive.selected_of_tables selL kL.tables) 0x5510e5 _ storedL
    (by decide) (by decide)
  -- the frame
  have m := inv.endpoint.refined.machine
  have zg : "ZG1".utf8ByteSize = 3 := by decide
  refine ⟨f, next, ?_, ?_, ?_⟩
  · rw [split]
    exact quiet_stretch (e0 :: rest) phase0 quiet
  · have encode : f.encode = ("ZG1".toUTF8.push 0x81 ++ Hpke.be 4 f.body.size) ++ f.body := by
      rw [← kind]
      rfl
    rw [encode]
    refine Receive.bytesAt_append (Receive.bytesAt_append ?_ ?_) ?_
    · apply bytesAt_of_seen m sel
      intro j hj
      have hj4 : j < 4 := by simpa [zg] using hj
      rw [bytesG _ ⟨(0x5510e1, 0x5510e5), by simp [docMagic], by simp, by simp; omega⟩, magic j hj4]
      have tbl : ∀ j < 4, some (storedByte (0x8131475a : BitVec 32) j) =
          ("ZG1".toUTF8.push 0x81).data.toList[j]? := by decide
      exact tbl j hj4
    · apply bytesAt_of_seen m sel
      intro j hj
      have hj4 : j < 4 := by simpa [be_size] using hj
      have addr : 0x5510e1 + ("ZG1".toUTF8.push 0x81).size + j = 0x5510e5 + j := by
        simp [zg]
      rw [addr, bytesL _ ⟨(0x5510e5, 0x5510e9), by simp [docLength], by simp, by simp; omega⟩,
        length j hj4, ← be4_encoding]
      simp [hj4]
    · obtain ⟨ref0, _, sid0⟩ := inv0.endpoint.refined.machine.user sel0
      obtain ⟨_, _, _, sp0, _, vm0, _⟩ := inv0.endpoint.refined.machine.images.source
      apply bytesAt_of_seen m sel
      intro j hj
      have addr : 0x5510e1 + ("ZG1".toUTF8.push 0x81 ++ Hpke.be 4 f.body.size).size + j =
          0x5510e9 + j := by
        simp [be_size, zg]
      rw [addr, bytes0 _ ⟨(0x5510e9, 0x554722), by simp [docMain], by simp, by simp; omega⟩,
        unwritten' WriteCensus.W400980P1.write400d4d inv0 sel0 ip0' step0 _,
        Receive.observed_bytes_of_bytesAt (Option.get_mem ref0.present) (sid0 ▸ vm0) body0
          ⟨j, by simpa using hj⟩]
      simp
  · rw [r15S, raxS, encoded_size]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
    omega

end Sub.SealSite
end ProvableZdr.Gate.Proof

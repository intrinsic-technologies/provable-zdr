import ProvableZdr.Gate.Proof.Sub.SealSite.FrameReply

/-! The FAIL frame at the FAIL writes (`FrameWriteSource`, the `0x401074` and `0x401163` parts).

Each FAIL header is a protected straight-line block: `mov eax,0x8431475a`, the store of RAX at
0x5510e1, the load of the descriptor into RDI, `mov edx,8`, `mov rsi,0x5510e1`. At its last
`mov` (rows `f1Bytes`, `f1Rax`, `f1Rdx` and their FAIL2 copies):

* the eight bytes at 0x5510e1 are those the store left, RAX of `mov eax`, the encoded FAIL frame;
* RDX is 8, the frame's size;
* since the block's entry PID 1 stayed visible (`visible_history`), so no PID-1 call completed and
  the session still sends what it sent at the entry: FAIL (`FailEntrySending`, a premise of the
  tracks that own the jumps to the entries). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Machine X86.UserProcess X86Proofs
  X86Proofs.Lift CallSetup Census Census.Prov CryptoBridge

namespace Sub.SealSite
open Sub.Kept Pid1Entries.Phase

/-- PID 1 selected at a FAIL header's entry: the session sends FAIL. Suppliers: the read site and the
request arm (jumps to `0x40105c`), the weights arm and `LoadFailReady` (jumps to `0x40114b`). -/
def FailEntrySending : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s →
    s.RIP.toNat ∈ [0x40105c, 0x40114b] → ∃ next, (monAt installed h).session.phase = .sending fail next

/-! ## Protected blocks -/

/-- At a position of a protected block, PID 1's last run of the block's first instruction, and no
PID-1 call completes after it: PID 1 stayed visible. -/
theorem path_quiet (parts : PartsOfInv) {p : InstructionPath} (safe : NoExceptionalIncoming p)
    (away : ∀ j < p.steps, p.pc (j+1) ≠ 0x400000) {k : Nat} (bound : k ≤ p.steps) (pos : 0 < k)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = p.pc k) :
    ∃ pre x rest c, h = pre ++ x :: rest ∧ Invariant installed pre x.before c ∧
      Control.selected x.before ∧ x.before.RIP = p.pc 0 ∧ ∀ y ∈ x :: rest, QuietEdge y := by
  have here : parentAt s (p.pc k) := ⟨_, Control.activeContext sel.1 sel.2, ip⟩
  obtain ⟨pre, tail, hist, pcs, visible⟩ := safe.visible_history inv away bound here
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons] at pcs
  obtain ⟨before, x, rest, split, _, record, _⟩ := List.filterMap_eq_cons_iff.mp pcs
  have full : h = (pre ++ before) ++ x :: rest := by simp [hist, split]
  obtain ⟨c, invX⟩ := inv_split inv full
  obtain ⟨i, _, selX, ipX⟩ := parentInstruction_source record
  refine ⟨pre ++ before, x, rest, c, full, invX, selX, ipX, ?_⟩
  intro y mem cl call pid
  have memT : y ∈ tail := by rw [split]; exact List.mem_append_right _ mem
  obtain ⟨q, ctx, shown, _⟩ := visible y memT
  have memH : y ∈ h := by rw [hist]; exact List.mem_append_right _ memT
  obtain ⟨left, right, part⟩ := List.append_of_mem memH
  obtain ⟨_, invY⟩ := inv_split inv part
  obtain ⟨task, entry, _, found, carries, -⟩ := call_site (parts invY).machine call pid
  exact (not_carries_of_shown shown found carries).elim

/-- The FAIL frame from the stored word. -/
private theorem fail_bytes {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (first : ∀ j < 8, Control.gateByte s (0x5510e1 + j) = some (storedByte (0x8431475a : BitVec 64) j)) :
    bytesAt s 0x5510e1 fail.encode := by
  let wordBytes (x : BitVec 64) := octets ((List.range 8).map (storedByte x))
  obtain ⟨ref, _, sid⟩ := m.user active
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have h1 : bytesAt s 0x5510e1 (wordBytes 0x8431475a) := by
    apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
    intro i
    have hi : i.val < 8 := by simpa [wordBytes, octets] using i.isLt
    change Control.gateByte s (0x5510e1 + i.val) =
      some (((List.range 8).map (storedByte (0x8431475a : BitVec 64)))[i.val]'(by simpa using hi))
    rw [List.getElem_map, List.getElem_range]
    exact first i.val hi
  have encoded : wordBytes 0x8431475a = fail.encode := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    decide +kernel
  exact encoded ▸ h1

/-- The engine state after an edge of the history. -/
theorem machine_after {h0 rest : List Edge} {e0 : Edge} {s w}
    (inv : Invariant installed (h0 ++ e0 :: rest) s w) : ∃ hist, Control.MachineControl hist e0.after := by
  rcases (after_edge inv.reached).2 with ⟨_, eq⟩ | ⟨x, post, eq, xb⟩
  · exact ⟨_, eq ▸ inv.endpoint.refined.machine⟩
  · subst eq
    obtain ⟨_, invX⟩ := inv_split inv (show h0 ++ e0 :: x :: post = (h0 ++ [e0]) ++ x :: post by simp)
    exact ⟨_, xb ▸ invX.endpoint.refined.machine⟩

/-! ## The first FAIL header -/

/-- 0x40105c … 0x401074. -/
def fail1Path : InstructionPath :=
  ⟨fun i => ([0x40105c, 0x401061, 0x401068, 0x40106f, 0x401074] : List (BitVec 64))[i]?.getD 0, 4⟩

theorem fail1_incoming (coverage : GateTransferCoverage) : NoExceptionalIncoming fail1Path :=
  NoExceptionalIncoming.of_transfers (p := fail1Path) (by unfold ProtectedInterior; decide +kernel)
    (by decide +kernel) coverage

theorem fail1_away : ∀ j < fail1Path.steps, fail1Path.pc (j+1) ≠ 0x400000 := by
  intro j bound
  have test : ∀ k : Fin 4, fail1Path.pc (k.val+1) ≠ 0x400000 := by decide +kernel
  exact test ⟨j, bound⟩

/-- The store at 0x401061 (anchor) up to `0x401074`: the bytes at 0x5510e1. -/
def f1Bytes : Row where
  anchors := [.at 0x401061]
  live := [⟨0x401068, 0x401074, []⟩]
  bytes := [(0x5510e1, 0x5510e9)]

/-- `mov eax,0x8431475a` (anchor) and the store: RAX. -/
def f1Rax : Row where
  anchors := [.at 0x40105c]
  live := [.at 0x401061]
  regs := [.rax]

/-- `mov edx,8` (anchor) and `mov rsi`: RDX. -/
def f1Rdx : Row where
  anchors := [.at 0x40106f]
  live := [.at 0x401074]
  regs := [.rdx]

set_option maxRecDepth 100000 in
theorem f1Bytes_closed : f1Bytes.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem f1Rax_closed : f1Rax.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem f1Rdx_closed : f1Rdx.closed = true := by decide +kernel

/-- At `0x401074`: the FAIL frame at 0x5510e1, its size in RDX. -/
theorem fail1_frame (parts : PartsOfInv) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401074) :
    bytesAt s 0x5510e1 fail.encode ∧ s.regValue .rdx = BitVec.ofNat 64 fail.encode.size := by
  constructor
  · -- the bytes the store at 0x401061 left
    have holds := Row.holds_of_parts f1Bytes f1Bytes_closed (by simp [f1Bytes])
      (fun p mem => by
        simp only [f1Bytes, List.mem_singleton] at mem
        subst mem
        exact calls_quiet (by decide +kernel) (by decide +kernel))
      (by simp [f1Bytes]) inv (parts inv) (parts.past inv)
    have on : ∃ p ∈ f1Bytes.live, onSpan h (ThreadContext.capture s) p :=
      ⟨⟨0x401068, 0x401074, []⟩, by simp [f1Bytes],
        by show 0x401068 ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ 0x401074; rw [pc]; decide, List.nil_prefix⟩
    obtain ⟨h0, e0, w0, rest, i0, split, inv0, dec0, sel0, anch0, -, bytes0, -, -⟩ :=
      holds _ (here_capture sel) on
    have ip0 : e0.before.RIP = 0x401061 := by
      rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
      · simp only [f1Bytes, List.mem_singleton] at pm
        subst pm
        exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
      · simp [f1Bytes] at pm
    have inv' : Invariant installed (h0 ++ e0 :: rest) s w := split ▸ inv
    have step0 := (after_edge inv'.reached).1
    rw [dec0] at step0
    obtain ⟨eff, _⟩ := Census.F400980P2.row401061.step inv0.endpoint.refined.machine sel0 ip0 step0
    have k := kept_of_effect (d := .rcx) eff rfl
    have selA := Receive.selected_of_tables sel0 k.tables
    obtain ⟨_, mA⟩ := machine_after inv'
    have stored : memLoad e0.after.external
        ((0x401061 + 7) + (Img.place_f_400980.rel32 Img.Fn.f_400980.code 51).signExtend 64) 64 =
        e0.before.regValue .rax := eff.writes
    rw [show ((0x401061 : BitVec 64) + 7) +
        (Img.place_f_400980.rel32 Img.Fn.f_400980.code 51).signExtend 64 = BitVec.ofNat 64 0x5510e1
        by decide +kernel] at stored
    -- RAX at the store: `mov eax,0x8431475a`
    have holdsR := Row.holds_of_regs f1Rax f1Rax_closed (by simp [f1Rax]) rfl (by simp [f1Rax])
      inv0 (parts inv0) (parts.past inv0)
    have onR : ∃ p ∈ f1Rax.live, onSpan h0 (ThreadContext.capture e0.before) p :=
      ⟨.at 0x401061, by simp [f1Rax],
        by show 0x401061 ≤ e0.before.RIP.toNat; rw [ip0]; decide,
        by show e0.before.RIP.toNat ≤ 0x401061; rw [ip0]; decide, List.nil_prefix⟩
    obtain ⟨h1, e1, w1, rest1, i1, split1, inv1, dec1, sel1, anch1, regs1, -, -, -⟩ :=
      holdsR _ (here_capture sel0) onR
    have rax1 : e0.before.regValue .rax = e1.after.regValue .rax := regs1 .rax (by simp [f1Rax])
    have ip1 : e1.before.RIP = 0x40105c := by
      rcases anch1 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
      · simp only [f1Rax, List.mem_singleton] at pm
        subst pm
        exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
      · simp [f1Rax] at pm
    have reach1 : Reached installed (h1 ++ e1 :: rest1) e0.before := split1 ▸ inv0.reached
    have step1 := (after_edge reach1).1
    rw [dec1] at step1
    obtain ⟨eff1, _⟩ := Census.F400980P2.row40105c.step inv1.endpoint.refined.machine sel1 ip1 step1
    have val1 : e1.after.regValue .rax = 0x8431475a := eff1.writes
    rw [rax1, val1] at stored
    have bytesA := Receive.stored_word_bytes mA selA 0x5510e1 _ stored (by decide) (by decide)
    apply fail_bytes inv.endpoint.refined.machine sel
    intro j hj
    rw [bytes0 (0x5510e1 + j) ⟨(0x5510e1, 0x5510e9), by simp [f1Bytes], by simp, by simp; omega⟩]
    exact bytesA j hj
  · -- RDX: `mov edx,8`
    have holdsD := Row.holds_of_regs f1Rdx f1Rdx_closed (by simp [f1Rdx]) rfl (by simp [f1Rdx])
      inv (parts inv) (parts.past inv)
    have onD : ∃ p ∈ f1Rdx.live, onSpan h (ThreadContext.capture s) p :=
      ⟨.at 0x401074, by simp [f1Rdx],
        by show 0x401074 ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ 0x401074; rw [pc]; decide, List.nil_prefix⟩
    obtain ⟨h1, e1, w1, rest1, i1, split1, inv1, dec1, sel1, anch1, regs1, -, -, -⟩ :=
      holdsD _ (here_capture sel) onD
    have rdx1 : s.regValue .rdx = e1.after.regValue .rdx := regs1 .rdx (by simp [f1Rdx])
    have ip1 : e1.before.RIP = 0x40106f := by
      rcases anch1 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
      · simp only [f1Rdx, List.mem_singleton] at pm
        subst pm
        exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
      · simp [f1Rdx] at pm
    have reach1 : Reached installed (h1 ++ e1 :: rest1) s := split1 ▸ inv.reached
    have step1 := (after_edge reach1).1
    rw [dec1] at step1
    obtain ⟨eff1, _⟩ := Census.F400980P2.row40106f.step inv1.endpoint.refined.machine sel1 ip1 step1
    have val1 : e1.after.regValue .rdx = 8 := eff1.writes
    rw [rdx1, val1]
    decide +kernel

/-- At `0x401074`: the session sends FAIL. -/
theorem fail1_sending (parts : PartsOfInv) (coverage : GateTransferCoverage) (entry : FailEntrySending) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401074) :
    ∃ next, (monAt installed h).session.phase = .sending fail next := by
  obtain ⟨pre, x, rest, c, split, invX, selX, ipX, quiet⟩ :=
    path_quiet parts (fail1_incoming coverage) fail1_away (k := 4) (by decide) (by decide) inv sel
      (by rw [pc]; rfl)
  obtain ⟨next, phase⟩ := entry invX (parts invX).machine selX (by rw [ipX]; decide +kernel)
  refine ⟨next, ?_⟩
  rw [split]
  exact quiet_stretch (x :: rest) phase quiet

/-! ## The second FAIL header -/

/-- 0x40114b … 0x401163. -/
def fail2Path : InstructionPath :=
  ⟨fun i => ([0x40114b, 0x401150, 0x401157, 0x40115e, 0x401163] : List (BitVec 64))[i]?.getD 0, 4⟩

theorem fail2_incoming (coverage : GateTransferCoverage) : NoExceptionalIncoming fail2Path :=
  NoExceptionalIncoming.of_transfers (p := fail2Path) (by unfold ProtectedInterior; decide +kernel)
    (by decide +kernel) coverage

theorem fail2_away : ∀ j < fail2Path.steps, fail2Path.pc (j+1) ≠ 0x400000 := by
  intro j bound
  have test : ∀ k : Fin 4, fail2Path.pc (k.val+1) ≠ 0x400000 := by decide +kernel
  exact test ⟨j, bound⟩

/-- The store at 0x401150 (anchor) up to `0x401163`: the bytes at 0x5510e1. -/
def f2Bytes : Row where
  anchors := [.at 0x401150]
  live := [⟨0x401157, 0x401163, []⟩]
  bytes := [(0x5510e1, 0x5510e9)]

/-- `mov eax,0x8431475a` (anchor) and the store: RAX. -/
def f2Rax : Row where
  anchors := [.at 0x40114b]
  live := [.at 0x401150]
  regs := [.rax]

/-- `mov edx,8` (anchor) and `mov rsi`: RDX. -/
def f2Rdx : Row where
  anchors := [.at 0x40115e]
  live := [.at 0x401163]
  regs := [.rdx]

set_option maxRecDepth 100000 in
theorem f2Bytes_closed : f2Bytes.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem f2Rax_closed : f2Rax.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem f2Rdx_closed : f2Rdx.closed = true := by decide +kernel

/-- At `0x401163`: the FAIL frame at 0x5510e1, its size in RDX. -/
theorem fail2_frame (parts : PartsOfInv) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401163) :
    bytesAt s 0x5510e1 fail.encode ∧ s.regValue .rdx = BitVec.ofNat 64 fail.encode.size := by
  constructor
  · -- the bytes the store at 0x401150 left
    have holds := Row.holds_of_parts f2Bytes f2Bytes_closed (by simp [f2Bytes])
      (fun p mem => by
        simp only [f2Bytes, List.mem_singleton] at mem
        subst mem
        exact calls_quiet (by decide +kernel) (by decide +kernel))
      (by simp [f2Bytes]) inv (parts inv) (parts.past inv)
    have on : ∃ p ∈ f2Bytes.live, onSpan h (ThreadContext.capture s) p :=
      ⟨⟨0x401157, 0x401163, []⟩, by simp [f2Bytes],
        by show 0x401157 ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ 0x401163; rw [pc]; decide, List.nil_prefix⟩
    obtain ⟨h0, e0, w0, rest, i0, split, inv0, dec0, sel0, anch0, -, bytes0, -, -⟩ :=
      holds _ (here_capture sel) on
    have ip0 : e0.before.RIP = 0x401150 := by
      rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
      · simp only [f2Bytes, List.mem_singleton] at pm
        subst pm
        exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
      · simp [f2Bytes] at pm
    have inv' : Invariant installed (h0 ++ e0 :: rest) s w := split ▸ inv
    have step0 := (after_edge inv'.reached).1
    rw [dec0] at step0
    obtain ⟨eff, _⟩ := Census.F400980P2.row401150.step inv0.endpoint.refined.machine sel0 ip0 step0
    have k := kept_of_effect (d := .rcx) eff rfl
    have selA := Receive.selected_of_tables sel0 k.tables
    obtain ⟨_, mA⟩ := machine_after inv'
    have stored : memLoad e0.after.external
        ((0x401150 + 7) + (Img.place_f_400980.rel32 Img.Fn.f_400980.code 55).signExtend 64) 64 =
        e0.before.regValue .rax := eff.writes
    rw [show ((0x401150 : BitVec 64) + 7) +
        (Img.place_f_400980.rel32 Img.Fn.f_400980.code 55).signExtend 64 = BitVec.ofNat 64 0x5510e1
        by decide +kernel] at stored
    -- RAX at the store: `mov eax,0x8431475a`
    have holdsR := Row.holds_of_regs f2Rax f2Rax_closed (by simp [f2Rax]) rfl (by simp [f2Rax])
      inv0 (parts inv0) (parts.past inv0)
    have onR : ∃ p ∈ f2Rax.live, onSpan h0 (ThreadContext.capture e0.before) p :=
      ⟨.at 0x401150, by simp [f2Rax],
        by show 0x401150 ≤ e0.before.RIP.toNat; rw [ip0]; decide,
        by show e0.before.RIP.toNat ≤ 0x401150; rw [ip0]; decide, List.nil_prefix⟩
    obtain ⟨h1, e1, w1, rest1, i1, split1, inv1, dec1, sel1, anch1, regs1, -, -, -⟩ :=
      holdsR _ (here_capture sel0) onR
    have rax1 : e0.before.regValue .rax = e1.after.regValue .rax := regs1 .rax (by simp [f2Rax])
    have ip1 : e1.before.RIP = 0x40114b := by
      rcases anch1 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
      · simp only [f2Rax, List.mem_singleton] at pm
        subst pm
        exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
      · simp [f2Rax] at pm
    have reach1 : Reached installed (h1 ++ e1 :: rest1) e0.before := split1 ▸ inv0.reached
    have step1 := (after_edge reach1).1
    rw [dec1] at step1
    obtain ⟨eff1, _⟩ := Census.F400980P2.row40114b.step inv1.endpoint.refined.machine sel1 ip1 step1
    have val1 : e1.after.regValue .rax = 0x8431475a := eff1.writes
    rw [rax1, val1] at stored
    have bytesA := Receive.stored_word_bytes mA selA 0x5510e1 _ stored (by decide) (by decide)
    apply fail_bytes inv.endpoint.refined.machine sel
    intro j hj
    rw [bytes0 (0x5510e1 + j) ⟨(0x5510e1, 0x5510e9), by simp [f2Bytes], by simp, by simp; omega⟩]
    exact bytesA j hj
  · -- RDX: `mov edx,8`
    have holdsD := Row.holds_of_regs f2Rdx f2Rdx_closed (by simp [f2Rdx]) rfl (by simp [f2Rdx])
      inv (parts inv) (parts.past inv)
    have onD : ∃ p ∈ f2Rdx.live, onSpan h (ThreadContext.capture s) p :=
      ⟨.at 0x401163, by simp [f2Rdx],
        by show 0x401163 ≤ s.RIP.toNat; rw [pc]; decide,
        by show s.RIP.toNat ≤ 0x401163; rw [pc]; decide, List.nil_prefix⟩
    obtain ⟨h1, e1, w1, rest1, i1, split1, inv1, dec1, sel1, anch1, regs1, -, -, -⟩ :=
      holdsD _ (here_capture sel) onD
    have rdx1 : s.regValue .rdx = e1.after.regValue .rdx := regs1 .rdx (by simp [f2Rdx])
    have ip1 : e1.before.RIP = 0x40115e := by
      rcases anch1 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
      · simp only [f2Rdx, List.mem_singleton] at pm
        subst pm
        exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
      · simp [f2Rdx] at pm
    have reach1 : Reached installed (h1 ++ e1 :: rest1) s := split1 ▸ inv.reached
    have step1 := (after_edge reach1).1
    rw [dec1] at step1
    obtain ⟨eff1, _⟩ := Census.F400980P2.row40115e.step inv1.endpoint.refined.machine sel1 ip1 step1
    have val1 : e1.after.regValue .rdx = 8 := eff1.writes
    rw [rdx1, val1]
    decide +kernel

/-- At `0x401163`: the session sends FAIL. -/
theorem fail2_sending (parts : PartsOfInv) (coverage : GateTransferCoverage) (entry : FailEntrySending) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401163) :
    ∃ next, (monAt installed h).session.phase = .sending fail next := by
  obtain ⟨pre, x, rest, c, split, invX, selX, ipX, quiet⟩ :=
    path_quiet parts (fail2_incoming coverage) fail2_away (k := 4) (by decide) (by decide) inv sel
      (by rw [pc]; rfl)
  obtain ⟨next, phase⟩ := entry invX (parts invX).machine selX (by rw [ipX]; decide +kernel)
  refine ⟨next, ?_⟩
  rw [split]
  exact quiet_stretch (x :: rest) phase quiet

/-! ## Both FAIL writes -/

/-- FrameWriteSource at `0x401074` and `0x401163`: the record holds the FAIL frame the session
sends, its size in RDX. -/
theorem fail_write_sending (parts : PartsOfInv) (coverage : GateTransferCoverage)
    (entry : FailEntrySending) {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat ∈ [0x401074, 0x401163]) :
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧
      bytesAt s 0x5510e1 f.encode ∧ s.regValue .rdx = BitVec.ofNat 64 f.encode.size := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with pc | pc
  · have ip : s.RIP = 0x401074 := BitVec.eq_of_toNat_eq pc
    obtain ⟨next, phase⟩ := fail1_sending parts coverage entry inv sel ip
    exact ⟨fail, next, phase, fail1_frame parts inv sel ip⟩
  · have ip : s.RIP = 0x401163 := BitVec.eq_of_toNat_eq pc
    obtain ⟨next, phase⟩ := fail2_sending parts coverage entry inv sel ip
    exact ⟨fail, next, phase, fail2_frame parts inv sel ip⟩

end Sub.SealSite
end ProvableZdr.Gate.Proof

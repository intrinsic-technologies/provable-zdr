import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepPipes

/-! # Request-prep forward simulation, Part 2 (`format1` and `format2`: `0x402c68..0x403367`)

Tracks PID 1 from `0x402c68` (`r12 = 0x447bb0`, `r13 = 0`, `PipesState h 3 id0`,
`Pipe0Slot s id0 fd0`) through the two request-formatting loops (`0x402c68..0x402d1b` and
`0x4032c7..0x403367`).

Every memory write targets `[0x447bb0, 0x447fae)` (strictly below `0x451084`), preserving
`Pipe0Slot s id0 fd0`. Panic branches exit to `0x405df7` or `0x405e01` (outside `prepPCs`).
The normal path reaches `0x403370` with `1 ≤ (u.regValue .r13).toNat ≤ 0x3fe` and
`u.regValue .rbp = BitVec.ofNat 64 fd0`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CryptoBridge CallSetup

/-! ## `FormatStage` (`format1` and `format2`) -/

def format1PCs : List (BitVec 64) :=
  [0x402c68, 0x402c6f, 0x402c71, 0x402c75, 0x402c78, 0x402c7d, 0x402c82, 0x402c87, 0x402c8a,
   0x402c8d, 0x402c93, 0x402c96, 0x402c9d, 0x402ca1, 0x402ca8, 0x402caa, 0x402caf, 0x402cb0,
   0x402cb7, 0x402cbd, 0x402cc1, 0x402cc5, 0x402cc8, 0x402ccc, 0x402cd0, 0x402cd3, 0x402cd7,
   0x402cdf, 0x402ce2, 0x402ce5, 0x402ceb, 0x402cef, 0x402cf2, 0x402cf6, 0x402cfa, 0x402cfd,
   0x402d01, 0x402d09, 0x402d0d, 0x402d10, 0x402d13, 0x402d15, 0x402d18, 0x402d1b]

def format2PCs : List (BitVec 64) :=
  [0x4032c7, 0x4032cb, 0x4032d2, 0x4032d8, 0x4032e1, 0x4032e4, 0x4032eb, 0x4032ed, 0x4032f1,
   0x4032f4, 0x4032fa, 0x4032fd, 0x403300, 0x403302, 0x403305, 0x403307, 0x40330c, 0x403310,
   0x403317, 0x40331d, 0x403325, 0x403327, 0x40332b, 0x40332e, 0x403331, 0x403334, 0x40333c,
   0x40333f, 0x403342, 0x403345, 0x403347, 0x40334e, 0x403354, 0x40335d, 0x403360, 0x403367]

/-- State of PID 1 in `format1` (`0x402c68..0x402d1b`). -/
structure Format1State (h : List Edge) (s : KernelState) : Prop where
  solo : Solo pid1 s
  nf : NoPrepFrames h
  inPCs : s.RIP ∈ format1PCs
  rbx : s.regValue .rbx = 0x44e040
  rsp : s.regValue .rsp = 0x4479d0
  r12 : s.regValue .r12 = 0x447bb0
  p3 : ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0Slot s id0 fd0
  hr13Pre : s.RIP.toNat ≤ 0x402c8d → s.regValue .r13 = 0
  hrcxLe : s.RIP ∈ ([0x402caa, 0x402caf, 0x402cb0, 0x402cb7, 0x402d0d, 0x402d10, 0x402d13] : List (BitVec 64)) →
    (s.regValue .rcx).toNat ≤ 0x3fe ∧ (s.regValue .rcx).toNat % 2 = 0
  hcb7 : s.RIP = 0x402cb7 →
    condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = (s.regValue .rcx == 0x3fe)
  hrcxBody : s.RIP ∈ ([0x402cbd, 0x402cc1, 0x402cc5, 0x402cc8, 0x402ccc, 0x402cd0, 0x402cd3,
      0x402cd7, 0x402cdf, 0x402ce2, 0x402ce5, 0x402ceb, 0x402cef, 0x402cf2, 0x402cf6,
      0x402cfa, 0x402cfd, 0x402d01, 0x402d09] : List (BitVec 64)) →
    (s.regValue .rcx).toNat + 2 ≤ 0x3fe ∧ (s.regValue .rcx).toNat % 2 = 0
  hrcxPos : s.RIP ∈ ([0x402d0d, 0x402d10, 0x402d13, 0x402d15, 0x402d18] : List (BitVec 64)) →
    2 ≤ (s.regValue .rcx).toNat ∧ (s.regValue .rcx).toNat ≤ 0x3fe
  hd18 : s.RIP = 0x402d18 → s.regValue .r13 = s.regValue .rcx
  hd1b : s.RIP = 0x402d1b →
    (s.regValue .rcx).toNat + 1 = (s.regValue .r13).toNat ∧ (s.regValue .r13).toNat ≤ 0x3fe

/-- State of PID 1 in `format2` (`0x4032c7..0x403367`). -/
structure Format2State (h : List Edge) (s : KernelState) : Prop where
  solo : Solo pid1 s
  nf : NoPrepFrames h
  inPCs : s.RIP ∈ format2PCs
  rbx : s.regValue .rbx = 0x44e040
  rsp : s.regValue .rsp = 0x4479d0
  r12 : s.regValue .r12 = 0x447bb0
  p3 : ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0Slot s id0 fd0
  hc7 : s.RIP = 0x4032c7 → (s.regValue .rcx).toNat + 2 ≤ 0x3fe
  hcb : s.RIP ∈ ([0x4032cb, 0x4032d2] : List (BitVec 64)) →
    (s.regValue .rcx).toNat + 1 = (s.regValue .r13).toNat ∧ (s.regValue .r13).toNat ≤ 0x3fe
  hd2 : s.RIP = 0x4032d2 →
    condHolds 3 (StatusFlags.ofRFLAGS s.RFLAGS) = !decide ((s.regValue .rcx).toNat < 0x3fd)
  hr13Le : s.RIP ∈ ([0x4032e4, 0x4032eb, 0x4032ed, 0x4032f1, 0x4032f4, 0x4032fa,
      0x4032fd, 0x403300, 0x403302, 0x403305, 0x403307, 0x40330c, 0x403310, 0x403317,
      0x40333f, 0x403342, 0x403345, 0x403347, 0x40334e] : List (BitVec 64)) →
    (s.regValue .r13).toNat ≤ 0x3fe
  h317 : s.RIP = 0x403317 →
    condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = (s.regValue .r13 == 0x3fe)
  hr13Lt : s.RIP ∈ ([0x4032d8, 0x4032e1, 0x40331d, 0x403325, 0x403327, 0x40332b, 0x40332e,
      0x403331, 0x403334, 0x40333c, 0x403354, 0x40335d] : List (BitVec 64)) →
    (s.regValue .r13).toNat < 0x3fe
  h34e : s.RIP = 0x40334e →
    condHolds 3 (StatusFlags.ofRFLAGS s.RFLAGS) = !decide ((s.regValue .r13).toNat < 0x3fe)
  h360 : s.RIP ∈ ([0x403360, 0x403367] : List (BitVec 64)) →
    1 ≤ (s.regValue .r13).toNat ∧ (s.regValue .r13).toNat ≤ 0x3fe
  h367 : s.RIP = 0x403367 →
    ∃ id0 fd0, PipesState h 3 id0 ∧ Pipe0Slot s id0 fd0 ∧ s.regValue .rbp = BitVec.ofNat 64 fd0

inductive FormatStage (h : List Edge) (s : KernelState) : Prop where
  | f1 (st : Format1State h s)
  | f2 (st : Format2State h s)

theorem FormatStage.of_entry {h s id0 fd0} (solo : Solo pid1 s) (nf : NoPrepFrames h)
    (rip : s.RIP = 0x402c68) (rbx : s.regValue .rbx = 0x44e040)
    (rsp : s.regValue .rsp = 0x4479d0) (r12 : s.regValue .r12 = 0x447bb0)
    (r13 : s.regValue .r13 = 0) (ps : PipesState h 3 id0) (p0 : Pipe0Slot s id0 fd0) :
    FormatStage h s :=
  .f1 ⟨solo, nf, by rw [rip]; decide, rbx, rsp, r12, ⟨id0, fd0, ps, p0⟩, fun _ => r13,
    (fun p => by rw [rip] at p; cases (by decide : ¬ (0x402c68 : BitVec 64) ∈ _) p),
    (fun p => by rw [rip] at p; cases p),
    (fun p => by rw [rip] at p; cases (by decide : ¬ (0x402c68 : BitVec 64) ∈ _) p),
    (fun p => by rw [rip] at p; cases (by decide : ¬ (0x402c68 : BitVec 64) ∈ _) p),
    (fun p => by rw [rip] at p; cases p),
    (fun p => by rw [rip] at p; cases p)⟩

private theorem formatStage_quiet {h s u w' d es}
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (qv : PrepQuietView s u) (noCall : (Edge.mk s d u es).call = none)
    (sc : stackChange ⟨s, d, u, es⟩ = .keep) (st : FormatStage h s) :
    FormatStage (h ++ [⟨s, d, u, es⟩]) u := by
  have hrip : u.RIP = s.RIP := congrArg (·.RIP) qv.view.cpu
  have hreg : ∀ r, u.regValue r = s.regValue r := fun r => congrArg (fun x => x.regValue r) qv.view.cpu
  have hfl : u.RFLAGS = s.RFLAGS := congrArg (·.RFLAGS) qv.view.cpu
  cases st with
  | f1 s1 =>
    obtain ⟨id0, fd0, ps, p0⟩ := s1.p3
    exact .f1 ⟨solo_of_quietView qv s1.solo, s1.nf.of_keep sc, hrip ▸ s1.inPCs,
      (hreg .rbx).trans s1.rbx, (hreg .rsp).trans s1.rsp, (hreg .r12).trans s1.r12,
      ⟨id0, fd0, ps.of_silent inv' noCall qv.nsm, p0.of_quietView qv⟩,
      (fun p => (hreg .r13).trans (s1.hr13Pre (hrip ▸ p))),
      (fun p => by rw [hreg]; exact s1.hrcxLe (hrip ▸ p)),
      (fun p => by rw [hfl, hreg]; exact s1.hcb7 (hrip ▸ p)),
      (fun p => by rw [hreg]; exact s1.hrcxBody (hrip ▸ p)),
      (fun p => by rw [hreg]; exact s1.hrcxPos (hrip ▸ p)),
      (fun p => by rw [hreg, hreg]; exact s1.hd18 (hrip ▸ p)),
      (fun p => by rw [hreg, hreg]; exact s1.hd1b (hrip ▸ p))⟩
  | f2 s2 =>
    obtain ⟨id0, fd0, ps, p0⟩ := s2.p3
    exact .f2 ⟨solo_of_quietView qv s2.solo, s2.nf.of_keep sc, hrip ▸ s2.inPCs,
      (hreg .rbx).trans s2.rbx, (hreg .rsp).trans s2.rsp, (hreg .r12).trans s2.r12,
      ⟨id0, fd0, ps.of_silent inv' noCall qv.nsm, p0.of_quietView qv⟩,
      (fun p => by rw [hreg]; exact s2.hc7 (hrip ▸ p)),
      (fun p => by rw [hreg, hreg]; exact s2.hcb (hrip ▸ p)),
      (fun p => by rw [hfl, hreg]; exact s2.hd2 (hrip ▸ p)),
      (fun p => by rw [hreg]; exact s2.hr13Le (hrip ▸ p)),
      (fun p => by rw [hfl, hreg]; exact s2.h317 (hrip ▸ p)),
      (fun p => by rw [hreg]; exact s2.hr13Lt (hrip ▸ p)),
      (fun p => by rw [hfl, hreg]; exact s2.h34e (hrip ▸ p)),
      (fun p => by rw [hreg]; exact s2.h360 (hrip ▸ p)),
      (fun p => by
        obtain ⟨i0, f0, ps0, p00, hbp⟩ := s2.h367 (hrip ▸ p)
        exact ⟨i0, f0, ps0.of_silent inv' noCall qv.nsm, p00.of_quietView qv, (hreg .rbp).trans hbp⟩)⟩

/-! ## Compact step helpers for `format1` and `format2` -/

private theorem f1_le_ge : ∀ pc ∈ ([0x402caa, 0x402caf, 0x402cb0, 0x402cb7, 0x402d0d, 0x402d10, 0x402d13] : List (BitVec 64)),
    0x402caa ≤ pc.toNat := by
  intro pc hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem f1_body_ge : ∀ pc ∈ ([0x402cbd, 0x402cc1, 0x402cc5, 0x402cc8, 0x402ccc, 0x402cd0, 0x402cd3,
    0x402cd7, 0x402cdf, 0x402ce2, 0x402ce5, 0x402ceb, 0x402cef, 0x402cf2, 0x402cf6,
    0x402cfa, 0x402cfd, 0x402d01, 0x402d09] : List (BitVec 64)),
    0x402caa ≤ pc.toNat := by
  intro pc hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem f1_pos_ge : ∀ pc ∈ ([0x402d0d, 0x402d10, 0x402d13, 0x402d15, 0x402d18] : List (BitVec 64)),
    0x402caa ≤ pc.toNat := by
  intro pc hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem f1_pre_step {h s w i u w' es} (row : DeadlinesGateSite) (nextPC : BitVec 64)
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format1State h s) (hpc : s.RIP = row.pc)
    (hnext : (row.effect (attemptState s i.bits)).rip = nextPC)
    (nowr : ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes = [])
    (hkeep : gateKeepsFrames row.pc.toNat = true)
    (h3 : Component.reg 3 ∉ (row.effect (attemptState s i.bits)).components)
    (h4 : Component.reg 4 ∉ (row.effect (attemptState s i.bits)).components)
    (h12 : Component.reg 12 ∉ (row.effect (attemptState s i.bits)).components)
    (h13 : Component.reg 13 ∉ (row.effect (attemptState s i.bits)).components)
    (hsrcLe : row.pc.toNat ≤ 0x402c8d)
    (hin : nextPC ∈ format1PCs) (hdstLe : nextPC.toNat ≤ 0x402c8d)
    (run : Engine.step P s (.run i) = .next u es) :
    Format1State (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step row inv.endpoint.refined.machine st.solo hpc nowr hkeep run
  have urip : u.RIP = nextPC := holds.rip.trans hnext
  obtain ⟨id0, fd0, ps, p0⟩ := st.p3
  have ur13 : u.regValue .r13 = 0 :=
    Eq.trans (holds.agrees.agree (.reg 13) h13 rfl) (st.hr13Pre (by rw [hpc]; exact hsrcLe))
  refine ⟨su, st.nf.of_keep sc, urip ▸ hin,
    Eq.trans (holds.agrees.agree (.reg 3) h3 rfl) st.rbx,
    Eq.trans (holds.agrees.agree (.reg 4) h4 rfl) st.rsp,
    Eq.trans (holds.agrees.agree (.reg 12) h12 rfl) st.r12,
    ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
    (fun _ => ur13),
    (fun p => by rw [urip] at p; have := f1_le_ge nextPC p; omega),
    (fun p => by rw [urip] at p; have : nextPC.toNat = 0x402cb7 := congrArg BitVec.toNat p; omega),
    (fun p => by rw [urip] at p; have := f1_body_ge nextPC p; omega),
    (fun p => by rw [urip] at p; have := f1_pos_ge nextPC p; omega),
    (fun p => by rw [urip] at p; have : nextPC.toNat = 0x402d18 := congrArg BitVec.toNat p; omega),
    (fun p => by rw [urip] at p; have : nextPC.toNat = 0x402d1b := congrArg BitVec.toNat p; omega)⟩

private theorem f1_init_step {h s w i u w' es} (row : DeadlinesGateSite) (nextPC : BitVec 64)
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format1State h s) (hpc : s.RIP = row.pc)
    (hnext : (row.effect (attemptState s i.bits)).rip = nextPC)
    (nowr : ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes = [])
    (hkeep : gateKeepsFrames row.pc.toNat = true)
    (h3 : Component.reg 3 ∉ (row.effect (attemptState s i.bits)).components)
    (h4 : Component.reg 4 ∉ (row.effect (attemptState s i.bits)).components)
    (h12 : Component.reg 12 ∉ (row.effect (attemptState s i.bits)).components)
    (hin : nextPC ∈ format1PCs) (hlo : 0x402c8d < nextPC.toNat) (hhi : nextPC.toNat < 0x402caa)
    (run : Engine.step P s (.run i) = .next u es) :
    Format1State (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step row inv.endpoint.refined.machine st.solo hpc nowr hkeep run
  have urip : u.RIP = nextPC := holds.rip.trans hnext
  obtain ⟨id0, fd0, ps, p0⟩ := st.p3
  refine ⟨su, st.nf.of_keep sc, urip ▸ hin,
    Eq.trans (holds.agrees.agree (.reg 3) h3 rfl) st.rbx,
    Eq.trans (holds.agrees.agree (.reg 4) h4 rfl) st.rsp,
    Eq.trans (holds.agrees.agree (.reg 12) h12 rfl) st.r12,
    ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
    (fun p => by rw [urip] at p; omega),
    (fun p => by rw [urip] at p; have := f1_le_ge nextPC p; omega),
    (fun p => by rw [urip] at p; have : nextPC.toNat = 0x402cb7 := congrArg BitVec.toNat p; omega),
    (fun p => by rw [urip] at p; have := f1_body_ge nextPC p; omega),
    (fun p => by rw [urip] at p; have := f1_pos_ge nextPC p; omega),
    (fun p => by rw [urip] at p; have : nextPC.toNat = 0x402d18 := congrArg BitVec.toNat p; omega),
    (fun p => by rw [urip] at p; have : nextPC.toNat = 0x402d1b := congrArg BitVec.toNat p; omega)⟩

private theorem f1_loop_carry {h s w i u w' es} (row : DeadlinesGateSite) (nextPC : BitVec 64)
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format1State h s) (hpc : s.RIP = row.pc)
    (hnext : (row.effect (attemptState s i.bits)).rip = nextPC)
    (nowr : ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes = [])
    (hkeep : gateKeepsFrames row.pc.toNat = true)
    (h3 : Component.reg 3 ∉ (row.effect (attemptState s i.bits)).components)
    (h4 : Component.reg 4 ∉ (row.effect (attemptState s i.bits)).components)
    (h12 : Component.reg 12 ∉ (row.effect (attemptState s i.bits)).components)
    (h1 : Component.reg 1 ∉ (row.effect (attemptState s i.bits)).components)
    (hin : nextPC ∈ format1PCs)
    (hnotPre : ¬ nextPC.toNat ≤ 0x402c8d) (hnotcb7 : nextPC ≠ 0x402cb7)
    (hnotd18 : nextPC ≠ 0x402d18) (hnotd1b : nextPC ≠ 0x402d1b)
    (hle : nextPC ∈ ([0x402caa, 0x402caf, 0x402cb0, 0x402cb7, 0x402d0d, 0x402d10, 0x402d13] : List (BitVec 64)) →
      (s.regValue .rcx).toNat ≤ 0x3fe ∧ (s.regValue .rcx).toNat % 2 = 0)
    (hbody : nextPC ∈ ([0x402cbd, 0x402cc1, 0x402cc5, 0x402cc8, 0x402ccc, 0x402cd0, 0x402cd3,
      0x402cd7, 0x402cdf, 0x402ce2, 0x402ce5, 0x402ceb, 0x402cef, 0x402cf2, 0x402cf6,
      0x402cfa, 0x402cfd, 0x402d01, 0x402d09] : List (BitVec 64)) →
      (s.regValue .rcx).toNat + 2 ≤ 0x3fe ∧ (s.regValue .rcx).toNat % 2 = 0)
    (hpos : nextPC ∈ ([0x402d0d, 0x402d10, 0x402d13, 0x402d15, 0x402d18] : List (BitVec 64)) →
      2 ≤ (s.regValue .rcx).toNat ∧ (s.regValue .rcx).toNat ≤ 0x3fe)
    (run : Engine.step P s (.run i) = .next u es) :
    Format1State (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step row inv.endpoint.refined.machine st.solo hpc nowr hkeep run
  have urip : u.RIP = nextPC := holds.rip.trans hnext
  have urcx : u.regValue .rcx = s.regValue .rcx := holds.agrees.agree (.reg 1) h1 rfl
  obtain ⟨id0, fd0, ps, p0⟩ := st.p3
  exact ⟨su, st.nf.of_keep sc, urip ▸ hin,
    Eq.trans (holds.agrees.agree (.reg 3) h3 rfl) st.rbx,
    Eq.trans (holds.agrees.agree (.reg 4) h4 rfl) st.rsp,
    Eq.trans (holds.agrees.agree (.reg 12) h12 rfl) st.r12,
    ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
    (fun p => (hnotPre (urip ▸ p)).elim),
    (fun p => urcx ▸ hle (urip ▸ p)),
    (fun p => (hnotcb7 (urip.symm.trans p)).elim),
    (fun p => urcx ▸ hbody (urip ▸ p)),
    (fun p => urcx ▸ hpos (urip ▸ p)),
    (fun p => (hnotd18 (urip.symm.trans p)).elim),
    (fun p => (hnotd1b (urip.symm.trans p)).elim)⟩

private theorem f2_carry_r13 {h s w i u w' es} (row : DeadlinesGateSite) (nextPC : BitVec 64)
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format2State h s) (hpc : s.RIP = row.pc)
    (hnext : (row.effect (attemptState s i.bits)).rip = nextPC)
    (nowr : ((row.effect (attemptState s i.bits)).writes).flatMap writeBytes = [])
    (hkeep : gateKeepsFrames row.pc.toNat = true)
    (h3 : Component.reg 3 ∉ (row.effect (attemptState s i.bits)).components)
    (h4 : Component.reg 4 ∉ (row.effect (attemptState s i.bits)).components)
    (h12 : Component.reg 12 ∉ (row.effect (attemptState s i.bits)).components)
    (h13 : Component.reg 13 ∉ (row.effect (attemptState s i.bits)).components)
    (hin : nextPC ∈ format2PCs)
    (hnotc7 : nextPC ≠ 0x4032c7) (hnotcb : nextPC ∉ ([0x4032cb, 0x4032d2] : List (BitVec 64)))
    (hnotd2 : nextPC ≠ 0x4032d2) (hnot317 : nextPC ≠ 0x403317) (hnot34e : nextPC ≠ 0x40334e)
    (hnot360 : nextPC ∉ ([0x403360, 0x403367] : List (BitVec 64))) (hnot367 : nextPC ≠ 0x403367)
    (hle : nextPC ∈ ([0x4032e4, 0x4032eb, 0x4032ed, 0x4032f1, 0x4032f4, 0x4032fa,
      0x4032fd, 0x403300, 0x403302, 0x403305, 0x403307, 0x40330c, 0x403310, 0x403317,
      0x40333f, 0x403342, 0x403345, 0x403347, 0x40334e] : List (BitVec 64)) →
      (s.regValue .r13).toNat ≤ 0x3fe)
    (hlt : nextPC ∈ ([0x4032d8, 0x4032e1, 0x40331d, 0x403325, 0x403327, 0x40332b, 0x40332e,
      0x403331, 0x403334, 0x40333c, 0x403354, 0x40335d] : List (BitVec 64)) →
      (s.regValue .r13).toNat < 0x3fe)
    (run : Engine.step P s (.run i) = .next u es) :
    Format2State (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step row inv.endpoint.refined.machine st.solo hpc nowr hkeep run
  have urip : u.RIP = nextPC := holds.rip.trans hnext
  have ur13 : u.regValue .r13 = s.regValue .r13 := holds.agrees.agree (.reg 13) h13 rfl
  obtain ⟨id0, fd0, ps, p0⟩ := st.p3
  exact ⟨su, st.nf.of_keep sc, urip ▸ hin,
    Eq.trans (holds.agrees.agree (.reg 3) h3 rfl) st.rbx,
    Eq.trans (holds.agrees.agree (.reg 4) h4 rfl) st.rsp,
    Eq.trans (holds.agrees.agree (.reg 12) h12 rfl) st.r12,
    ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
    (fun p => (hnotc7 (urip.symm.trans p)).elim),
    (fun p => (hnotcb (urip ▸ p)).elim),
    (fun p => (hnotd2 (urip.symm.trans p)).elim),
    (fun p => ur13 ▸ hle (urip ▸ p)),
    (fun p => (hnot317 (urip.symm.trans p)).elim),
    (fun p => ur13 ▸ hlt (urip ▸ p)),
    (fun p => (hnot34e (urip.symm.trans p)).elim),
    (fun p => (hnot360 (urip ▸ p)).elim),
    (fun p => (hnot367 (urip.symm.trans p)).elim)⟩

theorem stack_buf_byte_away {addr rspVal idx : BitVec 64} {disp : Nat} {v : BitVec 8}
    {j : Nat} {x : Nat × UInt8}
    (hx : x ∈ writeBytes ⟨.mem addr, v⟩)
    (haddrEq : addr = rspVal + idx + BitVec.ofNat 64 disp)
    (hrsp : rspVal = 0x4479d0) (hdisp : 0x1e0 ≤ disp ∧ disp ≤ 0x1e6)
    (hidx : idx.toNat + (disp - 0x1e0) < 0x3fe)
    (hj : j < 4) :
    x.1 ≠ 0x451084 + j := by
  have haddr : addr.toNat = 0x4479d0 + idx.toNat + disp := by
    rw [haddrEq, hrsp, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change ((0x4479d0 + idx.toNat) % 2^64 + disp % 2^64) % 2^64 = _
    omega
  have hb := bytes_in_range (m := 0x4479d0 + idx.toNat + disp) haddr
    (by change _ + 1 ≤ 2^64; omega) x hx
  omega

/-! ## Step theorem for `format1` (`0x402c68..0x402d1b`) -/


private theorem format1_run_step_a {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format1State h s) (hin : s.RIP ∈ ([0x402c68, 0x402c6f, 0x402c71, 0x402c75, 0x402c78, 0x402c7d, 0x402c82, 0x402c87, 0x402c8a, 0x402c8d, 0x402c93] : List (BitVec 64)))
    (step : Engine.step P s (.run i) = .next u es) :
    FormatStage (h ++ [⟨s, .run i, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) := by
  have m := inv.endpoint.refined.machine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · exact .inl (.f1 (f1_pre_step prepRow402c68 0x402c6f inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c68, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c68, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c68, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c68, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) step))
  · exact .inl (.f1 (f1_pre_step prepRow402c6f 0x402c71 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c6f, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c6f, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c6f, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c6f, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) step))
  · exact .inl (.f1 (f1_pre_step prepRow402c71 0x402c75 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c71, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c71, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c71, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c71, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) step))
  · exact .inl (.f1 (f1_pre_step prepRow402c75 0x402c78 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c75, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c75, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c75, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c75, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) step))
  · exact .inl (.f1 (f1_pre_step prepRow402c78 0x402c7d inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c78, DeadlinesGateSite.ofModels])
      (by simp [prepRow402c78, DeadlinesGateSite.ofModels])
      (by simp [prepRow402c78, DeadlinesGateSite.ofModels])
      (by simp [prepRow402c78, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) step))
  · exact .inl (.f1 (f1_pre_step prepRow402c7d 0x402c82 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c7d, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c7d, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c7d, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c7d, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) step))
  · exact .inl (.f1 (f1_pre_step prepRow402c82 0x402c87 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c82, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c82, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c82, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c82, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) step))
  · exact .inl (.f1 (f1_pre_step prepRow402c87 0x402c8a inv inv' st hpc
      rfl rfl (by decide +kernel)
      (by simp [prepRow402c87, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402c87, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402c87, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402c87, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by decide) (by decide) (by decide) step))
  · exact .inl (.f1 (f1_pre_step prepRow402c8a 0x402c8d inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c8a, DeadlinesGateSite.ofModels])
      (by simp [prepRow402c8a, DeadlinesGateSite.ofModels])
      (by simp [prepRow402c8a, DeadlinesGateSite.ofModels])
      (by simp [prepRow402c8a, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) step))
  · -- 0x402c8d: je 0x4032d8 (fallthrough 0x402c93)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc32_exact_step 4 0x645 m (selected_of_solo_prep st.solo) hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    have hp3' : ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, []⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0 :=
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
    have urbx : u.regValue .rbx = 0x44e040 := by simp [State.regValue, gprs]; exact st.rbx
    have ursp : u.regValue .rsp = 0x4479d0 := by simp [State.regValue, gprs]; exact st.rsp
    have ur12 : u.regValue .r12 = 0x447bb0 := by simp [State.regValue, gprs]; exact st.r12
    rcases dest with ⟨_, taken⟩ | ⟨_, fall⟩
    · have urip : u.RIP = 0x4032d8 := taken.trans (by decide)
      have ur13 : u.regValue .r13 = 0 := by simp [State.regValue, gprs]; exact st.hr13Pre (by rw [hpc]; decide)
      left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide, urbx, ursp, ur12, hp3',
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032d8 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032d8 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun _ => by rw [ur13]; decide),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032d8 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
    · have urip : u.RIP = 0x402c93 := fall.trans (by decide)
      left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide, urbx, ursp, ur12, hp3',
        (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402c93 : BitVec 64).toNat ≤ 0x402c8d) p).elim),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c93 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c93 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402c93 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p)⟩
  · exact .inl (.f1 (f1_init_step prepRow402c93 0x402c96 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c93, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c93, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c93, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) step))

private theorem format1_run_step_b {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format1State h s) (hin : s.RIP ∈ ([0x402c96, 0x402c9d, 0x402ca1, 0x402ca8, 0x402caa, 0x402caf, 0x402cb0, 0x402cb7, 0x402cbd, 0x402cc1, 0x402cc5] : List (BitVec 64)))
    (step : Engine.step P s (.run i) = .next u es) :
    FormatStage (h ++ [⟨s, .run i, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) := by
  have m := inv.endpoint.refined.machine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · exact .inl (.f1 (f1_init_step prepRow402c96 0x402c9d inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c96, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c96, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c96, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) step))
  · exact .inl (.f1 (f1_init_step prepRow402c9d 0x402ca1 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402c9d, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c9d, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402c9d, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) step))
  · exact .inl (.f1 (f1_init_step prepRow402ca1 0x402ca8 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402ca1, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402ca1, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402ca1, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) step))
  · -- 0x402ca8: xor ecx, ecx -> rcx = 0
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402ca8 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x402caa := holds.rip
    have urcx : u.regValue .rcx = 0 := by
      have hw : u.regValue .rcx = (((Operand.reg 1 : Operand 32).read (attemptState s i.bits)) ^^^
          ((Operand.reg 1 : Operand 32).read (attemptState s i.bits))).setWidth 64 := holds.writes
      rw [hw, BitVec.xor_self]; decide
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402ca8, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402ca8, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402ca8, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402caa : BitVec 64).toNat ≤ 0x402c8d) p).elim),
      (fun _ => by rw [urcx]; decide),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402caa : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402caa : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x402caa: mov edi, 0x20
    exact .inl (.f1 (f1_loop_carry prepRow402caa 0x402caf inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402caa, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402caa, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402caa, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402caa, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hrcxLe (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402caf : BitVec 64) ∈ _) p)
      (fun p => by cases (by decide : ¬ (0x402caf : BitVec 64) ∈ _) p) step))
  · -- 0x402caf: nop
    exact .inl (.f1 (f1_loop_carry prepRow402caf 0x402cb0 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402caf, DeadlinesGateSite.ofModels])
      (by simp [prepRow402caf, DeadlinesGateSite.ofModels])
      (by simp [prepRow402caf, DeadlinesGateSite.ofModels])
      (by simp [prepRow402caf, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hrcxLe (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cb0 : BitVec 64) ∈ _) p)
      (fun p => by cases (by decide : ¬ (0x402cb0 : BitVec 64) ∈ _) p) step))
  · -- 0x402cb0: cmp rcx, 0x3fe
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402cb0 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x402cb7 := holds.rip
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow402cb0, DeadlinesGateSite.ofModels]) rfl
    have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rcx == (0x3fe : BitVec 32).signExtend 64) :=
      (cmpSpec_flags holds.flags).2
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402cb0, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402cb0, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402cb0, DeadlinesGateSite.ofModels]) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402cb7 : BitVec 64).toNat ≤ 0x402c8d) p).elim),
      (fun _ => urcx ▸ st.hrcxLe (by rw [hpc]; decide)),
      (fun _ => by change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (u.regValue .rcx == 0x3fe); rw [hzf, urcx]; rfl),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402cb7 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402cb7 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x402cb7: je 0x405df7 (fallthrough 0x402cbd)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc32_exact_step 4 0x313a m (selected_of_solo_prep st.solo) hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    rcases dest with ⟨_, taken⟩ | ⟨hf0, fall⟩
    · have urip : u.RIP = 0x405df7 := taken.trans (by decide)
      exact .inr ⟨st.nf.of_keep sc, selected_of_solo_prep su, by rw [urip]; decide⟩
    · have urip : u.RIP = 0x402cbd := fall.trans (by decide)
      have hne : s.regValue .rcx ≠ 0x3fe := by
        intro heq
        have hc := st.hcb7 hpc
        simp only [heq, beq_self_eq_true, condHolds] at hc hf0; rw [hf0] at hc; cases hc
      obtain ⟨hle, hev⟩ := st.hrcxLe (by rw [hpc]; decide)
      have hneNat : (s.regValue .rcx).toNat ≠ 0x3fe := fun hn =>
        hne (BitVec.eq_of_toNat_eq (by rw [hn]; decide))
      have hlt2 : (s.regValue .rcx).toNat + 2 ≤ 0x3fe := by omega
      obtain ⟨id0, fd0, ps, p0⟩ := st.p3
      left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        by simp [State.regValue, gprs]; exact st.r12,
        ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
        (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402cbd : BitVec 64).toNat ≤ 0x402c8d) p).elim),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402cbd : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun _ => by have hrcx : u.regValue .rcx = s.regValue .rcx := (by simp [State.regValue, gprs]); rw [hrcx]; exact ⟨hlt2, hev⟩),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402cbd : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p)⟩
  · exact .inl (.f1 (f1_loop_carry prepRow402cbd 0x402cc1 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402cbd, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402cbd, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402cbd, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402cbd, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cc1 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cc1 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402cc1 0x402cc5 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402cc1, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402cc1, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402cc1, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402cc1, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cc5 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cc5 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402cc5 0x402cc8 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402cc5, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402cc5, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402cc5, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402cc5, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cc8 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cc8 : BitVec 64) ∈ _) p) step))

private theorem format1_run_step_c {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format1State h s) (hin : s.RIP ∈ ([0x402cc8, 0x402ccc, 0x402cd0, 0x402cd3, 0x402cd7, 0x402cdf, 0x402ce2, 0x402ce5, 0x402ceb, 0x402cef, 0x402cf2] : List (BitVec 64)))
    (step : Engine.step P s (.run i) = .next u es) :
    FormatStage (h ++ [⟨s, .run i, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) := by
  have m := inv.endpoint.refined.machine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · exact .inl (.f1 (f1_loop_carry prepRow402cc8 0x402ccc inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402cc8, DeadlinesGateSite.ofModels]) (by simp [prepRow402cc8, DeadlinesGateSite.ofModels])
      (by simp [prepRow402cc8, DeadlinesGateSite.ofModels]) (by simp [prepRow402cc8, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402ccc : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402ccc : BitVec 64) ∈ _) p) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402ccc 0x402cd0 inv inv' st hpc
      rfl rfl (by decide +kernel)
      (by simp [prepRow402ccc, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402ccc, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402ccc, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402ccc, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cd0 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cd0 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402cd0 0x402cd3 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402cd0, DeadlinesGateSite.ofModels]) (by simp [prepRow402cd0, DeadlinesGateSite.ofModels])
      (by simp [prepRow402cd0, DeadlinesGateSite.ofModels]) (by simp [prepRow402cd0, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cd3 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cd3 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402cd3 0x402cd7 inv inv' st hpc
      rfl rfl (by decide +kernel)
      (by simp [prepRow402cd3, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402cd3, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402cd3, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402cd3, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cd7 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cd7 : BitVec 64) ∈ _) p) step))
  · -- 0x402cd7: mov [rsp+rcx+0x1e0], r9b
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_store_step prepRow402cd7 m st.solo hpc (by decide +kernel) step
    have urip : u.RIP = 0x402cdf := holds.rip
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow402cd7, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    obtain ⟨hlt2, hev⟩ := st.hrcxBody (by rw [hpc]; decide)
    have p0' : Pipe0Slot u id0 fd0 := p0.of_store_list m (selected_of_solo_prep st.solo) ext (fun j hj x hx => by
      simp only [prepRow402cd7, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
      exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .rcx) (disp := 0x1e0) (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj)
    left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402cd7, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402cd7, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402cd7, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (by rw [ext]), p0'⟩,
      (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402cdf : BitVec 64).toNat ≤ 0x402c8d) p).elim),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402cdf : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => urcx ▸ ⟨hlt2, hev⟩),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402cdf : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p)⟩
  · exact .inl (.f1 (f1_loop_carry prepRow402cdf 0x402ce2 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402cdf, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402cdf, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402cdf, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402cdf, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402ce2 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402ce2 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402ce2 0x402ce5 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402ce2, DeadlinesGateSite.ofModels]) (by simp [prepRow402ce2, DeadlinesGateSite.ofModels])
      (by simp [prepRow402ce2, DeadlinesGateSite.ofModels]) (by simp [prepRow402ce2, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402ce5 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402ce5 : BitVec 64) ∈ _) p) step))
  · -- 0x402ce5: je 0x4032c7 (fallthrough 0x402ceb)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc32_exact_step 4 0x5dc m (selected_of_solo_prep st.solo) hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    have hp3' : ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, []⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0 :=
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
    have urbx : u.regValue .rbx = 0x44e040 := by simp [State.regValue, gprs]; exact st.rbx
    have ursp : u.regValue .rsp = 0x4479d0 := by simp [State.regValue, gprs]; exact st.rsp
    have ur12 : u.regValue .r12 = 0x447bb0 := by simp [State.regValue, gprs]; exact st.r12
    obtain ⟨hlt2, hev⟩ := st.hrcxBody (by rw [hpc]; decide)
    rcases dest with ⟨_, taken⟩ | ⟨_, fall⟩
    · have urip : u.RIP = 0x4032c7 := taken.trans (by decide)
      left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide, urbx, ursp, ur12, hp3',
        (fun _ => by have hrcx : u.regValue .rcx = s.regValue .rcx := (by simp [State.regValue, gprs]); rw [hrcx]; exact hlt2),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032c7 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032c7 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032c7 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032c7 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
    · have urip : u.RIP = 0x402ceb := fall.trans (by decide)
      left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide, urbx, ursp, ur12, hp3',
        (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402ceb : BitVec 64).toNat ≤ 0x402c8d) p).elim),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402ceb : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun _ => by have hrcx : u.regValue .rcx = s.regValue .rcx := (by simp [State.regValue, gprs]); rw [hrcx]; exact ⟨hlt2, hev⟩),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402ceb : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p)⟩
  · exact .inl (.f1 (f1_loop_carry prepRow402ceb 0x402cef inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402ceb, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402ceb, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402ceb, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402ceb, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cef : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cef : BitVec 64) ∈ _) p) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402cef 0x402cf2 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402cef, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402cef, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402cef, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402cef, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cf2 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cf2 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402cf2 0x402cf6 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402cf2, DeadlinesGateSite.ofModels]) (by simp [prepRow402cf2, DeadlinesGateSite.ofModels])
      (by simp [prepRow402cf2, DeadlinesGateSite.ofModels]) (by simp [prepRow402cf2, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cf6 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cf6 : BitVec 64) ∈ _) p) step))

private theorem format1_run_step_d {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format1State h s) (hin : s.RIP ∈ ([0x402cf6, 0x402cfa, 0x402cfd, 0x402d01, 0x402d09, 0x402d0d, 0x402d10, 0x402d13, 0x402d15, 0x402d18, 0x402d1b] : List (BitVec 64)))
    (step : Engine.step P s (.run i) = .next u es) :
    FormatStage (h ++ [⟨s, .run i, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) := by
  have m := inv.endpoint.refined.machine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · exact .inl (.f1 (f1_loop_carry prepRow402cf6 0x402cfa inv inv' st hpc
      rfl rfl (by decide +kernel)
      (by simp [prepRow402cf6, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402cf6, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402cf6, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402cf6, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cfa : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cfa : BitVec 64) ∈ _) p) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402cfa 0x402cfd inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402cfa, DeadlinesGateSite.ofModels]) (by simp [prepRow402cfa, DeadlinesGateSite.ofModels])
      (by simp [prepRow402cfa, DeadlinesGateSite.ofModels]) (by simp [prepRow402cfa, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402cfd : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402cfd : BitVec 64) ∈ _) p) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402cfd 0x402d01 inv inv' st hpc
      rfl rfl (by decide +kernel)
      (by simp [prepRow402cfd, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402cfd, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402cfd, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow402cfd, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x402d01 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxBody (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402d01 : BitVec 64) ∈ _) p) step))
  · -- 0x402d01: mov [rsp+rcx+0x1e1], r9b
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_store_step prepRow402d01 m st.solo hpc (by decide +kernel) step
    have urip : u.RIP = 0x402d09 := holds.rip
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow402d01, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    obtain ⟨hlt2, hev⟩ := st.hrcxBody (by rw [hpc]; decide)
    have p0' : Pipe0Slot u id0 fd0 := p0.of_store_list m (selected_of_solo_prep st.solo) ext (fun j hj x hx => by
      simp only [prepRow402d01, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
      exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .rcx) (disp := 0x1e1) (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj)
    left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402d01, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402d01, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402d01, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (by rw [ext]), p0'⟩,
      (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402d09 : BitVec 64).toNat ≤ 0x402c8d) p).elim),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402d09 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => urcx ▸ ⟨hlt2, hev⟩),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402d09 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x402d09: add rcx, 2
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402d09 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x402d0d := holds.rip
    obtain ⟨hlt2, hev⟩ := st.hrcxBody (by rw [hpc]; decide)
    have urcxNat : (u.regValue .rcx).toNat = (s.regValue .rcx).toNat + 2 := by
      have hw : u.regValue .rcx = s.regValue .rcx + (2 : BitVec 8).signExtend 64 := holds.writes
      rw [hw, BitVec.toNat_add]; change ((s.regValue .rcx).toNat + 2) % 2^64 = _; omega
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402d09, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402d09, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402d09, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402d0d : BitVec 64).toNat ≤ 0x402c8d) p).elim),
      (fun _ => ⟨by omega, by omega⟩),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402d0d : BitVec 64) ∈ _) p),
      (fun _ => ⟨by omega, by omega⟩),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases p)⟩
  · exact .inl (.f1 (f1_loop_carry prepRow402d0d 0x402d10 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402d0d, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402d0d, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow402d0d, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow402d0d, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hrcxLe (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402d10 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxPos (by rw [hpc]; decide)) step))
  · exact .inl (.f1 (f1_loop_carry prepRow402d10 0x402d13 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow402d10, DeadlinesGateSite.ofModels]) (by simp [prepRow402d10, DeadlinesGateSite.ofModels])
      (by simp [prepRow402d10, DeadlinesGateSite.ofModels]) (by simp [prepRow402d10, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hrcxLe (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x402d13 : BitVec 64) ∈ _) p)
      (fun _ => st.hrcxPos (by rw [hpc]; decide)) step))
  · -- 0x402d13: jne 0x402cb0 (fallthrough 0x402d15)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc8_exact_step 5 0x9b m (selected_of_solo_prep st.solo) hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    have hp3' : ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, []⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0 :=
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
    have urbx : u.regValue .rbx = 0x44e040 := by simp [State.regValue, gprs]; exact st.rbx
    have ursp : u.regValue .rsp = 0x4479d0 := by simp [State.regValue, gprs]; exact st.rsp
    have ur12 : u.regValue .r12 = 0x447bb0 := by simp [State.regValue, gprs]; exact st.r12
    rcases dest with ⟨_, taken⟩ | ⟨_, fall⟩
    · have urip : u.RIP = 0x402cb0 := taken.trans (by decide)
      left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide, urbx, ursp, ur12, hp3',
        (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402cb0 : BitVec 64).toNat ≤ 0x402c8d) p).elim),
        (fun _ => by have hrcx : u.regValue .rcx = s.regValue .rcx := (by simp [State.regValue, gprs]); rw [hrcx]; exact st.hrcxLe (by rw [hpc]; decide)),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402cb0 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402cb0 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p)⟩
    · have urip : u.RIP = 0x402d15 := fall.trans (by decide)
      left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide, urbx, ursp, ur12, hp3',
        (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402d15 : BitVec 64).toNat ≤ 0x402c8d) p).elim),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402d15 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402d15 : BitVec 64) ∈ _) p),
        (fun _ => by have hrcx : u.regValue .rcx = s.regValue .rcx := (by simp [State.regValue, gprs]); rw [hrcx]; exact st.hrcxPos (by rw [hpc]; decide)),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x402d15: mov r13, rcx
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402d15 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x402d18 := holds.rip
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow402d15, DeadlinesGateSite.ofModels]; decide) rfl
    have ur13 : u.regValue .r13 = s.regValue .rcx := holds.writes
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402d15, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402d15, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402d15, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402d18 : BitVec 64).toNat ≤ 0x402c8d) p).elim),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402d18 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402d18 : BitVec 64) ∈ _) p),
      (fun _ => urcx ▸ st.hrcxPos (by rw [hpc]; decide)),
      (fun _ => ur13.trans urcx.symm),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x402d18: dec rcx
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow402d18 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x402d1b := holds.rip
    obtain ⟨hge2, hle⟩ := st.hrcxPos (by rw [hpc]; decide)
    have ur13 : u.regValue .r13 = s.regValue .rcx :=
      Eq.trans (holds.agrees.agree (.reg 13) (by simp [prepRow402d18, DeadlinesGateSite.ofModels]; decide) rfl) (st.hd18 hpc)
    have urcxNat : (u.regValue .rcx).toNat + 1 = (u.regValue .r13).toNat := by
      have hw : u.regValue .rcx = s.regValue .rcx - 1 := holds.writes
      rw [hw, ur13, BitVec.toNat_sub_of_le (by change 1 ≤ (s.regValue .rcx).toNat; omega)]
      simp; omega
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f1 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow402d18, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow402d18, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow402d18, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; exact ((by decide : ¬ (0x402d1b : BitVec 64).toNat ≤ 0x402c8d) p).elim),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402d1b : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402d1b : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x402d1b : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => ⟨urcxNat, ur13 ▸ hle⟩)⟩
  · -- 0x402d1b: jmp 0x4032cb
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jmp32_exact_step 0x5ab m (selected_of_solo_prep st.solo) hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    have urip : u.RIP = 0x4032cb := dest.trans (by decide)
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      by simp [State.regValue, gprs]; exact st.rbx,
      by simp [State.regValue, gprs]; exact st.rsp,
      by simp [State.regValue, gprs]; exact st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun _ => by have hrcx : u.regValue .rcx = s.regValue .rcx := (by simp [State.regValue, gprs]); have hr13 : u.regValue .r13 = s.regValue .r13 := (by simp [State.regValue, gprs]); rw [hrcx, hr13]; exact st.hd1b hpc),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032cb : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032cb : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032cb : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩

/-! ## Step theorem for `format2` (`0x4032c7..0x403367`) -/

private theorem format1_run_step {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format1State h s) (step : Engine.step P s (.run i) = .next u es) :
    FormatStage (h ++ [⟨s, .run i, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) := by
  have hsplit : ∀ pc ∈ format1PCs,
      pc ∈ ([0x402c68, 0x402c6f, 0x402c71, 0x402c75, 0x402c78, 0x402c7d, 0x402c82, 0x402c87, 0x402c8a, 0x402c8d, 0x402c93] : List (BitVec 64)) ∨
      pc ∈ ([0x402c96, 0x402c9d, 0x402ca1, 0x402ca8, 0x402caa, 0x402caf, 0x402cb0, 0x402cb7, 0x402cbd, 0x402cc1, 0x402cc5] : List (BitVec 64)) ∨
      pc ∈ ([0x402cc8, 0x402ccc, 0x402cd0, 0x402cd3, 0x402cd7, 0x402cdf, 0x402ce2, 0x402ce5, 0x402ceb, 0x402cef, 0x402cf2] : List (BitVec 64)) ∨
      pc ∈ ([0x402cf6, 0x402cfa, 0x402cfd, 0x402d01, 0x402d09, 0x402d0d, 0x402d10, 0x402d13, 0x402d15, 0x402d18, 0x402d1b] : List (BitVec 64)) := by
    intro pc hp; simp only [format1PCs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rcases hsplit _ st.inPCs with ha | hb | hc | hd
  · exact format1_run_step_a inv inv' st ha step
  · exact format1_run_step_b inv inv' st hb step
  · exact format1_run_step_c inv inv' st hc step
  · exact format1_run_step_d inv inv' st hd step

private theorem format2_run_step_a {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format2State h s) (hin : s.RIP ∈ ([0x4032c7, 0x4032cb, 0x4032d2, 0x4032d8, 0x4032e1, 0x4032e4, 0x4032eb, 0x4032ed, 0x4032f1, 0x4032f4, 0x4032fa, 0x4032fd] : List (BitVec 64)))
    (step : Engine.step P s (.run i) = .next u es) :
    FormatStage (h ++ [⟨s, .run i, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) ∨
      (Solo pid1 u ∧ NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧
        u.RIP = 0x403370 ∧ u.regValue .rbx = 0x44e040 ∧ u.regValue .rsp = 0x4479d0 ∧
        u.regValue .r12 = 0x447bb0 ∧ 1 ≤ (u.regValue .r13).toNat ∧ (u.regValue .r13).toNat ≤ 0x3fe ∧
        ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, es⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0 ∧
          u.regValue .rbp = BitVec.ofNat 64 fd0) := by
  have m := inv.endpoint.refined.machine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x4032c7: lea r13, [rcx+1]
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4032c7 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4032cb := holds.rip
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow4032c7, DeadlinesGateSite.ofModels]; decide) rfl
    have hlt2 := st.hc7 hpc
    have ur13Nat : (u.regValue .r13).toNat = (s.regValue .rcx).toNat + 1 := by
      have hw : u.regValue .r13 = s.regValue .rcx + (1 : BitVec 8).signExtend 64 := holds.writes
      rw [hw, BitVec.toNat_add]; change ((s.regValue .rcx).toNat + 1) % 2^64 = _; omega
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow4032c7, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4032c7, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow4032c7, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun _ => ⟨by rw [urcx, ur13Nat], by omega⟩),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032cb : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032cb : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032cb : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x4032cb: cmp rcx, 0x3fd
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4032cb m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4032d2 := holds.rip
    have urcx : u.regValue .rcx = s.regValue .rcx :=
      holds.agrees.agree (.reg 1) (by simp [prepRow4032cb, DeadlinesGateSite.ofModels]) rfl
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow4032cb, DeadlinesGateSite.ofModels]) rfl
    have hcf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .rcx).toNat < ((0x3fd : BitVec 32).signExtend 64).toNat) :=
      (cmpSpec_flags holds.flags).1
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow4032cb, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4032cb, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow4032cb, DeadlinesGateSite.ofModels]) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun _ => by rw [urcx, ur13]; exact st.hcb (by rw [hpc]; decide)),
      (fun _ => by change (!(StatusFlags.ofRFLAGS u.RFLAGS).CF) = _; rw [hcf, urcx]; rfl),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032d2 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032d2 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032d2 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x4032d2: jae 0x405e01 (fallthrough 0x4032d8)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc32_exact_step 3 0x2b29 m (selected_of_solo_prep st.solo) hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    rcases dest with ⟨_, taken⟩ | ⟨hf0, fall⟩
    · have urip : u.RIP = 0x405e01 := taken.trans (by decide)
      exact .inr (.inl ⟨st.nf.of_keep sc, selected_of_solo_prep su, by rw [urip]; decide⟩)
    · have urip : u.RIP = 0x4032d8 := fall.trans (by decide)
      have hlt : (s.regValue .rcx).toNat < 0x3fd := by
        have hc := st.hd2 hpc; simp only [condHolds] at hc hf0; rw [hf0] at hc; simpa using hc
      obtain ⟨hsum, _⟩ := st.hcb (by rw [hpc]; decide)
      obtain ⟨id0, fd0, ps, p0⟩ := st.p3
      left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        by simp [State.regValue, gprs]; exact st.r12,
        ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032d8 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032d8 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun _ => by have hr13 : u.regValue .r13 = s.regValue .r13 := (by simp [State.regValue, gprs]); rw [hr13]; omega),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032d8 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x4032d8: mov byte [rsp+r13+0x1e0], 0xa
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_store_step prepRow4032d8 m st.solo hpc (by decide +kernel) step
    have urip : u.RIP = 0x4032e1 := holds.rip
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow4032d8, DeadlinesGateSite.ofModels, movM8Imm8RexEffect, storeEffect, Effect.components]) rfl
    have hlt := st.hr13Lt (by rw [hpc]; decide)
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    have p0' : Pipe0Slot u id0 fd0 := p0.of_store_list m (selected_of_solo_prep st.solo) ext (fun j hj x hx => by
      simp only [prepRow4032d8, DeadlinesGateSite.ofModels, movM8Imm8RexEffect, storeEffect, storeAddrAt,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
      exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .r13) (disp := 0x1e0) (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj)
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow4032d8, DeadlinesGateSite.ofModels, movM8Imm8RexEffect, storeEffect, Effect.components]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4032d8, DeadlinesGateSite.ofModels, movM8Imm8RexEffect, storeEffect, Effect.components]) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow4032d8, DeadlinesGateSite.ofModels, movM8Imm8RexEffect, storeEffect, Effect.components]) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (by rw [ext]), p0'⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032e1 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032e1 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => by rw [ur13]; omega),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032e1 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x4032e1: inc r13
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow4032e1 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x4032e4 := holds.rip
    have hlt := st.hr13Lt (by rw [hpc]; decide)
    have ur13Le : (u.regValue .r13).toNat ≤ 0x3fe := by
      have hw : u.regValue .r13 = s.regValue .r13 + 1 := holds.writes
      rw [hw, BitVec.toNat_add]; change ((s.regValue .r13).toNat + 1) % 2^64 ≤ _; omega
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow4032e1, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow4032e1, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow4032e1, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032e4 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => ur13Le),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032e4 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x4032e4 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · exact .inl (.f2 (f2_carry_r13 prepRow4032e4 0x4032eb inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow4032e4, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow4032e4, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow4032e4, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow4032e4, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x4032eb : BitVec 64) ∈ _) p) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow4032eb 0x4032ed inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow4032eb, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow4032eb, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow4032eb, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow4032eb, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x4032ed : BitVec 64) ∈ _) p) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow4032ed 0x4032f1 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow4032ed, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow4032ed, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow4032ed, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow4032ed, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x4032f1 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow4032f1 0x4032f4 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow4032f1, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow4032f1, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow4032f1, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow4032f1, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x4032f4 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow4032f4 0x4032fa inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow4032f4, DeadlinesGateSite.ofModels]) (by simp [prepRow4032f4, DeadlinesGateSite.ofModels])
      (by simp [prepRow4032f4, DeadlinesGateSite.ofModels]) (by simp [prepRow4032f4, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x4032fa : BitVec 64) ∈ _) p) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow4032fa 0x4032fd inv inv' st hpc
      rfl rfl (by decide +kernel)
      (by simp [prepRow4032fa, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow4032fa, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow4032fa, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow4032fa, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x4032fd : BitVec 64) ∈ _) p) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow4032fd 0x403300 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow4032fd, DeadlinesGateSite.ofModels]) (by simp [prepRow4032fd, DeadlinesGateSite.ofModels])
      (by simp [prepRow4032fd, DeadlinesGateSite.ofModels]) (by simp [prepRow4032fd, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x403300 : BitVec 64) ∈ _) p) step))

private theorem format2_run_step_b {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format2State h s) (hin : s.RIP ∈ ([0x403300, 0x403302, 0x403305, 0x403307, 0x40330c, 0x403310, 0x403317, 0x40331d, 0x403325, 0x403327, 0x40332b, 0x40332e] : List (BitVec 64)))
    (step : Engine.step P s (.run i) = .next u es) :
    FormatStage (h ++ [⟨s, .run i, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) ∨
      (Solo pid1 u ∧ NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧
        u.RIP = 0x403370 ∧ u.regValue .rbx = 0x44e040 ∧ u.regValue .rsp = 0x4479d0 ∧
        u.regValue .r12 = 0x447bb0 ∧ 1 ≤ (u.regValue .r13).toNat ∧ (u.regValue .r13).toNat ≤ 0x3fe ∧
        ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, es⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0 ∧
          u.regValue .rbp = BitVec.ofNat 64 fd0) := by
  have m := inv.endpoint.refined.machine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · -- 0x403300: je 0x403347 (fallthrough 0x403302)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc8_exact_step 4 0x45 m (selected_of_solo_prep st.solo) hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    have hp3' : ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, []⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0 :=
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
    have urbx : u.regValue .rbx = 0x44e040 := by simp [State.regValue, gprs]; exact st.rbx
    have ursp : u.regValue .rsp = 0x4479d0 := by simp [State.regValue, gprs]; exact st.rsp
    have ur12 : u.regValue .r12 = 0x447bb0 := by simp [State.regValue, gprs]; exact st.r12
    have hr13 : (u.regValue .r13).toNat ≤ 0x3fe := by have h13 : u.regValue .r13 = s.regValue .r13 := (by simp [State.regValue, gprs]); rw [h13]; exact st.hr13Le (by rw [hpc]; decide)
    rcases dest with ⟨_, taken⟩ | ⟨_, fall⟩
    · have urip : u.RIP = 0x403347 := taken.trans (by decide)
      left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide, urbx, ursp, ur12, hp3',
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403347 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p), (fun _ => hr13),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403347 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403347 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
    · have urip : u.RIP = 0x403302 := fall.trans (by decide)
      left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide, urbx, ursp, ur12, hp3',
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403302 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p), (fun _ => hr13),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403302 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403302 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
  · exact .inl (.f2 (f2_carry_r13 prepRow403302 0x403305 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow403302, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow403302, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow403302, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow403302, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x403305 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow403305 0x403307 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow403305, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow403305, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow403305, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow403305, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x403307 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow403307 0x40330c inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow403307, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow403307, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow403307, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow403307, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x40330c : BitVec 64) ∈ _) p) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow40330c 0x403310 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow40330c, DeadlinesGateSite.ofModels]) (by simp [prepRow40330c, DeadlinesGateSite.ofModels])
      (by simp [prepRow40330c, DeadlinesGateSite.ofModels]) (by simp [prepRow40330c, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x403310 : BitVec 64) ∈ _) p) step))
  · -- 0x403310: cmp r13, 0x3fe
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403310 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403317 := holds.rip
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403310, DeadlinesGateSite.ofModels]) rfl
    have hzf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r13 == (0x3fe : BitVec 32).signExtend 64) :=
      (cmpSpec_flags holds.flags).2
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403310, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403310, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow403310, DeadlinesGateSite.ofModels]) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403317 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => ur13 ▸ st.hr13Le (by rw [hpc]; decide)),
      (fun _ => by change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (u.regValue .r13 == 0x3fe); rw [hzf, ur13]; rfl),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403317 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403317 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403317: je 0x405df7 (fallthrough 0x40331d)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc32_exact_step 4 0x2ada m (selected_of_solo_prep st.solo) hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    rcases dest with ⟨_, taken⟩ | ⟨hf0, fall⟩
    · have urip : u.RIP = 0x405df7 := taken.trans (by decide)
      exact .inr (.inl ⟨st.nf.of_keep sc, selected_of_solo_prep su, by rw [urip]; decide⟩)
    · have urip : u.RIP = 0x40331d := fall.trans (by decide)
      have hne : s.regValue .r13 ≠ 0x3fe := by
        intro heq
        have hc := st.h317 hpc
        simp only [heq, beq_self_eq_true, condHolds] at hc hf0; rw [hf0] at hc; cases hc
      have hle := st.hr13Le (by rw [hpc]; decide)
      have hneNat : (s.regValue .r13).toNat ≠ 0x3fe := fun hn =>
        hne (BitVec.eq_of_toNat_eq (by rw [hn]; decide))
      obtain ⟨id0, fd0, ps, p0⟩ := st.p3
      left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        by simp [State.regValue, gprs]; exact st.r12,
        ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40331d : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40331d : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun _ => by have hr13 : u.regValue .r13 = s.regValue .r13 := (by simp [State.regValue, gprs]); rw [hr13]; omega),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40331d : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
  · exact .inl (.f2 (f2_carry_r13 prepRow40331d 0x403325 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow40331d, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow40331d, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow40331d, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow40331d, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x403325 : BitVec 64) ∈ _) p)
      (fun _ => st.hr13Lt (by rw [hpc]; decide)) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow403325 0x403327 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow403325, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow403325, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow403325, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow403325, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x403327 : BitVec 64) ∈ _) p)
      (fun _ => st.hr13Lt (by rw [hpc]; decide)) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow403327 0x40332b inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow403327, DeadlinesGateSite.ofModels]) (by simp [prepRow403327, DeadlinesGateSite.ofModels])
      (by simp [prepRow403327, DeadlinesGateSite.ofModels]) (by simp [prepRow403327, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x40332b : BitVec 64) ∈ _) p)
      (fun _ => st.hr13Lt (by rw [hpc]; decide)) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow40332b 0x40332e inv inv' st hpc
      rfl rfl (by decide +kernel)
      (by simp [prepRow40332b, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow40332b, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow40332b, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow40332b, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x40332e : BitVec 64) ∈ _) p)
      (fun _ => st.hr13Lt (by rw [hpc]; decide)) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow40332e 0x403331 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow40332e, DeadlinesGateSite.ofModels]) (by simp [prepRow40332e, DeadlinesGateSite.ofModels])
      (by simp [prepRow40332e, DeadlinesGateSite.ofModels]) (by simp [prepRow40332e, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x403331 : BitVec 64) ∈ _) p)
      (fun _ => st.hr13Lt (by rw [hpc]; decide)) step))

private theorem format2_run_step_c {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format2State h s) (hin : s.RIP ∈ ([0x403331, 0x403334, 0x40333c, 0x40333f, 0x403342, 0x403345, 0x403347, 0x40334e, 0x403354, 0x40335d, 0x403360, 0x403367] : List (BitVec 64)))
    (step : Engine.step P s (.run i) = .next u es) :
    FormatStage (h ++ [⟨s, .run i, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) ∨
      (Solo pid1 u ∧ NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧
        u.RIP = 0x403370 ∧ u.regValue .rbx = 0x44e040 ∧ u.regValue .rsp = 0x4479d0 ∧
        u.regValue .r12 = 0x447bb0 ∧ 1 ≤ (u.regValue .r13).toNat ∧ (u.regValue .r13).toNat ≤ 0x3fe ∧
        ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, es⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0 ∧
          u.regValue .rbp = BitVec.ofNat 64 fd0) := by
  have m := inv.endpoint.refined.machine
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc | hpc
  · exact .inl (.f2 (f2_carry_r13 prepRow403331 0x403334 inv inv' st hpc
      rfl rfl (by decide +kernel)
      (by simp [prepRow403331, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow403331, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow403331, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by simp [prepRow403331, DeadlinesGateSite.ofModels, atFlags]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p => by cases (by decide : ¬ (0x403334 : BitVec 64) ∈ _) p)
      (fun _ => st.hr13Lt (by rw [hpc]; decide)) step))
  · -- 0x403334: mov [rsp+r13+0x1e0], sil
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_store_step prepRow403334 m st.solo hpc (by decide +kernel) step
    have urip : u.RIP = 0x40333c := holds.rip
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403334, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl
    have hlt := st.hr13Lt (by rw [hpc]; decide)
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    have p0' : Pipe0Slot u id0 fd0 := p0.of_store_list m (selected_of_solo_prep st.solo) ext (fun j hj x hx => by
      simp only [prepRow403334, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
      exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .r13) (disp := 0x1e0) (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj)
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403334, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403334, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow403334, DeadlinesGateSite.ofModels, movM8R8Effect, storeEffect, Effect.components]) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (by rw [ext]), p0'⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40333c : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40333c : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => by rw [ur13]; omega),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40333c : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x40333c: inc r13
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow40333c m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x40333f := holds.rip
    have hlt := st.hr13Lt (by rw [hpc]; decide)
    have ur13Le : (u.regValue .r13).toNat ≤ 0x3fe := by
      have hw : u.regValue .r13 = s.regValue .r13 + 1 := holds.writes
      rw [hw, BitVec.toNat_add]; change ((s.regValue .r13).toNat + 1) % 2^64 ≤ _; omega
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow40333c, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow40333c, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow40333c, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40333f : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => ur13Le),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40333f : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40333f : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · exact .inl (.f2 (f2_carry_r13 prepRow40333f 0x403342 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow40333f, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow40333f, DeadlinesGateSite.ofModels]; decide)
      (by simp [prepRow40333f, DeadlinesGateSite.ofModels]; decide) (by simp [prepRow40333f, DeadlinesGateSite.ofModels]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x403342 : BitVec 64) ∈ _) p) step))
  · exact .inl (.f2 (f2_carry_r13 prepRow403342 0x403345 inv inv' st hpc rfl rfl (by decide +kernel)
      (by simp [prepRow403342, DeadlinesGateSite.ofModels]) (by simp [prepRow403342, DeadlinesGateSite.ofModels])
      (by simp [prepRow403342, DeadlinesGateSite.ofModels]) (by simp [prepRow403342, DeadlinesGateSite.ofModels])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => st.hr13Le (by rw [hpc]; decide))
      (fun p => by cases (by decide : ¬ (0x403345 : BitVec 64) ∈ _) p) step))
  · -- 0x403345: jne 0x403310 (fallthrough 0x403347)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc8_exact_step 5 0xc9 m (selected_of_solo_prep st.solo) hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    have hp3' : ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, []⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0 :=
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩
    have urbx : u.regValue .rbx = 0x44e040 := by simp [State.regValue, gprs]; exact st.rbx
    have ursp : u.regValue .rsp = 0x4479d0 := by simp [State.regValue, gprs]; exact st.rsp
    have ur12 : u.regValue .r12 = 0x447bb0 := by simp [State.regValue, gprs]; exact st.r12
    have hr13 : (u.regValue .r13).toNat ≤ 0x3fe := by have h13 : u.regValue .r13 = s.regValue .r13 := (by simp [State.regValue, gprs]); rw [h13]; exact st.hr13Le (by rw [hpc]; decide)
    rcases dest with ⟨_, taken⟩ | ⟨_, fall⟩
    · have urip : u.RIP = 0x403310 := taken.trans (by decide)
      left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide, urbx, ursp, ur12, hp3',
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403310 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p), (fun _ => hr13),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403310 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403310 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
    · have urip : u.RIP = 0x403347 := fall.trans (by decide)
      left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide, urbx, ursp, ur12, hp3',
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403347 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p), (fun _ => hr13),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403347 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403347 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403347: cmp r13, 0x3fe
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403347 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x40334e := holds.rip
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403347, DeadlinesGateSite.ofModels]) rfl
    have hcf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .r13).toNat < ((0x3fe : BitVec 32).signExtend 64).toNat) :=
      (cmpSpec_flags holds.flags).1
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403347, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403347, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow403347, DeadlinesGateSite.ofModels]) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40334e : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => ur13 ▸ st.hr13Le (by rw [hpc]; decide)),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40334e : BitVec 64) ∈ _) p),
      (fun _ => by change (!(StatusFlags.ofRFLAGS u.RFLAGS).CF) = _; rw [hcf, ur13]; rfl),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40334e : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x40334e: jae 0x405e01 (fallthrough 0x403354)
    obtain ⟨ext, gprs, _, sc, rfl, dest⟩ :=
      jcc32_exact_step 3 0x2aad m (selected_of_solo_prep st.solo) hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) step
    have su : Solo pid1 u := st.solo.of_tables (by unfold KernelTables; rw [ext])
    rcases dest with ⟨_, taken⟩ | ⟨hf0, fall⟩
    · have urip : u.RIP = 0x405e01 := taken.trans (by decide)
      exact .inr (.inl ⟨st.nf.of_keep sc, selected_of_solo_prep su, by rw [urip]; decide⟩)
    · have urip : u.RIP = 0x403354 := fall.trans (by decide)
      have hlt : (s.regValue .r13).toNat < 0x3fe := by
        have hc := st.h34e hpc; simp only [condHolds] at hc hf0; rw [hf0] at hc; simpa using hc
      obtain ⟨id0, fd0, ps, p0⟩ := st.p3
      left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
        by simp [State.regValue, gprs]; exact st.rbx,
        by simp [State.regValue, gprs]; exact st.rsp,
        by simp [State.regValue, gprs]; exact st.r12,
        ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403354 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403354 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p),
        (fun _ => by have hr13 : u.regValue .r13 = s.regValue .r13 := (by simp [State.regValue, gprs]); rw [hr13]; exact hlt),
        (fun p => by rw [urip] at p; cases p),
        (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403354 : BitVec 64) ∈ _) p),
        (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403354: mov byte [rsp+r13+0x1e0], 0xa
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_store_step prepRow403354 m st.solo hpc (by decide +kernel) step
    have urip : u.RIP = 0x40335d := holds.rip
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403354, DeadlinesGateSite.ofModels, movM8Imm8RexEffect, storeEffect, Effect.components]) rfl
    have hlt := st.hr13Lt (by rw [hpc]; decide)
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    have p0' : Pipe0Slot u id0 fd0 := p0.of_store_list m (selected_of_solo_prep st.solo) ext (fun j hj x hx => by
      simp only [prepRow403354, DeadlinesGateSite.ofModels, movM8Imm8RexEffect, storeEffect, storeAddrAt,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, AddrMode.addr, Disp.value, AddrMode.reg64] at hx
      exact stack_buf_byte_away hx (rspVal := s.regValue .rsp) (idx := s.regValue .r13) (disp := 0x1e0) (by simp [State.regValue, Syntax.Reg.fin, gprIndex]; rfl) st.rsp (by omega) (by omega) hj)
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403354, DeadlinesGateSite.ofModels, movM8Imm8RexEffect, storeEffect, Effect.components]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403354, DeadlinesGateSite.ofModels, movM8Imm8RexEffect, storeEffect, Effect.components]) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow403354, DeadlinesGateSite.ofModels, movM8Imm8RexEffect, storeEffect, Effect.components]) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (by rw [ext]), p0'⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40335d : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40335d : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => by rw [ur13]; exact hlt),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x40335d : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x40335d: inc r13 -> 1 ≤ r13 ≤ 0x3fe
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow40335d m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403360 := holds.rip
    have hlt := st.hr13Lt (by rw [hpc]; decide)
    have ur13Nat : (u.regValue .r13).toNat = (s.regValue .r13).toNat + 1 := by
      have hw : u.regValue .r13 = s.regValue .r13 + 1 := holds.writes
      rw [hw, BitVec.toNat_add]; change ((s.regValue .r13).toNat + 1) % 2^64 = _; omega
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow40335d, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow40335d, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow40335d, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      ⟨id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403360 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403360 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403360 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => ⟨by omega, by omega⟩),
      (fun p => by rw [urip] at p; cases p)⟩
  · -- 0x403360: movsxd rbp, dword [rbx+0x3044]
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403360 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403367 := holds.rip
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403360, DeadlinesGateSite.ofModels]; decide) rfl
    obtain ⟨id0, fd0, ps, p0⟩ := st.p3
    have hload : memLoad s.external (s.regValue .rbx + (0x3044 : BitVec 32).signExtend 64) 32 = BitVec.ofNat 32 fd0 := by
      have haddr : s.regValue .rbx + (0x3044 : BitVec 32).signExtend 64 = 0x451084 := by rw [st.rbx]; decide
      rw [haddr]
      exact p0.toClose.memLoad32 (selected_of_solo_prep st.solo)
    have urbp : u.regValue .rbp = BitVec.ofNat 64 fd0 := by
      have hw : u.regValue .rbp = (memLoad s.external (s.regValue .rbx + (0x3044 : BitVec 32).signExtend 64) 32).signExtend 64 := holds.writes
      rw [hw, hload]
      exact (fd0_signExtend64 p0.fd0Lt).1
    have ps' := ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext)
    have p0' := p0.of_external_eq ext
    left; exact .f2 ⟨su, st.nf.of_keep sc, by rw [urip]; decide,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403360, DeadlinesGateSite.ofModels]; decide) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403360, DeadlinesGateSite.ofModels]; decide) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow403360, DeadlinesGateSite.ofModels]; decide) rfl) st.r12,
      ⟨id0, fd0, ps', p0'⟩,
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403367 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403367 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun p => by rw [urip] at p; cases (by decide : ¬ (0x403367 : BitVec 64) ∈ _) p),
      (fun p => by rw [urip] at p; cases p),
      (fun _ => ur13 ▸ st.h360 (by rw [hpc]; decide)),
      (fun _ => ⟨id0, fd0, ps', p0', urbp⟩)⟩
  · -- 0x403367: nop -> 0x403370
    obtain ⟨holds, su, ext, sc, rfl⟩ := prep_pure_step prepRow403367 m st.solo hpc rfl (by decide +kernel) step
    have urip : u.RIP = 0x403370 := holds.rip
    have ur13 : u.regValue .r13 = s.regValue .r13 :=
      holds.agrees.agree (.reg 13) (by simp [prepRow403367, DeadlinesGateSite.ofModels]) rfl
    obtain ⟨hge1, hle⟩ := st.h360 (by rw [hpc]; decide)
    obtain ⟨id0, fd0, ps, p0, hbp⟩ := st.h367 hpc
    exact .inr (.inr ⟨su, st.nf.of_keep sc, urip,
      Eq.trans (holds.agrees.agree (.reg 3) (by simp [prepRow403367, DeadlinesGateSite.ofModels]) rfl) st.rbx,
      Eq.trans (holds.agrees.agree (.reg 4) (by simp [prepRow403367, DeadlinesGateSite.ofModels]) rfl) st.rsp,
      Eq.trans (holds.agrees.agree (.reg 12) (by simp [prepRow403367, DeadlinesGateSite.ofModels]) rfl) st.r12,
      by rw [ur13]; exact hge1, by rw [ur13]; exact hle,
      id0, fd0, ps.of_silent inv' rfl (congrArg (·.drivers.nsmRequests) ext), p0.of_external_eq ext,
      Eq.trans (holds.agrees.agree (.reg 5) (by simp [prepRow403367, DeadlinesGateSite.ofModels]) rfl) hbp⟩)

private theorem format2_run_step {h s w i u w' es}
    (inv : Invariant installed h s w) (inv' : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (st : Format2State h s) (step : Engine.step P s (.run i) = .next u es) :
    FormatStage (h ++ [⟨s, .run i, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) ∨
      (Solo pid1 u ∧ NoPrepFrames (h ++ [⟨s, .run i, u, es⟩]) ∧
        u.RIP = 0x403370 ∧ u.regValue .rbx = 0x44e040 ∧ u.regValue .rsp = 0x4479d0 ∧
        u.regValue .r12 = 0x447bb0 ∧ 1 ≤ (u.regValue .r13).toNat ∧ (u.regValue .r13).toNat ≤ 0x3fe ∧
        ∃ id0 fd0, PipesState (h ++ [⟨s, .run i, u, es⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0 ∧
          u.regValue .rbp = BitVec.ofNat 64 fd0) := by
  have hsplit : ∀ pc ∈ format2PCs,
      pc ∈ ([0x4032c7, 0x4032cb, 0x4032d2, 0x4032d8, 0x4032e1, 0x4032e4, 0x4032eb, 0x4032ed, 0x4032f1, 0x4032f4, 0x4032fa, 0x4032fd] : List (BitVec 64)) ∨
      pc ∈ ([0x403300, 0x403302, 0x403305, 0x403307, 0x40330c, 0x403310, 0x403317, 0x40331d, 0x403325, 0x403327, 0x40332b, 0x40332e] : List (BitVec 64)) ∨
      pc ∈ ([0x403331, 0x403334, 0x40333c, 0x40333f, 0x403342, 0x403345, 0x403347, 0x40334e, 0x403354, 0x40335d, 0x403360, 0x403367] : List (BitVec 64)) := by
    intro pc hp; simp only [format2PCs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rcases hsplit _ st.inPCs with ha | hb | hc
  · exact format2_run_step_a inv inv' st ha step
  · exact format2_run_step_b inv inv' st hb step
  · exact format2_run_step_c inv inv' st hc step

/-- Advance `FormatStage` across any accepted decision `d`. -/
theorem formatStage_step {h s w d u w' es}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (inv' : Invariant installed (h ++ [⟨s, d, u, es⟩]) u w')
    (st : FormatStage h s) (step : Engine.step P s d = .next u es) :
    FormatStage (h ++ [⟨s, d, u, es⟩]) u ∨
      (NoPrepFrames (h ++ [⟨s, d, u, es⟩]) ∧ Control.selected u ∧
        u.RIP ∈ ([0x405df7, 0x405e01] : List (BitVec 64))) ∨
      (Solo pid1 u ∧ NoPrepFrames (h ++ [⟨s, d, u, es⟩]) ∧
        u.RIP = 0x403370 ∧ u.regValue .rbx = 0x44e040 ∧ u.regValue .rsp = 0x4479d0 ∧
        u.regValue .r12 = 0x447bb0 ∧ 1 ≤ (u.regValue .r13).toNat ∧ (u.regValue .r13).toNat ≤ 0x3fe ∧
        ∃ id0 fd0, PipesState (h ++ [⟨s, d, u, es⟩]) 3 id0 ∧ Pipe0Slot u id0 fd0 ∧
          u.regValue .rbp = BitVec.ofNat 64 fd0) := by
  cases st with
  | f1 s1 =>
    cases d with
    | run i =>
      rcases format1_run_step inv inv' s1 step with h1 | h2
      · exact .inl h1
      · exact .inr (.inl h2)
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi s1.solo (by intro _ h; cases h) step
      exact .inl (formatStage_quiet inv' qv nc sc (.f1 s1))
  | f2 s2 =>
    cases d with
    | run i => exact format2_run_step inv inv' s2 step
    | _ =>
      obtain ⟨qv, nc, sc⟩ := nonrun_solo_silent_prep mi s2.solo (by intro _ h; cases h) step
      exact .inl (formatStage_quiet inv' qv nc sc (.f2 s2))

end ProvableZdr.Gate.Proof.Launch

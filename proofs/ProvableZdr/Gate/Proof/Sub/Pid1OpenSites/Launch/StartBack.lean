import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartCrypto

/-! # Regions of the REQ/END walk

`Region g base h s` says where PID 1 is between the REQ/END entry `0x400e89` and the `je` at
`0x400eaf`, with the call frames above `base` and the data the walk carries there:

* the front path (`Front g j s`) to the AES call, split by call depth (`head`, `recd`, `arm`);
* inside the call (`CryptoData`);
* `gate_phase` after the call (`PhaseData`): the status test, the accepted arm, the failed arm and
  the epilogue;
* `record_phase` after `gate_phase` returns (`BackData`) and inside `wipe_images` (`WipeData`);
* `gate_main` after `record_phase` returns (`TailData`), where the `je` at `0x400eaf` falls through
  only for a REQ whose frame opened.

Each step of PID 1 keeps a region (`region_run`); a step of the environment keeps it too
(`region_view`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge Census WriteCensus
open Receive

local instance instStartBackBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

/-! ### States that agree on what PID 1 sees -/

structure Same (s u : KernelState) : Prop where
  regs : ∀ r : Syntax.Reg, u.regValue r = s.regValue r
  rip : u.RIP = s.RIP
  rflags : u.RFLAGS = s.RFLAGS
  bytes : ∀ a, Control.gateByte u a = Control.gateByte s a

theorem same_of_view {s u : KernelState} (v : SameProcessView s u) : Same s u where
  regs r := (congrArg (fun c : KernelState => c.regValue r) v.cpu).trans rfl
  rip := (congrArg (·.RIP) v.cpu).trans rfl
  rflags := (congrArg (·.RFLAGS) v.cpu).trans rfl
  -- Copy of `Receive.gateByte_of_sameView` (private, `WeightsControl`).
  bytes a := by
    unfold Control.gateByte
    simp only [KernelData.task?, KernelData.space?, v.tasks, v.spaces, v.backing]

theorem Slot.same {g : Ghost} {s u : KernelState} (sm : Same s u) (sl : Slot g s) : Slot g u :=
  sl.step fun a _ _ => sm.bytes a

theorem flags_same {s u : KernelState} (sm : Same s u) : flags u = flags s := by
  simp only [flags, sm.rflags]

theorem Front.same {g : Ghost} {j : Nat} {s u : KernelState} (sm : Same s u) (f : Front g j s) :
    Front g j u := by
  have fl := flags_same sm
  refine ⟨fun x mem lo hi => (sm.regs _).trans (f.regs x mem lo hi), f.snap.step fun a _ _ => sm.bytes a,
    fun hj => (f.slot hj).same sm, fun a b => by rw [sm.regs]; exact f.rdx a b,
    fun a b => by simp only [sm.regs]; exact f.ax a b, fun hj => by rw [fl]; exact f.ja hj, fun k2 => ?_⟩
  have fr := f.req k2
  exact ⟨fun x mem lo hi => (sm.regs _).trans (fr.regs x mem lo hi), fun a b => by rw [fl]; exact fr.zf0 a b,
    fun a b => fr.check a (by rw [fl] at b; exact b), fr.counter, fun a => by rw [fl]; exact fr.zf1 a,
    fun a => (fr.lo a).step fun x _ _ => sm.bytes x, fun a => (fr.hi a).step fun x _ _ => sm.bytes x⟩

/-! ### Data after the AES call -/

/-- `gate_phase` after the AES call: the open result reaches `%rax`'s sign. -/
def PhaseData (g : Ghost) (s : KernelState) : Prop :=
  (s.RIP = 0x40125b → Slot g s ∧ (g.K2 → success s → g.ok)) ∧
  (s.RIP = 0x40125d → Slot g s ∧ (g.K2 → condHolds 4 (flags s) = true → g.ok)) ∧
  (s.RIP ∈ okPCs → Slot g s ∧ g.Good) ∧
  (s.RIP ∈ epiPCs → (s.regValue .rax).msb = true ∨ (Slot g s ∧ g.Good))

/-- `record_phase` after `gate_phase` returns: `pop %r12` restores the entry's `%r12`. -/
def BackData (g : Ghost) (s : KernelState) : Prop :=
  ((s.RIP = 0x400025 ∨ s.RIP = 0x400028) → (s.regValue .rax).msb = true ∨ (Slot g s ∧ g.Good)) ∧
  ((s.RIP = 0x40002a ∨ s.RIP = 0x400046) →
    (s.regValue .rax).msb = true ∨ (s.regValue .r12 = g.r0 ∧ g.Good)) ∧
  (s.RIP ∈ midPCs → (s.regValue .r11).msb = true ∨ (s.regValue .r12 = g.r0 ∧ g.Good))

/-- Inside `wipe_images`: the status waits in `%r11`. -/
def WipeData (g : Ghost) (s : KernelState) : Prop :=
  (s.regValue .r11).msb = true ∨ (s.regValue .r12 = g.r0 ∧ g.Good)

/-- `gate_main` after `record_phase` returns. -/
def TailData (g : Ghost) (s : KernelState) : Prop :=
  (s.RIP = 0x400ea2 → (s.regValue .rax).msb = true ∨ (s.regValue .r12 = g.r0 ∧ g.Good)) ∧
  (s.RIP = 0x400ea5 → condHolds 8 (flags s) = false → s.regValue .r12 = g.r0 ∧ g.Good) ∧
  (s.RIP = 0x400eab → s.regValue .r12 = g.r0 ∧ g.Good) ∧
  (s.RIP = 0x400eaf → condHolds 4 (flags s) = false → g.K2 ∧ g.ok)

theorem PhaseData.same {g : Ghost} {s u : KernelState} (sm : Same s u) (d : PhaseData g s) :
    PhaseData g u := by
  have fl := flags_same sm
  obtain ⟨d1, d2, d3, d4⟩ := d
  refine ⟨fun ip => ?_, fun ip => ?_, fun ip => ?_, fun ip => ?_⟩
  · obtain ⟨sl, gd⟩ := d1 (sm.rip.symm.trans ip)
    exact ⟨sl.same sm, fun k2 sc => gd k2 (by unfold success at sc ⊢; rw [sm.regs] at sc; exact sc)⟩
  · obtain ⟨sl, gd⟩ := d2 (sm.rip.symm.trans ip)
    exact ⟨sl.same sm, fun k2 z => gd k2 (by rw [fl] at z; exact z)⟩
  · obtain ⟨sl, gd⟩ := d3 (by rw [← sm.rip]; exact ip)
    exact ⟨sl.same sm, gd⟩
  · rcases d4 (by rw [← sm.rip]; exact ip) with neg | ⟨sl, gd⟩
    · exact .inl (by rw [sm.regs]; exact neg)
    · exact .inr ⟨sl.same sm, gd⟩

theorem BackData.same {g : Ghost} {s u : KernelState} (sm : Same s u) (d : BackData g s) :
    BackData g u := by
  obtain ⟨d1, d2, d3⟩ := d
  refine ⟨fun ip => ?_, fun ip => ?_, fun ip => ?_⟩
  · rcases d1 (by rw [← sm.rip]; exact ip) with neg | ⟨sl, gd⟩
    · exact .inl (by rw [sm.regs]; exact neg)
    · exact .inr ⟨sl.same sm, gd⟩
  · rcases d2 (by rw [← sm.rip]; exact ip) with neg | ⟨r12, gd⟩
    · exact .inl (by rw [sm.regs]; exact neg)
    · exact .inr ⟨by rw [sm.regs]; exact r12, gd⟩
  · rcases d3 (by rw [← sm.rip]; exact ip) with neg | ⟨r12, gd⟩
    · exact .inl (by rw [sm.regs]; exact neg)
    · exact .inr ⟨by rw [sm.regs]; exact r12, gd⟩

theorem WipeData.same {g : Ghost} {s u : KernelState} (sm : Same s u) (d : WipeData g s) :
    WipeData g u := by
  unfold WipeData; simp only [sm.regs]; exact d

theorem TailData.same {g : Ghost} {s u : KernelState} (sm : Same s u) (d : TailData g s) :
    TailData g u := by
  unfold TailData; simp only [sm.regs, sm.rip, flags_same sm]; exact d

/-! ### Building the data at a known PC -/

/-! PC-list facts are checked on `Nat` lists: kernel `decide` on `BitVec 64` lists is far slower. -/

theorem nat_not_mem {l : List (BitVec 64)} {x : BitVec 64}
    (h : (l.map BitVec.toNat).contains x.toNat = false) : x ∉ l := by
  intro hm
  have := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := BitVec.toNat) hm)
  rw [this] at h; cases h

theorem rip_not_mem {s : KernelState} {x : BitVec 64} {l : List (BitVec 64)} (ip : s.RIP = x)
    (h : (l.map BitVec.toNat).contains x.toNat = false) : s.RIP ∉ l := by
  rw [ip]; exact nat_not_mem h

theorem rip_mem {s : KernelState} {x : BitVec 64} {l : List (BitVec 64)} (ip : s.RIP = x)
    (h : (l.map BitVec.toNat).contains x.toNat = true) : s.RIP ∈ l := by
  rw [ip]; exact mem_of_nat_contains h

theorem all_nat {l : List (BitVec 64)} {p : Nat → Bool} (h : (l.map BitVec.toNat).all p = true)
    {x : BitVec 64} (mem : x ∈ l) : p x.toNat = true :=
  List.all_eq_true.mp h _ (List.mem_map_of_mem (f := BitVec.toNat) mem)

theorem ne_of_nat {x : BitVec 64} {n : Nat} (h : (x.toNat != n) = true) (lt : n < 2^64) :
    x ≠ BitVec.ofNat 64 n := by
  rintro rfl
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at h

theorem not_in_of {l : List (BitVec 64)} {x : BitVec 64}
    (h : (!(l.map BitVec.toNat).contains x.toNat) = true) : x ∉ l :=
  nat_not_mem (by simpa using h)

set_option maxRecDepth 16384 in
theorem ok_not_epi_nat :
    (okPCs.map BitVec.toNat).all (fun n => !(epiPCs.map BitVec.toNat).contains n) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem epi_not_ok_nat :
    (epiPCs.map BitVec.toNat).all (fun n => !(okPCs.map BitVec.toNat).contains n) = true := by
  decide +kernel

theorem ok_not_epi {x : BitVec 64} (mem : x ∈ okPCs) : x ∉ epiPCs := not_in_of (all_nat ok_not_epi_nat mem)
theorem epi_not_ok {x : BitVec 64} (mem : x ∈ epiPCs) : x ∉ okPCs := not_in_of (all_nat epi_not_ok_nat mem)

theorem PhaseData.at5b {g : Ghost} {s : KernelState} (ip : s.RIP = 0x40125b) (sl : Slot g s)
    (gd : g.K2 → success s → g.ok) : PhaseData g s :=
  ⟨fun _ => ⟨sl, gd⟩, fun h => absurd (ip.symm.trans h) (by decide),
    fun h => absurd h (rip_not_mem ip (by decide +kernel)),
    fun h => absurd h (rip_not_mem ip (by decide +kernel))⟩

theorem PhaseData.at5d {g : Ghost} {s : KernelState} (ip : s.RIP = 0x40125d) (sl : Slot g s)
    (gd : g.K2 → condHolds 4 (flags s) = true → g.ok) : PhaseData g s :=
  ⟨fun h => absurd (ip.symm.trans h) (by decide), fun _ => ⟨sl, gd⟩,
    fun h => absurd h (rip_not_mem ip (by decide +kernel)),
    fun h => absurd h (rip_not_mem ip (by decide +kernel))⟩

set_option maxRecDepth 16384 in
theorem ok_nat :
    (okPCs.map BitVec.toNat).all (fun n => n != 0x40125b && n != 0x40125d) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem epi_nat :
    (epiPCs.map BitVec.toNat).all (fun n => n != 0x40125b && n != 0x40125d) = true := by decide +kernel

theorem PhaseData.ok {g : Ghost} {s : KernelState} (ip : s.RIP ∈ okPCs) (sl : Slot g s) (gd : g.Good) :
    PhaseData g s := by
  have t := all_nat ok_nat ip
  simp only [Bool.and_eq_true] at t
  exact ⟨fun h => absurd h (ne_of_nat t.1 (by decide)), fun h => absurd h (ne_of_nat t.2 (by decide)),
    fun _ => ⟨sl, gd⟩, fun h => absurd h (ok_not_epi ip)⟩

theorem PhaseData.epi {g : Ghost} {s : KernelState} (ip : s.RIP ∈ epiPCs)
    (x : (s.regValue .rax).msb = true ∨ (Slot g s ∧ g.Good)) : PhaseData g s := by
  have t := all_nat epi_nat ip
  simp only [Bool.and_eq_true] at t
  exact ⟨fun h => absurd h (ne_of_nat t.1 (by decide)), fun h => absurd h (ne_of_nat t.2 (by decide)),
    fun h => absurd h (epi_not_ok ip), fun _ => x⟩

set_option maxRecDepth 16384 in
theorem none_nat :
    ((failPCs ++ slicePCs).map BitVec.toNat).all (fun n => n != 0x40125b && n != 0x40125d &&
      !(okPCs.map BitVec.toNat).contains n && !(epiPCs.map BitVec.toNat).contains n) = true := by
  decide +kernel

theorem PhaseData.none {g : Ghost} {s : KernelState} (ip : s.RIP ∈ failPCs ∨ s.RIP ∈ slicePCs) :
    PhaseData g s := by
  have t := all_nat none_nat (List.mem_append.mpr ip)
  simp only [Bool.and_eq_true] at t
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := t
  exact ⟨fun h => absurd h (ne_of_nat n1 (by decide)), fun h => absurd h (ne_of_nat n2 (by decide)),
    fun h => absurd h (not_in_of n3), fun h => absurd h (not_in_of n4)⟩

theorem BackData.at25 {g : Ghost} {s : KernelState} (ip : s.RIP = 0x400025 ∨ s.RIP = 0x400028)
    (x : (s.regValue .rax).msb = true ∨ (Slot g s ∧ g.Good)) : BackData g s := by
  refine ⟨fun _ => x, fun h => ?_, fun h => ?_⟩
  · rcases ip with e | e <;> rcases h with f | f <;> rw [e] at f <;> exact absurd f (by decide)
  · rcases ip with e | e
    · exact absurd h (rip_not_mem e (by decide +kernel))
    · exact absurd h (rip_not_mem e (by decide +kernel))

theorem BackData.at2a {g : Ghost} {s : KernelState} (ip : s.RIP = 0x40002a ∨ s.RIP = 0x400046)
    (x : (s.regValue .rax).msb = true ∨ (s.regValue .r12 = g.r0 ∧ g.Good)) : BackData g s := by
  refine ⟨fun h => ?_, fun _ => x, fun h => ?_⟩
  · rcases ip with e | e <;> rcases h with f | f <;> rw [e] at f <;> exact absurd f (by decide)
  · rcases ip with e | e
    · exact absurd h (rip_not_mem e (by decide +kernel))
    · exact absurd h (rip_not_mem e (by decide +kernel))

set_option maxRecDepth 16384 in
theorem mid_nat :
    (midPCs.map BitVec.toNat).all (fun n => n != 0x400025 && n != 0x400028 && n != 0x40002a &&
      n != 0x400046) = true := by decide +kernel

theorem BackData.mid {g : Ghost} {s : KernelState} (ip : s.RIP ∈ midPCs)
    (x : (s.regValue .r11).msb = true ∨ (s.regValue .r12 = g.r0 ∧ g.Good)) : BackData g s := by
  have t := all_nat mid_nat ip
  simp only [Bool.and_eq_true] at t
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := t
  refine ⟨fun h => ?_, fun h => ?_, fun _ => x⟩
  · rcases h with f | f
    · exact absurd f (ne_of_nat n1 (by decide))
    · exact absurd f (ne_of_nat n2 (by decide))
  · rcases h with f | f
    · exact absurd f (ne_of_nat n3 (by decide))
    · exact absurd f (ne_of_nat n4 (by decide))

theorem TailData.at {g : Ghost} {s : KernelState} {pc : BitVec 64} (ip : s.RIP = pc)
    (a : pc = 0x400ea2 → (s.regValue .rax).msb = true ∨ (s.regValue .r12 = g.r0 ∧ g.Good))
    (b : pc = 0x400ea5 → condHolds 8 (flags s) = false → s.regValue .r12 = g.r0 ∧ g.Good)
    (c : pc = 0x400eab → s.regValue .r12 = g.r0 ∧ g.Good)
    (d : pc = 0x400eaf → condHolds 4 (flags s) = false → g.K2 ∧ g.ok) : TailData g s := by
  subst ip; exact ⟨a, b, c, d⟩

/-! ### Regions -/

/-- Where PID 1 is between the REQ/END entry and the `je` at `0x400eaf`. -/
inductive Region (g : Ghost) (base : List CallFrame) (h : List Edge) (s : KernelState) : Prop where
  | head (j : Nat) (hj : j ≤ 4) (pc : s.RIP = frontPC j) (stk : callStack h = base) (d : Front g j s)
  | recd (j : Nat) (lo : 5 ≤ j) (hj : j ≤ 8) (pc : s.RIP = frontPC j) (f_rec : CallFrame)
      (stk : callStack h = f_rec :: base) (recCont : f_rec.continuation = 0x400ea2) (d : Front g j s)
  | arm (j : Nat) (lo : 9 ≤ j) (hj : j ≤ 50) (pc : s.RIP = frontPC j) (f_phase f_rec : CallFrame)
      (stk : callStack h = f_phase :: f_rec :: base) (phCont : f_phase.continuation = 0x400025)
      (recCont : f_rec.continuation = 0x400ea2) (d : Front g j s)
  | crypto (callE : Edge) (c : CertifiedInvocation .aesGcm callE 0x40125b) (r : RamState) (n : Nat)
      (path : LinuxUserProofs.Bridge.Path c.boundary n r c.final) (live : c.live r s)
      (f_crypto f_phase f_rec : CallFrame) (stk : callStack h = f_crypto :: f_phase :: f_rec :: base)
      (phCont : f_phase.continuation = 0x400025) (recCont : f_rec.continuation = 0x400ea2)
      (d : CryptoData g callE h s)
  | phase (pc : s.RIP ∈ phaseBackPCs) (f_phase f_rec : CallFrame)
      (stk : callStack h = f_phase :: f_rec :: base) (phCont : f_phase.continuation = 0x400025)
      (recCont : f_rec.continuation = 0x400ea2) (d : PhaseData g s)
  | record (pc : s.RIP ∈ backPCs) (f_rec : CallFrame) (stk : callStack h = f_rec :: base)
      (recCont : f_rec.continuation = 0x400ea2) (d : BackData g s)
  | wipe (pc : s.RIP ∈ wipePCs) (f_wipe f_rec : CallFrame) (stk : callStack h = f_wipe :: f_rec :: base)
      (wipeCont : f_wipe.continuation = 0x400043) (recCont : f_rec.continuation = 0x400ea2)
      (d : WipeData g s)
  | tail (pc : s.RIP ∈ tailPCs) (stk : callStack h = base) (d : TailData g s)
  | other (pc : s.RIP ∈ otherPCs) (stk : callStack h = base)
  | startExit (pc : s.RIP = 0x40000f)
  | panic (pc : s.RIP ∈ panicPCs)

/-! ### The front path -/

def frontExit (j : Nat) : BitVec 64 := if j = 37 then 0x405713 else 0x4057dd

theorem front_lo {j : Nat} (hj : j < 9) (h4 : j ≠ 4) (h8 : j ≠ 8) {g : Ghost} {h : List Edge} {s : KernelState} {w : Cursor} {i u es w'}
    (wf : Wf g) (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (parts : Sub.Kept.Parts h s) (sel : Control.selected s)
    (ip : s.RIP = frontPC j) (d : Front g j s) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = frontPC (j + 1) ∧ Front g (j + 1) u := by
  match j, hj, h4, h8, ip, d with
  | 0, _, _, _, ip, d => exact front0 wf inv invU parts sel ip d run
  | 1, _, _, _, ip, d => exact front1 wf inv invU parts sel ip d run
  | 2, _, _, _, ip, d => exact front2 wf inv invU parts sel ip d run
  | 3, _, _, _, ip, d => exact front3 wf inv invU parts sel ip d run
  | 5, _, _, _, ip, d => exact front5 wf inv invU parts sel ip d run
  | 6, _, _, _, ip, d => exact front6 wf inv invU parts sel ip d run
  | 7, _, _, _, ip, d => exact front7 wf inv invU parts sel ip d run
  | 4, _, h, _, _, _ => exact absurd rfl h
  | 8, _, _, h, _, _ => exact absurd rfl h
  | n + 9, h, _, _, _, _ => exact absurd h (by omega)

theorem front_hi {j : Nat} (lo : 9 ≤ j) (hj : j < 50) {g : Ghost} {h : List Edge} {s : KernelState} {w : Cursor} {i u es w'}
    (wf : Wf g) (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (parts : Sub.Kept.Parts h s) (sel : Control.selected s)
    (ip : s.RIP = frontPC j) (d : Front g j s) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ ((u.RIP = frontPC (j + 1) ∧ Front g (j + 1) u) ∨ u.RIP = frontExit j) := by
  match j, lo, hj, ip, d with
  | 9, _, _, ip, d => have r := front9 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 10, _, _, ip, d => have r := front10 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 11, _, _, ip, d => have r := front11 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 12, _, _, ip, d => have r := front12 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 13, _, _, ip, d => have r := front13 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 14, _, _, ip, d => have r := front14 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 15, _, _, ip, d => have r := front15 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 16, _, _, ip, d => have r := front16 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 17, _, _, ip, d => have r := front17 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 18, _, _, ip, d => have r := front18 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 19, _, _, ip, d => have r := front19 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 20, _, _, ip, d => have r := front20 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 21, _, _, ip, d => have r := front21 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 22, _, _, ip, d => have r := front22 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 23, _, _, ip, d => have r := front23 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 24, _, _, ip, d => have r := front24 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 25, _, _, ip, d => have r := front25 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 26, _, _, ip, d => have r := front26 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 27, _, _, ip, d => have r := front27 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 28, _, _, ip, d => exact front28 wf inv invU parts sel ip d run
  | 29, _, _, ip, d => have r := front29 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 30, _, _, ip, d => have r := front30 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 31, _, _, ip, d => have r := front31 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 32, _, _, ip, d => have r := front32 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 33, _, _, ip, d => have r := front33 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 34, _, _, ip, d => have r := front34 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 35, _, _, ip, d => have r := front35 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 36, _, _, ip, d => have r := front36 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 37, _, _, ip, d => exact front37 wf inv invU parts sel ip d run
  | 38, _, _, ip, d => have r := front38 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 39, _, _, ip, d => exact front39 wf inv invU parts sel ip d run
  | 40, _, _, ip, d => have r := front40 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 41, _, _, ip, d => have r := front41 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 42, _, _, ip, d => have r := front42 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 43, _, _, ip, d => have r := front43 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 44, _, _, ip, d => have r := front44 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 45, _, _, ip, d => have r := front45 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 46, _, _, ip, d => have r := front46 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 47, _, _, ip, d => have r := front47 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 48, _, _, ip, d => have r := front48 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | 49, _, _, ip, d => have r := front49 wf inv invU parts sel ip d run; exact ⟨r.1, .inl r.2⟩
  | n + 50, _, h, _, _ => exact absurd h (by omega)
  | 0, h, _, _, _ | 1, h, _, _, _ | 2, h, _, _, _ | 3, h, _, _, _ | 4, h, _, _, _ | 5, h, _, _, _
  | 6, h, _, _, _ | 7, h, _, _, _ | 8, h, _, _, _ => exact absurd h (by omega)

set_option maxRecDepth 16384 in
theorem low_keeps_all :
    (([0, 1, 2, 3, 5, 6, 7] : List Nat).map fun k => (frontPC k).toNat).all gateKeepsFrames = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem arm_keeps_all :
    ((List.range 41).map fun k => (frontPC (k + 9)).toNat).all gateKeepsFrames = true := by
  decide +kernel

theorem low_keeps {j : Nat} (hj : j < 9) (h4 : j ≠ 4) (h8 : j ≠ 8) :
    gateKeepsFrames (frontPC j).toNat = true :=
  List.all_eq_true.mp low_keeps_all _ (List.mem_map.mpr ⟨j, by simp; omega, rfl⟩)

theorem arm_keeps {j : Nat} (lo : 9 ≤ j) (hj : j < 50) : gateKeepsFrames (frontPC j).toNat = true := by
  have := List.all_eq_true.mp arm_keeps_all (frontPC (j - 9 + 9)).toNat
    (List.mem_map.mpr ⟨j - 9, List.mem_range.mpr (by omega), rfl⟩)
  rwa [show j - 9 + 9 = j by omega] at this

theorem frontExit_in {j : Nat} : frontExit j ∈ failPCs ∨ frontExit j ∈ slicePCs := by
  unfold frontExit
  split
  · exact .inr (mem_of_nat_contains (by decide +kernel))
  · exact .inl (mem_of_nat_contains (by decide +kernel))


theorem head_run {g : Ghost} {base h s w i u es w'} (wf : Wf g) (inv : Invariant installed h s w)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w') (parts : Sub.Kept.Parts h s)
    (step : Engine.step P s (.run i) = .next u es) (sel : Control.selected s)
    {j : Nat} (hj : j ≤ 4) (pc : s.RIP = frontPC j) (stk : callStack h = base) (d : Front g j s) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  by_cases h4 : j = 4
  · subst h4
    obtain ⟨selU, ripU, dU⟩ := front4 wf inv invU parts sel pc d step
    obtain ⟨_, _, _, _, _, _, stkU⟩ := direct_call_exec (dest := 0x400014) m sel
      (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel) step
    have contEq : (⟨⟨s, .run i, u, []⟩, 5⟩ : CallFrame).continuation = 0x400ea2 := by
      unfold CallFrame.continuation; dsimp only; rw [pc]; decide
    exact ⟨selU, .recd 5 (by omega) (by omega) ripU _ (stk ▸ stkU) contEq dU⟩
  · obtain ⟨selU, ripU, dU⟩ := front_lo (j := j) (by omega) h4 (by omega) wf inv invU parts sel pc d step
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = base := by
      rw [callStack_snoc, stackChange_of_keepPC (by rw [pc]; exact low_keeps (by omega) h4 (by omega))]
      exact stk
    exact ⟨selU, .head (j + 1) (by omega) ripU stkU dU⟩

theorem recd_run {g : Ghost} {base h s w i u es w'} (wf : Wf g) (inv : Invariant installed h s w)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w') (parts : Sub.Kept.Parts h s)
    (step : Engine.step P s (.run i) = .next u es) (sel : Control.selected s)
    {j : Nat} (lo : 5 ≤ j) (hj : j ≤ 8) (pc : s.RIP = frontPC j) {f_rec : CallFrame}
    (stk : callStack h = f_rec :: base) (recCont : f_rec.continuation = 0x400ea2) (d : Front g j s) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  by_cases h8 : j = 8
  · subst h8
    obtain ⟨selU, ripU, dU⟩ := front8 wf inv invU parts sel pc d step
    obtain ⟨_, _, _, _, _, _, stkU⟩ := direct_call_exec (dest := 0x4011a0) m sel
      (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel) step
    have contEq : (⟨⟨s, .run i, u, []⟩, 5⟩ : CallFrame).continuation = 0x400025 := by
      unfold CallFrame.continuation; dsimp only; rw [pc]; decide
    exact ⟨selU, .arm 9 (by omega) (by omega) ripU _ f_rec (stk ▸ stkU) contEq recCont dU⟩
  · obtain ⟨selU, ripU, dU⟩ := front_lo (j := j) (by omega) (by omega) h8 wf inv invU parts sel pc d step
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_rec :: base := by
      rw [callStack_snoc, stackChange_of_keepPC (by rw [pc]; exact low_keeps (by omega) (by omega) h8)]
      exact stk
    exact ⟨selU, .recd (j + 1) (by omega) (by omega) ripU f_rec stkU recCont dU⟩

theorem arm_run {g : Ghost} {base h s w i u es w'} (wf : Wf g) (inv : Invariant installed h s w)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w') (parts : Sub.Kept.Parts h s)
    (step : Engine.step P s (.run i) = .next u es) (sel : Control.selected s)
    {j : Nat} (lo : 9 ≤ j) (hj : j ≤ 50) (pc : s.RIP = frontPC j) {f_phase f_rec : CallFrame}
    (stk : callStack h = f_phase :: f_rec :: base) (phCont : f_phase.continuation = 0x400025)
    (recCont : f_rec.continuation = 0x400ea2) (d : Front g j s) :
    Control.selected u ∧ Region g base (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  by_cases h50 : j = 50
  · subst h50
    have ip : s.RIP = 0x401256 := pc.trans (by decide)
    obtain ⟨selU, esEq, stkU, ripU, r8U, call, c, r, n, path, live⟩ := crypto_enters inv invU sel ip step
    subst esEq
    obtain ⟨_, _, _, spU, _⟩ := direct_call_with_slot (dest := 0x30001240) m sel
      (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel) step
    have spS := phase_rsp m sel (by rw [ip]; decide)
    have stack := rsp_at parts sel ip
      (by decide +kernel : Sub.Pid1Stack.rspRange 0x401256 = some (0x4479d0, 0x4479d0))
    have same : ∀ a, (a < 0x4479c8 ∨ 0x4479d0 ≤ a) → Control.gateByte u a = Control.gateByte s a :=
      fun a apart => (W4011a0P00.write401256 inv sel ip step).1 a (push_misses stack (by omega) apart)
    refine ⟨selU, .crypto _ c r n path live _ f_phase f_rec (stk ▸ stkU) phCont recCont
      ⟨⟨h, [], rfl, by simp⟩, call, ip, ripU, ?_, spS, ?_, fun k2 => callArgs_of_front m sel wf k2 d,
        (d.slot (by omega)).step fun a lo hi => same a (by omega)⟩⟩
    · exact r8U.trans (d.regs.get (r := .r8) (lo := 49) (hi := 50) (v := fun _ => 0x4510c8)
        (by simp [facts]) ⟨by omega, by omega⟩)
    · show u.regValue .rsp = 0x4479c8
      rw [spU, spS]; decide
  · obtain ⟨selU, next⟩ := front_hi (j := j) lo (by omega) wf inv invU parts sel pc d step
    have keep : stackChange ⟨s, .run i, u, es⟩ = .keep :=
      stackChange_of_keepPC (by rw [pc]; exact arm_keeps lo (by omega))
    have stkU : callStack (h ++ [⟨s, .run i, u, es⟩]) = f_phase :: f_rec :: base := by
      rw [callStack_snoc, keep]; exact stk
    rcases next with ⟨ripU, dU⟩ | exit
    · exact ⟨selU, .arm (j + 1) (by omega) (by omega) ripU f_phase f_rec stkU phCont recCont dU⟩
    · have inX : u.RIP ∈ failPCs ∨ u.RIP ∈ slicePCs := by rw [exit]; exact frontExit_in
      have inP : u.RIP ∈ phaseBackPCs := by
        rcases inX with x | x <;> simp only [phaseBackPCs, List.mem_append] <;> simp [x]
      exact ⟨selU, .phase inP f_phase f_rec stkU phCont recCont (PhaseData.none inX)⟩


end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start

import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartBase
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepRbx
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400014
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P00
import ProvableZdr.Gate.Proof.WriteCensus.SpecialRows

/-! # The front path of the REQ/END walk, steps 0 … 20

One lemma per position `j` of `frontPCs`: the instruction at `frontPC j` takes `Front g j` to
`Front g (j + 1)` and falls through to `frontPC (j + 1)`. These are `gate_main`'s argument setup and
call (`0x400e89 … 0x400e9d`), `record_phase`'s prologue and call (`0x400014 … 0x400020`), and
`gate_phase`'s prologue and dispatch (`0x4011a0 … 0x4011c0`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census CryptoBridge WriteCensus

/-- The step at front position `j`, falling through to `j + 1`. -/
def FrontStep (j : Nat) : Prop :=
  ∀ {g : Ghost} {h : List Edge} {s : KernelState} {w : Cursor} {i u es w'},
    Wf g → Invariant installed h s w → Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w' →
    Sub.Kept.Parts h s → Control.selected s → s.RIP = frontPC j → Front g j s →
    Engine.step P s (.run i) = .next u es →
    Control.selected u ∧ u.RIP = frontPC (j + 1) ∧ Front g (j + 1) u

/-- The registers the instruction at `pc` keeps, from its register row. -/
theorem keptAt {pc : BitVec 64} {assigned : List Syntax.Reg}
    (row : Sub.Kept.regsAt pc.toNat = some assigned) {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) :
    ∀ r, r ∉ assigned → u.regValue r = s.regValue r :=
  Sub.Kept.regSpec_of_regsAt row inv sel (by rw [ip]) run

/-- A front step that writes none of the watched bytes and sets none of the non-register facts. -/
theorem Front.plain {g : Ghost} {j : Nat} {s u : KernelState} {assigned : List Syntax.Reg}
    (f : Front g j s) (kept : ∀ r, r ∉ assigned → u.regValue r = s.regValue r)
    (snap : ∀ a, 0x451060 ≤ a → a < 0x5510d8 → Control.gateByte u a = Control.gateByte s a)
    (slot : 6 ≤ j + 1 → Slot g u)
    (safe : Safe facts j assigned = true)
    (fresh : ∀ x ∈ facts, x.lo = j + 1 → u.regValue x.r = x.v g)
    (rdx : 3 ≤ j + 1 → j + 1 ≤ 47 → (u.regValue .rdx).setWidth 32 = g.kd)
    (noAx : j + 1 < 18 ∨ 20 < j + 1) (req : g.K2 → FrontReq g (j + 1) u) :
    Front g (j + 1) u :=
  ⟨f.regs.step kept safe fresh, f.snap.step snap, slot, rdx, fun lo hi => by omega,
    fun eq => by omega, req⟩

/-- A REQ front step that writes none of the nonce bytes and sets none of the flag facts. -/
theorem FrontReq.plain {g : Ghost} {j : Nat} {s u : KernelState} {assigned : List Syntax.Reg}
    (f : FrontReq g j s) (kept : ∀ r, r ∉ assigned → u.regValue r = s.regValue r)
    (nonce : ∀ a, 0x447bb0 ≤ a → a < 0x447bbc → Control.gateByte u a = Control.gateByte s a)
    (safe : Safe reqFacts j assigned = true)
    (fresh : ∀ x ∈ reqFacts, x.lo = j + 1 → u.regValue x.r = x.v g)
    (zf0 : 22 ≤ j + 1 → j + 1 ≤ 24 → condHolds 4 (flags u) = false)
    (plain : j + 1 ≠ 28 ∧ j + 1 ≠ 29 ∧ j + 1 ≠ 31 ∧ j + 1 ≠ 34 ∧ j + 1 ≠ 35) :
    FrontReq g (j + 1) u :=
  ⟨f.regs.step kept safe fresh, zf0, fun eq => by omega, fun lo => f.counter (by omega),
    fun eq => by omega, fun lo => (f.lo (by omega)).step fun a l h => nonce a (by omega) (by omega),
    fun lo => (f.hi (by omega)).step fun a l h => nonce a (by omega) (by omega)⟩

/-- `Front.plain` and `FrontReq.plain` for a step that writes no memory. -/
theorem Front.quiet {g : Ghost} {j : Nat} {s u : KernelState} {assigned : List Syntax.Reg}
    (f : Front g j s) (kept : ∀ r, r ∉ assigned → u.regValue r = s.regValue r)
    (same : ∀ a, Control.gateByte u a = Control.gateByte s a)
    (safe : Safe facts j assigned = true) (safeR : Safe reqFacts j assigned = true)
    (fresh : ∀ x ∈ facts, x.lo = j + 1 → u.regValue x.r = x.v g)
    (freshR : g.K2 → ∀ x ∈ reqFacts, x.lo = j + 1 → u.regValue x.r = x.v g)
    (rdx : 3 ≤ j + 1 → j + 1 ≤ 47 → (u.regValue .rdx).setWidth 32 = g.kd)
    (noAx : j + 1 < 18 ∨ 20 < j + 1) (noSlot : j + 1 ≠ 6)
    (zf0 : g.K2 → 22 ≤ j + 1 → j + 1 ≤ 24 → condHolds 4 (flags u) = false)
    (plain : j + 1 ≠ 28 ∧ j + 1 ≠ 29 ∧ j + 1 ≠ 31 ∧ j + 1 ≠ 34 ∧ j + 1 ≠ 35) :
    Front g (j + 1) u :=
  f.plain kept (fun a _ _ => same a)
    (fun lo => (f.slot (by omega)).step fun a _ _ => same a) safe fresh rdx noAx
    (fun k2 => (f.req k2).plain kept (fun a _ _ => same a) safeR (freshR k2) (zf0 k2) plain)

/-- `rdx` is kept by a step that does not assign it. -/
theorem Front.rdx_kept {g : Ghost} {j : Nat} {s u : KernelState} {assigned : List Syntax.Reg}
    (f : Front g j s) (kept : ∀ r, r ∉ assigned → u.regValue r = s.regValue r)
    (notIn : Syntax.Reg.rdx ∉ assigned) (start : j ≠ 2) :
    3 ≤ j + 1 → j + 1 ≤ 47 → (u.regValue .rdx).setWidth 32 = g.kd := fun lo hi => by
  rw [kept _ notIn]; exact f.rdx (by omega) (by omega)

/-- The stack pointer at a front PC with a single-valued RSP row. -/
theorem rsp_at {h s} (parts : Sub.Kept.Parts h s) (sel : Control.selected s) {pc : BitVec 64} {v : Nat}
    (ip : s.RIP = pc) (range : Sub.Pid1Stack.rspRange pc.toNat = some (v, v)) :
    (stackPtr s).toNat = v :=
  Sub.Kept.rsp_exact parts sel (by rw [ip]) range

/-- A push or call at stack pointer `sp` writes only `[sp - 8, sp)`. -/
theorem push_misses {s : KernelState} {sp : Nat} (at_ : (stackPtr s).toNat = sp) (big : 8 ≤ sp)
    {a : Nat} (apart : a < sp - 8 ∨ sp ≤ a) :
    ¬ ∃ n < 8, a = (pushAddr s + BitVec.ofNat 64 n).toNat := by
  have place : (pushAddr s).toNat = sp - 8 := by
    unfold pushAddr
    rw [BitVec.toNat_sub, at_]
    have : sp < 2^64 := at_ ▸ (stackPtr s).isLt
    change (2^64 - 8 + sp) % 2^64 = sp - 8
    omega
  exact misses place (by have := (stackPtr s).isLt; omega) (by omega)

/-! ### `gate_main`: `0x400e89 … 0x400e9d` -/

theorem front0 : FrontStep 0 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x400e89 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x400e89) (next := 0x400e90)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x400e89) (assigned := [.rdi]) (by decide +kernel) inv sel ip run
  have same := unwritten W400980P1.write400e89 inv sel ip run
  obtain ⟨eff, _⟩ := F400980P1.row400e89.step m sel ip run
  have rdi : u.regValue .rdi = 0x44e040 := eff.writes
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) ?_ ?_ (fun lo => by omega) (by omega)
    (by omega) (fun _ lo => by omega) (by omega)⟩
  · intro x mem eq
    simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at eq
    exact rdi
  · exact fun _ => fresh_none (by decide)

theorem front1 : FrontStep 1 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x400e90 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x400e90) (next := 0x400e97)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x400e90) (assigned := [.rsi]) (by decide +kernel) inv sel ip run
  have same := unwritten W400980P1.write400e90 inv sel ip run
  exact ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide))
    (fun _ => fresh_none (by decide)) (fun lo => by omega) (by omega) (by omega) (fun _ lo => by omega)
    (by omega)⟩

theorem front2 : FrontStep 2 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x400e97 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x400e97) (next := 0x400e9a)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x400e97) (assigned := [.rdx]) (by decide +kernel) inv sel ip run
  have same := unwritten W400980P1.write400e97 inv sel ip run
  obtain ⟨eff, _⟩ := F400980P1.row400e97.step m sel ip run
  have rdx : (u.regValue .rdx).setWidth 32 = g.kd := by
    have w : u.regValue .rdx = ((s.regValue .r12).setWidth 32).setWidth 64 := eff.writes
    rw [w, f.regs.get (r := .r12) (lo := 0) (hi := 5) (v := (·.r0)) (by simp [facts]) ⟨by omega, by omega⟩]
    show _ = g.r0.setWidth 32
    apply BitVec.toNat_inj.mp
    have hlt : (g.r0.setWidth 32).toNat < 2 ^ 32 := BitVec.isLt _
    simp only [BitVec.toNat_setWidth]
    omega
  exact ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide))
    (fun _ => fresh_none (by decide)) (fun _ _ => rdx) (by omega) (by omega) (fun _ lo => by omega)
    (by omega)⟩

theorem front3 : FrontStep 3 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x400e9a at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x400e9a) (next := 0x400e9d)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x400e9a) (assigned := [.rcx]) (by decide +kernel) inv sel ip run
  have same := unwritten W400980P1.write400e9a inv sel ip run
  obtain ⟨eff, _⟩ := F400980P1.row400e9a.step m sel ip run
  have rcx : u.regValue .rcx = s.regValue .r14 := eff.writes
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide)) ?_
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo => by omega) (by omega)⟩
  intro k2 x mem eq
  simp only [reqFacts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at eq
  rw [rcx]
  exact (f.req k2).regs.get (r := .r14) (lo := 0) (hi := 3) (v := fun _ => 1048) (by simp [reqFacts])
    ⟨by omega, by omega⟩

theorem front4 : FrontStep 4 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x400e9d at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨_, _, selU, ripU, _, _, _⟩ := Receive.direct_call_exec (dest := 0x400014) m sel
    (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel) run
  have kept := keptAt (pc := 0x400e9d) (assigned := [.rsp]) (by decide +kernel) inv sel ip run
  have sp := rsp_at parts sel ip (by decide +kernel : Sub.Pid1Stack.rspRange 0x400e9d = some (0x44bfa0, 0x44bfa0))
  have write := (W400980P1.write400e9d inv sel ip run).1
  have same : ∀ a, (a < 0x44bf98 ∨ 0x44bfa0 ≤ a) → Control.gateByte u a = Control.gateByte s a :=
    fun a apart => write a (push_misses sp (by omega) apart)
  exact ⟨selU, ripU, f.plain kept (fun a lo hi => same a (by omega)) (fun lo => by omega) (by decide)
    (fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega)
    (fun k2 => (f.req k2).plain kept (fun a lo hi => same a (by omega)) (by decide)
      (fresh_none (by decide)) (fun lo => by omega) (by omega))⟩

/-! ### `record_phase`: `0x400014 … 0x400020` -/

theorem front5 : FrontStep 5 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x400014 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x400014) (next := 0x400016)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x400014) (assigned := [.rsp]) (by decide +kernel) inv sel ip run
  have sp := rsp_at parts sel ip (by decide +kernel : Sub.Pid1Stack.rspRange 0x400014 = some (0x44bf98, 0x44bf98))
  have write := (W400014.write400014 inv sel ip run).1
  have same : ∀ a, (a < 0x44bf90 ∨ 0x44bf98 ≤ a) → Control.gateByte u a = Control.gateByte s a :=
    fun a apart => write a (push_misses sp (by omega) apart)
  obtain ⟨eff, _⟩ := F400014.row400014.step m sel ip run
  have stored : memLoad u.external (pushAddr s) 64 = s.regValue .r12 := eff.writes.2
  have place : pushAddr s = 0x44bf90 := by
    apply BitVec.toNat_inj.mp
    unfold pushAddr
    rw [BitVec.toNat_sub, sp]
    rfl
  rw [place, f.regs.get (r := .r12) (lo := 0) (hi := 5) (v := (·.r0)) (by simp [facts])
    ⟨by omega, by omega⟩] at stored
  have slot : Slot g u := fun k hk =>
    Receive.weights_bss_word_byte invU.endpoint.refined.machine selU 0x44bf90 g.r0 stored k
      (by omega) (by change 0x408000 ≤ 0x44bf90 + k; omega) (by change 0x44bf90 + k < 0x554728; omega)
  exact ⟨selU, ripU, f.plain kept (fun a lo hi => same a (by omega)) (fun _ => slot) (by decide)
    (fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega)
    (fun k2 => (f.req k2).plain kept (fun a lo hi => same a (by omega)) (by decide)
      (fresh_none (by decide)) (fun lo => by omega) (by omega))⟩

theorem front6 : FrontStep 6 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x400016 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x400016) (next := 0x400019)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x400016) (assigned := [.r12]) (by decide +kernel) inv sel ip run
  have same := unwritten W400014.write400016 inv sel ip run
  exact ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide))
    (fun _ => fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega)
    (fun _ lo => by omega) (by omega)⟩

theorem front7 : FrontStep 7 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x400019 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x400019) (next := 0x400020)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x400019) (assigned := [.rsp]) (by decide +kernel) inv sel ip run
  have same := unwritten W400014.write400019 inv sel ip run
  exact ⟨selU, ripU, f.quiet kept same (by decide) (by decide) (fresh_none (by decide))
    (fun _ => fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega)
    (fun _ lo => by omega) (by omega)⟩

theorem front8 : FrontStep 8 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x400020 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨_, _, selU, ripU, _, _, _⟩ := Receive.direct_call_exec (dest := 0x4011a0) m sel
    (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel) run
  have kept := keptAt (pc := 0x400020) (assigned := [.rsp]) (by decide +kernel) inv sel ip run
  have sp := rsp_at parts sel ip (by decide +kernel : Sub.Pid1Stack.rspRange 0x400020 = some (0x448000, 0x448000))
  have write := (W400014.write400020 inv sel ip run).1
  have same : ∀ a, (a < 0x447ff8 ∨ 0x448000 ≤ a) → Control.gateByte u a = Control.gateByte s a :=
    fun a apart => write a (push_misses sp (by omega) apart)
  exact ⟨selU, ripU, f.plain kept (fun a lo hi => same a (by omega))
    (fun lo => (f.slot (by omega)).step fun a lo hi => same a (by omega)) (by decide)
    (fresh_none (by decide)) (f.rdx_kept kept (by decide) (by omega)) (by omega)
    (fun k2 => (f.req k2).plain kept (fun a lo hi => same a (by omega)) (by decide)
      (fresh_none (by decide)) (fun lo => by omega) (by omega))⟩

/-! ### Generic steps -/

/-- A straight step that writes no memory, assigns no register in use and starts no fact. -/
theorem front_quiet {j : Nat} {assigned : List Syntax.Reg}
    (row : (frontPC j, frontPC (j + 1)) ∈ Receive.ReqEndRows.reqEndStraight)
    (regs : Sub.Kept.regsAt (frontPC j).toNat = some assigned) (write : WriteSpec (frontPC j) .none)
    (safe : Safe facts j assigned = true) (safeR : Safe reqFacts j assigned = true)
    (none : NoneNew facts j = true) (noneR : NoneNew reqFacts j = true)
    (rdx : Syntax.Reg.rdx ∉ assigned ∨ 47 ≤ j) (j2 : j ≠ 2)
    (noAx : j + 1 < 18 ∨ 20 < j + 1) (noSlot : j + 1 ≠ 6) (noZf : j + 1 < 22 ∨ 24 < j + 1)
    (plain : j + 1 ≠ 28 ∧ j + 1 ≠ 29 ∧ j + 1 ≠ 31 ∧ j + 1 ≠ 34 ∧ j + 1 ≠ 35) : FrontStep j := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step row m sel ip run
  have kept := keptAt regs inv sel ip run
  have same := unwritten write inv sel ip run
  refine ⟨selU, ripU, f.quiet kept same safe safeR (fresh_none none) (fun _ => fresh_none noneR) ?_
    noAx noSlot (fun _ lo hi => by omega) plain⟩
  rcases rdx with notIn | late
  · exact f.rdx_kept kept notIn j2
  · intro lo hi; omega

/-- A push into `gate_phase`'s frame, below the record slot and above the nonce. -/
theorem front_push {j sp : Nat} (hj : 6 ≤ j ∧ j + 1 < 18)
    (row : (frontPC j, frontPC (j + 1)) ∈ Receive.ReqEndRows.reqEndStraight)
    (regs : Sub.Kept.regsAt (frontPC j).toNat = some [.rsp]) (write : WriteSpec (frontPC j) .push)
    (range : Sub.Pid1Stack.rspRange (frontPC j).toNat = some (sp, sp))
    (low : 0x447bbc + 8 ≤ sp) (high : sp ≤ 0x44bf90)
    (safe : Safe facts j [.rsp] = true) (safeR : Safe reqFacts j [.rsp] = true)
    (none : NoneNew facts j = true) (noneR : NoneNew reqFacts j = true) : FrontStep j := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step row m sel ip run
  have kept := keptAt regs inv sel ip run
  have stack := rsp_at parts sel ip range
  have same : ∀ a, (a < sp - 8 ∨ sp ≤ a) → Control.gateByte u a = Control.gateByte s a :=
    fun a apart => (write inv sel ip run).1 a (push_misses stack (by omega) apart)
  exact ⟨selU, ripU, f.plain kept (fun a lo hi => same a (by omega))
    (fun lo => (f.slot (by omega)).step fun a lo hi => same a (by omega)) safe (fresh_none none)
    (f.rdx_kept kept (by decide) (by omega)) (by omega)
    (fun k2 => (f.req k2).plain kept (fun a lo hi => same a (by omega)) safeR (fresh_none noneR)
      (fun lo => by omega) (by omega))⟩

/-! ### `gate_phase`'s prologue: `0x4011a0 … 0x4011c0` -/

theorem front9 : FrontStep 9 :=
  front_push (sp := 0x447ff8) (by omega) (by decide) (by decide +kernel) W4011a0P00.write4011a0
    (by decide +kernel) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem front10 : FrontStep 10 :=
  front_push (sp := 0x447ff0) (by omega) (by decide) (by decide +kernel) W4011a0P00.write4011a1
    (by decide +kernel) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem front11 : FrontStep 11 :=
  front_push (sp := 0x447fe8) (by omega) (by decide) (by decide +kernel) W4011a0P00.write4011a3
    (by decide +kernel) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem front12 : FrontStep 12 :=
  front_push (sp := 0x447fe0) (by omega) (by decide) (by decide +kernel) W4011a0P00.write4011a5
    (by decide +kernel) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem front13 : FrontStep 13 :=
  front_push (sp := 0x447fd8) (by omega) (by decide) (by decide +kernel) W4011a0P00.write4011a7
    (by decide +kernel) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem front14 : FrontStep 14 :=
  front_push (sp := 0x447fd0) (by omega) (by decide) (by decide +kernel) W4011a0P00.write4011a9
    (by decide +kernel) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)

theorem front15 : FrontStep 15 :=
  front_quiet (assigned := [.rsp]) (by decide) (by decide +kernel) W4011a0P00.write4011aa (by decide)
    (by decide) (by decide) (by decide) (.inl (by decide)) (by omega) (by omega) (by omega) (by omega)
    (by omega)

theorem front16 : FrontStep 16 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011b1 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011b1) (next := 0x4011b4)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011b1) (assigned := [.rbx]) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011b1 inv sel ip run
  obtain ⟨eff, _⟩ := F4011a0P00.row4011b1.step m sel ip run
  have rbx : u.regValue .rbx = s.regValue .rdi := eff.writes
  have rdi : s.regValue .rdi = 0x44e040 :=
    f.regs.get (r := .rdi) (lo := 1) (hi := 16) (v := fun _ => 0x44e040) (by simp [facts]) ⟨by omega, by omega⟩
  refine ⟨selU, ripU, f.quiet kept same (by decide) (by decide) ?_ (fun _ => fresh_none (by decide))
    (f.rdx_kept kept (by decide) (by omega)) (by omega) (by omega) (fun _ lo => by omega) (by omega)⟩
  intro x mem eq
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at eq
  exact rbx.trans rdi

theorem front17 : FrontStep 17 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011b4 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU⟩ := Receive.ReqEndRows.reqEnd_straight_step (pc := 0x4011b4) (next := 0x4011b7)
    (by decide) m sel ip run
  have kept := keptAt (pc := 0x4011b4) (assigned := [.rax]) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011b4 inv sel ip run
  obtain ⟨_, ax, _, _, _⟩ := dispatcher_lea_registers m sel ip run
  have kind := f.rdx (by omega) (by omega)
  have axU : u.regValue .rax = 1 ∨ u.regValue .rax = 5 := by
    rw [ax, kind]
    rcases wf.kind with k | k
    · left; rw [k]; decide
    · right; rw [k]; decide
  exact ⟨selU, ripU, f.regs.step kept (by decide) (fresh_none (by decide)), f.snap.step fun a _ _ => same a,
    fun lo => (f.slot (by omega)).step fun a _ _ => same a, f.rdx_kept kept (by decide) (by omega),
    fun _ _ => axU, fun eq => by omega,
    fun k2 => (f.req k2).plain kept (fun a _ _ => same a) (by decide) (fresh_none (by decide))
      (fun lo => by omega) (by omega)⟩

theorem front18 : FrontStep 18 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011b7 at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU, axU, ja⟩ := Receive.reqEnd_cmp_step m sel ip (f.ax (by omega) (by omega)) run
  have kept := keptAt (pc := 0x4011b7) (assigned := []) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011b7 inv sel ip run
  exact ⟨selU, ripU, f.regs.step kept (by decide) (fresh_none (by decide)), f.snap.step fun a _ _ => same a,
    fun lo => (f.slot (by omega)).step fun a _ _ => same a, f.rdx_kept kept (by decide) (by omega),
    fun _ _ => axU, fun _ => ja,
    fun k2 => (f.req k2).plain kept (fun a _ _ => same a) (by decide) (fresh_none (by decide))
      (fun lo => by omega) (by omega)⟩

theorem front19 : FrontStep 19 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011ba at ip
  have m := inv.endpoint.refined.machine
  obtain ⟨selU, ripU, raxU⟩ := Receive.reqEnd_ja_step m sel ip (f.ja rfl) run
  have kept := keptAt (pc := 0x4011ba) (assigned := []) (by decide +kernel) inv sel ip run
  have same := unwritten W4011a0P00.write4011ba inv sel ip run
  exact ⟨selU, ripU, f.regs.step kept (by decide) (fresh_none (by decide)), f.snap.step fun a _ _ => same a,
    fun lo => (f.slot (by omega)).step fun a _ _ => same a, f.rdx_kept kept (by decide) (by omega),
    fun _ _ => raxU ▸ f.ax (by omega) (by omega), fun eq => by omega,
    fun k2 => (f.req k2).plain kept (fun a _ _ => same a) (by decide) (fresh_none (by decide))
      (fun lo => by omega) (by omega)⟩

theorem front20 : FrontStep 20 := by
  intro g h s w i u es w' wf inv invU parts sel ip f run
  change s.RIP = 0x4011c0 at ip
  obtain ⟨selU, ripU⟩ := Receive.reqEnd_indirect_step inv sel ip (f.ax (by omega) (by omega)) run
  have kept := keptAt (pc := 0x4011c0) (assigned := []) (by decide +kernel) inv sel ip run
  have same := unwritten WriteCensus.SpecialRows.w4011c0 inv sel ip run
  exact ⟨selU, ripU, f.regs.step kept (by decide) (fresh_none (by decide)), f.snap.step fun a _ _ => same a,
    fun lo => (f.slot (by omega)).step fun a _ _ => same a, f.rdx_kept kept (by decide) (by omega),
    fun lo hi => by omega, fun eq => by omega,
    fun k2 => (f.req k2).plain kept (fun a _ _ => same a) (by decide) (fresh_none (by decide))
      (fun lo => by omega) (by omega)⟩

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start

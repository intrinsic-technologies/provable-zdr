import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotStep

/-! One PID-1 instruction at a clause, lane, fork-window or tail PC, or at one of the five plain
PCs that enter a clause, moves a live position to a live position. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup Census Census.Prov
open ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector

abbrev Ctx := LinuxUser.Machine.ThreadContext

def writerNats : List Nat := childSlotWriterPCs.map BitVec.toNat

/-- A selected PID-1 instruction at `p` moves a live position for `tid` to one at the successor. -/
def Advances (p : Nat) : Prop :=
  ∀ {h s w i u es h'} {tid : Tid} {head head' : Option CallFrame},
    Invariant installed h s w → Control.selected s → s.RIP = BitVec.ofNat 64 p →
    Engine.step P s (.run i) = .next u es → 1 < tid.val → tid.val < pidMaxLimit →
    Control.MachineControl h' u →
    CtxPos head s tid (LinuxUser.Machine.ThreadContext.capture s) →
    (p ∉ writerNats → ∀ a, ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a) →
    Control.selected u ∧ CtxPos head' u tid (LinuxUser.Machine.ThreadContext.capture u)

theorem pcNat {s : KernelState} {p : Nat} (pc : s.RIP = BitVec.ofNat 64 p) (small : p < 2^64) :
    (LinuxUser.Machine.ThreadContext.capture s).RIP.toNat = p := by
  change s.RIP.toNat = p
  rw [pc]
  exact Nat.mod_eq_of_lt small

theorem facts_at {s : KernelState} {p : Nat} {tid head} {t : KernelState}
    (sp : (LinuxUser.Machine.ThreadContext.capture s).RIP.toNat = p) (pos : CtxPos head t tid (LinuxUser.Machine.ThreadContext.capture s)) :
    Facts p tid (LinuxUser.Machine.ThreadContext.capture s) := sp ▸ pos.facts

theorem mem_at {s : KernelState} {p : Nat} {tid head} {t : KernelState}
    (sp : (LinuxUser.Machine.ThreadContext.capture s).RIP.toNat = p) (pos : CtxPos head t tid (LinuxUser.Machine.ThreadContext.capture s))
    (tp : tailPC p = false) (fp : forkPC p = false) (lp : lanePC p = false) : Mem t tid :=
  pos.mem (sp ▸ tp) (sp ▸ fp) (sp ▸ lp)

theorem win_at {s : KernelState} {p : Nat} {tid head} {t : KernelState}
    (sp : (LinuxUser.Machine.ThreadContext.capture s).RIP.toNat = p) (pos : CtxPos head t tid (LinuxUser.Machine.ThreadContext.capture s))
    (tp : tailPC p = false) (fp : forkPC p = true) : ForkWin p tid (LinuxUser.Machine.ThreadContext.capture s) t head :=
  sp ▸ pos.fork (sp ▸ tp) (sp ▸ fp)

/-! ### Fact transport -/

theorem facts_keep {p q : Nat} {r : Reg} {tid : Tid} {ctx ctx' : Ctx} (cp : carrier p = some r)
    (cq : carrier q = some r) (kq : killCall q = none) (dq : rdiTid q = false) (z1 : q ≠ 0x40060e)
    (z0 : q ≠ 0x40061e) (same : ctx'.get r = ctx.get r) (F : Facts p tid ctx) : Facts q tid ctx' :=
  facts_carrier cq (same.trans (F.carry r cp)) kq dq z1 z0

theorem facts_copy {p q : Nat} {r : Reg} {tid : Tid} {ctx ctx' : Ctx} (cp : carrier p = some r)
    (cq : carrier q = some r) (kq : killCall q = none) (dq : rdiTid q = true) (z1 : q ≠ 0x40060e)
    (z0 : q ≠ 0x40061e) (same : ctx'.get r = ctx.get r) (rdi : ctx'.get .rdi = ctx.get r)
    (F : Facts p tid ctx) : Facts q tid ctx' :=
  ⟨some_imp cq (same.trans (F.carry r cp)), none_imp kq, fun _ => rdi.trans (F.carry r cp),
    fun e => absurd e z1, fun e => absurd e z0⟩

theorem facts_rdi {p q : Nat} {tid : Tid} {ctx ctx' : Ctx} (dp : rdiTid p = true)
    (cq : carrier q = none) (kq : killCall q = none) (dq : rdiTid q = true) (z1 : q ≠ 0x40060e)
    (z0 : q ≠ 0x40061e) (same : ctx'.get .rdi = ctx.get .rdi) (F : Facts p tid ctx) : Facts q tid ctx' :=
  ⟨none_imp cq, none_imp kq, fun _ => same.trans (F.rdi dp), fun e => absurd e z1, fun e => absurd e z0⟩

/-! ### Generic steps -/

/-- A fall-through instruction. `Mem` must already hold unless the successor is a lane PC. -/
theorem adv_fall {p q : Nat} {se : StackEffect}
    (spec : StepSpec (BitVec.ofNat 64 p) (.ord se (.fall (BitVec.ofNat 64 q))))
    (hp : p < 2^64) (hq : q < 2^64)
    (dq : deadPC q = false) (tq : tailPC q = false) (fq : forkPC q = false)
    (mem : lanePC q = false → tailPC p = false ∧ forkPC p = false ∧ lanePC p = false ∧ p ∉ writerNats)
    (facts : ∀ {h s i u es} {tid : Tid}, Control.MachineControl h s → Control.selected s →
      s.RIP = BitVec.ofNat 64 p → Engine.step P s (.run i) = .next u es →
      Facts p tid (LinuxUser.Machine.ThreadContext.capture s) → Facts q tid (LinuxUser.Machine.ThreadContext.capture u)) :
    Advances p := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc hp
  obtain ⟨row,_,next,_⟩ := spec inv on pc run
  have on' : Control.selected u := ⟨row.current.trans on.1, row.task ▸ on.2⟩
  have uq : (LinuxUser.Machine.ThreadContext.capture u).RIP.toNat = q := pcNat next hq
  have F' := facts inv.endpoint.refined.machine on pc run (facts_at sp pos)
  refine ⟨on', ?_⟩
  cases lq : lanePC q
  · obtain ⟨tp, fp, lp, nw⟩ := mem lq
    exact ctxPos_mem q uq dq tq fq ((mem_at sp pos tp fp lp).keep (keep nw)) F'
  · exact ctxPos_lane q uq dq tq fq lq F'

/-- A direct CALL. -/
theorem adv_call {p q : Nat} (hp : p < 2^64) (hq : q < 2^64)
    (len : gateCallLength p = some 5) (dest : relativeBranchAt p = some (BitVec.ofNat 64 q))
    (dq : deadPC q = false) (tq : tailPC q = false) (fq : forkPC q = false)
    (mem : lanePC q = false → tailPC p = false ∧ forkPC p = false ∧ lanePC p = false ∧ p ∉ writerNats)
    (facts : ∀ {s u : KernelState} {tid : Tid}, (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) →
      Facts p tid (LinuxUser.Machine.ThreadContext.capture s) → Facts q tid (LinuxUser.Machine.ThreadContext.capture u)) :
    Advances p := by
  intro h s w i u es h' tid head head' inv on pc run _ _ _ pos keep
  have sp := pcNat pc hp
  have spn : s.RIP.toNat = p := sp
  obtain ⟨_,_,on',next,_,kept,_⟩ := Receive.direct_call_exec inv.endpoint.refined.machine on
    (spn ▸ len) (spn ▸ dest) run
  have uq : (LinuxUser.Machine.ThreadContext.capture u).RIP.toNat = q := pcNat next hq
  have F' := facts kept (facts_at sp pos)
  refine ⟨on', ?_⟩
  cases lq : lanePC q
  · obtain ⟨tp, fp, lp, nw⟩ := mem lq
    exact ctxPos_mem q uq dq tq fq ((mem_at sp pos tp fp lp).keep (keep nw)) F'
  · exact ctxPos_lane q uq dq tq fq lq F'

theorem kept_get {s u : KernelState} (kept : ∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r])
    (r : Reg) (ne : r ≠ .rsp) : (LinuxUser.Machine.ThreadContext.capture u).get r = (LinuxUser.Machine.ThreadContext.capture s).get r := by
  rw [capture_get, capture_get]
  have ne4 : BitVec.ofNat 5 r.fin.val ≠ 4 := by cases r <;> first | exact absurd rfl ne | decide
  have same := kept _ ne4
  cases r <;> first | exact absurd rfl ne | exact same

/-! ### Instances: kill CALLs and wait4 CALLs -/

theorem adv_killCall {p : Nat} (hp : p < 2^64) (len : gateCallLength p = some 5)
    (dest : relativeBranchAt p = some (BitVec.ofNat 64 0x400280))
    (tp : tailPC p = false) (fp : forkPC p = false) (lp : lanePC p = false) (nw : p ∉ writerNats) :
    Advances p :=
  adv_call hp (by decide) len dest rfl rfl rfl (fun _ => ⟨tp,fp,lp,nw⟩)
    (fun _ _ => facts_none rfl rfl rfl (by decide) (by decide))

theorem adv_waitCall {p : Nat} (hp : p < 2^64) (len : gateCallLength p = some 5)
    (dest : relativeBranchAt p = some (BitVec.ofNat 64 0x400260)) (dp : rdiTid p = true) :
    Advances p :=
  adv_call hp (by decide) len dest rfl rfl rfl (fun l => absurd l (by decide))
    (fun kept F => facts_rdi dp rfl rfl rfl (by decide) (by decide) (kept_get kept .rdi (by decide)) F)

theorem adv40041a : Advances 0x40041a := adv_killCall (by decide) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem adv400623 : Advances 0x400623 := adv_killCall (by decide) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem adv403860 : Advances 0x403860 := adv_killCall (by decide) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem adv40399c : Advances 0x40399c := adv_killCall (by decide) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide)
theorem adv400446 : Advances 0x400446 := adv_waitCall (by decide) (by decide +kernel) (by decide +kernel) rfl
theorem adv400643 : Advances 0x400643 := adv_waitCall (by decide) (by decide +kernel) (by decide +kernel) rfl
theorem adv403895 : Advances 0x403895 := adv_waitCall (by decide) (by decide +kernel) (by decide +kernel) rfl
theorem adv4039c2 : Advances 0x4039c2 := adv_waitCall (by decide) (by decide +kernel) (by decide +kernel) rfl

theorem same_get {s u : KernelState} {r : Reg} (h : u.regValue r = s.regValue r) :
    (LinuxUser.Machine.ThreadContext.capture u).get r = (LinuxUser.Machine.ThreadContext.capture s).get r := by
  rw [capture_get, capture_get]; exact h

theorem assign_get {s u : KernelState} {r : Reg} (a : Assignment .rdi (.copy r) s u) (ne : r ≠ .rdi) :
    (LinuxUser.Machine.ThreadContext.capture u).get r = (LinuxUser.Machine.ThreadContext.capture s).get r ∧
    (LinuxUser.Machine.ThreadContext.capture u).get .rdi = (LinuxUser.Machine.ThreadContext.capture s).get r := by
  rw [capture_get, capture_get, capture_get, a r, a .rdi]
  simp [ne, RegisterSource.value]

/-! ### Instances: carrier kept along a lane -/

/-- The carrier is kept and `Mem` must hold (a non-lane successor). -/
theorem adv_keep {p q : Nat} {se : StackEffect} {r : Reg}
    (spec : StepSpec (BitVec.ofNat 64 p) (.ord se (.fall (BitVec.ofNat 64 q))))
    (hp : p < 2^64) (hq : q < 2^64) (cp : carrier p = some r) (cq : carrier q = some r)
    (kq : killCall q = none) (dq : rdiTid q = false) (z1 : q ≠ 0x40060e) (z0 : q ≠ 0x40061e)
    (deadQ : deadPC q = false) (tq : tailPC q = false) (fq : forkPC q = false)
    (mem : lanePC q = false → tailPC p = false ∧ forkPC p = false ∧ lanePC p = false ∧ p ∉ writerNats)
    (keep : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP = BitVec.ofNat 64 p → Engine.step P s (.run i) = .next u es → u.regValue r = s.regValue r) :
    Advances p :=
  adv_fall spec hp hq deadQ tq fq mem
    (fun m on pc run F => facts_keep cp cq kq dq z1 z0 (same_get (keep m on pc run)) F)

/-- `mov rdi, carrier` before a wait4 CALL. -/
theorem adv_copy {p q : Nat} {se : StackEffect} {r : Reg}
    (spec : StepSpec (BitVec.ofNat 64 p) (.ord se (.fall (BitVec.ofNat 64 q))))
    (hp : p < 2^64) (hq : q < 2^64) (cp : carrier p = some r) (cq : carrier q = some r)
    (kq : killCall q = none) (dq : rdiTid q = true) (lq : lanePC q = true) (ne : r ≠ .rdi)
    (deadQ : deadPC q = false) (tq : tailPC q = false) (fq : forkPC q = false)
    (assign : Assigns (BitVec.ofNat 64 p) .rdi (.copy r)) : Advances p :=
  adv_fall spec hp hq deadQ tq fq (fun l => absurd (lq.symm.trans l) (by decide))
    (fun m on pc run F =>
      have a := assign m on pc run
      facts_copy cp cq kq dq (by intro e; subst e; simp [lanePC, lanePCs, rdiTid] at *)
        (by intro e; subst e; simp [rdiTid] at dq) (assign_get a ne).1 (assign_get a ne).2 F)

theorem adv40041f : Advances 0x40041f :=
  adv_keep F400400.step40041f (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun _ => ⟨rfl,rfl,rfl,by decide⟩) (fun m on pc run => bodyKeeps .request m on (by rw [pc]; decide) run)
theorem adv400422 : Advances 0x400422 :=
  adv_keep F400400.step400422 (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun _ => ⟨rfl,rfl,rfl,by decide⟩) (fun m on pc run => bodyKeeps .request m on (by rw [pc]; decide) run)
theorem adv400425 : Advances 0x400425 :=
  adv_keep F400400.step400425 (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun _ => ⟨rfl,rfl,rfl,by decide⟩) (fun m on pc run => bodyKeeps .request m on (by rw [pc]; decide) run)
theorem adv400429 : Advances 0x400429 :=
  adv_keep F400400.step400429 (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun _ => ⟨rfl,rfl,rfl,by decide⟩) (fun m on pc run => bodyKeeps .request m on (by rw [pc]; decide) run)
theorem adv40042c : Advances 0x40042c :=
  adv_keep F400400.step40042c (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun _ => ⟨rfl,rfl,rfl,by decide⟩) (fun m on pc run => bodyKeeps .request m on (by rw [pc]; decide) run)
theorem adv40042e : Advances 0x40042e :=
  adv_keep F400400.step40042e (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .request m on (by rw [pc]; decide) run)
theorem adv400436 : Advances 0x400436 :=
  adv_keep F400400.step400436 (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .request m on (by rw [pc]; decide) run)
theorem adv40043e : Advances 0x40043e :=
  adv_keep F400400.step40043e (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .request m on (by rw [pc]; decide) run)
theorem adv400443 : Advances 0x400443 :=
  adv_copy F400400.step400443 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl rfl
    (assignGate F400400.row400443 .rdi (.copy .r14) (fun _ _ _ eff => eff.writes))

theorem adv400628 : Advances 0x400628 :=
  adv_keep F4005f0.step400628 (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .cleanup m on (by rw [pc]; decide) run)
theorem adv400633 : Advances 0x400633 :=
  adv_keep F4005f0.step400633 (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .cleanup m on (by rw [pc]; decide) run)
theorem adv40063b : Advances 0x40063b :=
  adv_keep F4005f0.step40063b (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .cleanup m on (by rw [pc]; decide) run)
theorem adv400640 : Advances 0x400640 :=
  adv_copy F4005f0.step400640 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl rfl
    (assignGate F4005f0.row400640 .rdi (.copy .rbx) (fun _ _ _ eff => eff.writes))

theorem adv403865 : Advances 0x403865 :=
  adv_keep F4011a0P09.step403865 (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun _ => ⟨rfl,rfl,rfl,by decide⟩) (fun m on pc run => bodyKeeps .collect m on (by rw [pc]; decide) run)
theorem adv40386a : Advances 0x40386a :=
  adv_keep F4011a0P10.step40386a (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun _ => ⟨rfl,rfl,rfl,by decide⟩) (fun m on pc run => bodyKeeps .collect m on (by rw [pc]; decide) run)
theorem adv403874 : Advances 0x403874 :=
  adv_keep F4011a0P10.step403874 (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .collect m on (by rw [pc]; decide) run)
theorem adv40387f : Advances 0x40387f :=
  adv_keep F4011a0P10.step40387f (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .collect m on (by rw [pc]; decide) run)
theorem adv40388a : Advances 0x40388a :=
  adv_keep F4011a0P10.step40388a (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .collect m on (by rw [pc]; decide) run)
theorem adv403892 : Advances 0x403892 :=
  adv_copy F4011a0P10.step403892 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl rfl
    (assignFast F4011a0P10.row403892 .rdi (.copy .r13) (fun _ _ _ eff => eff.writes))

theorem adv4039a1 : Advances 0x4039a1 :=
  adv_keep F4011a0P10.step4039a1 (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .failure m on (by rw [pc]; decide) run)
theorem adv4039ac : Advances 0x4039ac :=
  adv_keep F4011a0P10.step4039ac (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .failure m on (by rw [pc]; decide) run)
theorem adv4039b7 : Advances 0x4039b7 :=
  adv_keep F4011a0P10.step4039b7 (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) rfl rfl rfl
    (fun l => absurd l (by decide)) (fun m on pc run => bodyKeeps .failure m on (by rw [pc]; decide) run)
theorem adv4039bf : Advances 0x4039bf :=
  adv_copy F4011a0P10.step4039bf (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl rfl
    (assignFast F4011a0P10.row4039bf .rdi (.copy .r15) (fun _ _ _ eff => eff.writes))

/-! ### Instances: the wait4 wrapper prelude keeps RDI -/

theorem adv_wrapper {p q : Nat} {se : StackEffect}
    (spec : StepSpec (BitVec.ofNat 64 p) (.ord se (.fall (BitVec.ofNat 64 q))))
    (hp : p < 2^64) (hq : q < 2^64) (dp : rdiTid p = true) (dq : rdiTid q = true) (lq : lanePC q = true)
    (cq : carrier q = none) (kq : killCall q = none)
    (deadQ : deadPC q = false) (tq : tailPC q = false) (fq : forkPC q = false)
    (keep : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP = BitVec.ofNat 64 p → Engine.step P s (.run i) = .next u es → u.regValue .rdi = s.regValue .rdi) :
    Advances p :=
  adv_fall spec hp hq deadQ tq fq (fun l => absurd (lq.symm.trans l) (by decide))
    (fun m on pc run F => facts_rdi dp cq kq dq (by intro e; subst e; simp [rdiTid] at dq)
      (by intro e; subst e; simp [rdiTid] at dq) (same_get (keep m on pc run)) F)

theorem adv400260 : Advances 0x400260 :=
  adv_wrapper F400260.step400260 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m on pc run => (F400260.row400260.step m on pc run).1.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl)
theorem adv400262 : Advances 0x400262 :=
  adv_wrapper F400260.step400262 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m on pc run => (F400260.row400262.step m on pc run).1.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl)
theorem adv400265 : Advances 0x400265 :=
  adv_wrapper F400260.step400265 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m on pc run => (F400260.row400265.step m on pc run).1.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl)
theorem adv400268 : Advances 0x400268 :=
  adv_wrapper F400260.step400268 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m on pc run => (F400260.row400268.step m on pc run).1.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl)
theorem adv40026b : Advances 0x40026b :=
  adv_wrapper F400260.step40026b (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m on pc run => (F400260.row40026b.step m on pc run).1.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl)

end ProvableZdr.Gate.Proof.Sub.MTruncate

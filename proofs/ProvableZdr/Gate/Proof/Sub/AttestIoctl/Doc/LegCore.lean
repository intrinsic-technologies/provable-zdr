import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Contracts
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Base
import ProvableZdr.Gate.Census.Rows.F405e40
import ProvableZdr.Gate.Census.Rows.F405e49
import ProvableZdr.Gate.Census.Rows.F405e60
import ProvableZdr.Gate.Census.Rows.F405e30
import ProvableZdr.Gate.Census.Rows.F4003f0
import ProvableZdr.Gate.Census.Rows.F400083

/-! # The skeleton of a decoder leg

A decoder contract (`Leg sites rets R`) goes from a RET of the function back to its CALL. This
file has the parts every contract shares, parametrised by the CALL sites, the RET set and a
per-instruction body fact.

* `ret_split`: at a gate RET whose top frame comes from `site`, the history splits at that CALL
  (`ret_origin_of_slot`): the CALL edge, its invariant, the body `FrameInterval body []`, the
  `DispatcherPath` through the body, and what the RET does (`RIP` = the frame's continuation,
  memory unchanged, `rsp` back to the CALL's).
* `field_in_frame2`: `field_in_leaf_frame` with a second, dead mode. A live state keeps the
  stack, pops it (a RET), or pushes into a dead state; a dead state keeps or pushes and never
  pops (only a retire leaves it, and a frame interval has no retire). So inside the body every
  state is live with no younger frame, or dead.
* `PanicDead`: the dead mode of the panics `slice_index_fail`, `panic_bounds_check`,
  `unwrap_failed` down to `gate_stop`'s retire (`panicDead_step`, `panicDead_ret`), and
  `panic_call`, the live step into it.
* `LegS sites rets R`: `Leg` with the top frame too, `callStack h0 = ⟨call, 5⟩ :: callStack pre`
  (a caller holding its inner frame then knows which CALL it is). `LegS.leg` forgets it.
* `leg_core` (**the main lemma**): `LegS sites rets R` from a body fact `Body s t` (`s` the CALL
  state, `t` a state of the body) given at the CALL edge (`enter`), kept by non-own edges
  (`same`), advanced by each own instruction (`run`) and turned into `R` by the RET (`exit`).
  `solo` gives `Solo pid1` at a body state (for decoders: `DecSolo.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge CallSetup

/-! ### Histories and paths -/

theorem path_split2 {a : KernelState} {xs ys : List Edge} {t : KernelState}
    (p : DispatcherPath a (xs ++ ys) t) : ∃ m, DispatcherPath a xs m ∧ DispatcherPath m ys t := by
  induction xs generalizing a with
  | nil => exact ⟨a, .nil, p⟩
  | cons x xs ih =>
    cases p with
    | cons step allow rest =>
      obtain ⟨m, p1, p2⟩ := ih rest
      exact ⟨m, .cons step allow p1, p2⟩

/-- The last edge of a path, with the invariant at its source. -/
theorem snoc_step {pre past : List Edge} {e : Edge} {start t w}
    (whole : DispatcherPath start (past ++ [e]) t)
    (full : Invariant installed (pre ++ (past ++ [e])) t w) :
    t = e.after ∧ DispatcherPath start past e.before ∧
      (∃ v, Invariant installed (pre ++ past) e.before v) ∧
      Engine.step P e.before e.decision = .next e.after e.events := by
  rw [← List.append_assoc] at full
  obtain ⟨v, arch⟩ := full.prefix (pre ++ past).length e (by simp)
  have prior : Invariant installed (pre ++ past) e.before v := by
    simpa only [List.take_left] using arch
  obtain ⟨mid, earlier, tail⟩ := path_split2 whole
  cases tail with
  | cons run _ rest =>
    cases rest
    exact ⟨rfl, earlier, ⟨v, prior⟩, run⟩

/-! ### Two-mode fields in a frame -/

/-- Inside a frame interval, a live field `S` that keeps the stack, pops it, or pushes into a
dead field `D` that never pops: every state is live with no younger frame, or dead (the end state,
and the source of every edge). -/
theorem field_in_frame2 (S D : KernelState → Prop)
    (live : ∀ {h w h' w'} {e : Edge}, Invariant installed h e.before w →
      Invariant installed h' e.after w' → S e.before →
      Engine.step P e.before e.decision = .next e.after e.events →
      (stackChange e = .keep ∧ S e.after) ∨ stackChange e = .pop ∨
        ∃ g, stackChange e = .push g ∧ D e.after)
    (dead : ∀ {h w} {e : Edge}, Invariant installed h e.before w → D e.before →
      Engine.step P e.before e.decision = .next e.after e.events →
      ((stackChange e = .keep ∨ ∃ g, stackChange e = .push g) ∧ D e.after) ∨
        stackChange e = .retire)
    {pre body : List Edge} {above : List CallFrame} {start s w}
    (initial : S start) (interval : FrameInterval body above)
    (path : DispatcherPath start body s) (inv : Invariant installed (pre ++ body) s w) :
    ((above = [] ∧ S s) ∨ D s) ∧ ∀ y ∈ body, S y.before ∨ D y.before := by
  have every : ∀ {body : List Edge} {e : Edge}, (∀ y ∈ body, S y.before ∨ D y.before) →
      S e.before ∨ D e.before → ∀ y ∈ body ++ [e], S y.before ∨ D y.before := by
    intro body e past here y mem
    rcases List.mem_append.mp mem with m | m
    · exact past y m
    · rw [List.mem_singleton.mp m]; exact here
  induction interval generalizing s w with
  | start =>
    cases path
    exact ⟨.inl ⟨rfl, initial⟩, fun y mem => by cases mem⟩
  | keep _ kept ih =>
    obtain ⟨rfl, p1, ⟨v, prior⟩, run⟩ := snoc_step path inv
    obtain ⟨now, past⟩ := ih p1 prior
    refine ⟨?_, every past (now.imp (fun h => h.2) id)⟩
    rcases now with ⟨empty, old⟩ | old
    · rcases live prior inv old run with ⟨_, next⟩ | pop | ⟨g, push, _⟩
      · exact .inl ⟨empty, next⟩
      · rw [kept] at pop; cases pop
      · rw [kept] at push; cases push
    · rcases dead prior old run with ⟨_, next⟩ | ret
      · exact .inr next
      · rw [kept] at ret; cases ret
  | push _ pushed ih =>
    obtain ⟨rfl, p1, ⟨v, prior⟩, run⟩ := snoc_step path inv
    obtain ⟨now, past⟩ := ih p1 prior
    refine ⟨?_, every past (now.imp (fun h => h.2) id)⟩
    rcases now with ⟨_, old⟩ | old
    · rcases live prior inv old run with ⟨keep, _⟩ | pop | ⟨g, _, next⟩
      · rw [pushed] at keep; cases keep
      · rw [pushed] at pop; cases pop
      · exact .inr next
    · rcases dead prior old run with ⟨_, next⟩ | ret
      · exact .inr next
      · rw [pushed] at ret; cases ret
  | pop _ popped ih =>
    obtain ⟨rfl, p1, ⟨v, prior⟩, run⟩ := snoc_step path inv
    obtain ⟨now, past⟩ := ih p1 prior
    refine ⟨?_, every past (now.imp (fun h => h.2) id)⟩
    rcases now with ⟨empty, _⟩ | old
    · cases empty
    · rcases dead prior old run with ⟨keep | ⟨g, push⟩, _⟩ | ret
      · rw [popped] at keep; cases keep
      · rw [popped] at push; cases push
      · rw [popped] at ret; cases ret

/-! ### The RET back to its CALL -/

/-- A RET of the gate text. -/
def GateRet (pc : Nat) : Prop :=
  0x400000 ≤ pc ∧ pc < 0x407000 ∧ Qemu.image.byte (0x23000 + (pc - 0x400000)) = 0xc3

/-- At a gate RET whose top frame comes from the CALL at `site`: the CALL edge, the body, and
what the RET does. -/
theorem ret_split (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn)
    {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i} {site : Nat}
    (inv0 : Invariant installed h0 e0.before w0) (sel0 : Control.selected e0.before)
    (ret : GateRet e0.before.RIP.toNat)
    (step : Engine.step P e0.before (.run i) = .next e0.after e0.events)
    (chain : [site] <+: Sub.Kept.callSites h0) :
    ∃ pre f body c j, h0 = pre ++ f.edge :: body ∧ callStack h0 = f :: callStack pre ∧
      Sub.Kept.callSites h0 = site :: Sub.Kept.callSites pre ∧
      Invariant installed pre f.edge.before c ∧ Control.selected f.edge.before ∧
      f.edge.before.RIP.toNat = site ∧ f.edge.decision = .run j ∧
      gateCallLength site = some f.length ∧
      Engine.step P f.edge.before (.run j) = .next f.edge.after f.edge.events ∧
      FrameInterval body [] ∧ DispatcherPath f.edge.after body e0.before ∧
      e0.after.external = e0.before.external ∧ e0.after.RIP = f.continuation ∧
      stackPtr e0.after = stackPtr f.edge.before := by
  obtain ⟨lo, hi, op⟩ := ret
  obtain ⟨f, older, head, top⟩ := retAligned inv0 sel0 lo hi op
  have member : f ∈ callStack h0 := head ▸ List.mem_cons_self
  have saved := liveFrames inv0 f member
  obtain ⟨ip, _, ext⟩ := gate_ret_step inv0.endpoint.refined.machine sel0 lo hi op step
  have selU : Control.selected e0.after := by simpa only [Control.selected, ext] using sel0
  have landed : parentAt e0.after e0.after.RIP := ⟨_, Control.activeContext selU.1 selU.2, rfl⟩
  obtain ⟨pre, body, c, j, split, olderEq, interval, arch, decision, selC, _, _, _, _, _, sp⟩ :=
    ret_origin_of_slot inv0 sel0 lo hi op step landed head saved top
  have callPC : f.edge.before.RIP.toNat = site := by
    have hd : (Sub.Kept.callSites h0).head? = some f.edge.before.RIP.toNat := by
      simp [Sub.Kept.callSites, head]
    obtain ⟨rest, eq⟩ := chain
    rw [← eq] at hd
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hd
    exact hd.symm
  have sites : Sub.Kept.callSites h0 = site :: Sub.Kept.callSites pre := by
    simp [Sub.Kept.callSites, head, olderEq, callPC]
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin member
  obtain ⟨st, path⟩ := last_segment (e := f.edge) (split ▸ inv0.reached)
  rw [decision] at st
  refine ⟨pre, f, body, c, j, split, by rw [head, olderEq], sites, arch, selC, callPC, decision,
    callPC ▸ len, st, interval, path, ext, ?_, sp⟩
  exact ip.trans (saved.stackTop_eq sel0 top)

/-! ### The strong form of `Leg` -/

/-- `Leg`, with the top frame of the RET's history: it is the CALL's (length 5). -/
def LegS (sites rets : List Nat) (R : KernelState → KernelState → Prop) : Prop :=
  ∀ {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i} {site : Nat},
    Invariant installed h0 e0.before w0 → Control.selected e0.before →
    e0.before.RIP.toNat ∈ rets → e0.decision = .run i →
    Engine.step P e0.before (.run i) = .next e0.after e0.events →
    site ∈ sites → [site] <+: Sub.Kept.callSites h0 →
    ∃ pre call body c, h0 = pre ++ call :: body ∧
      callStack h0 = ⟨call, 5⟩ :: callStack pre ∧
      Sub.Kept.callSites h0 = site :: Sub.Kept.callSites pre ∧
      Invariant installed pre call.before c ∧ Control.selected call.before ∧
      call.before.RIP.toNat = site ∧ CalleeSaved call.before e0.after ∧ R call.before e0.after ∧
      ∀ y ∈ call :: body, Control.selected y.before

/-! ### The dead mode: the panics -/

/-- The panic code below a decoder: `slice_index_fail`, `panic_bounds_check`, `unwrap_failed`,
`panic_fmt`, `rust_begin_unwind`, and `gate_stop`'s retire. -/
def panicPCs : List Nat :=
  [0x405e40, 0x405e41, 0x405e44, 0x405e49, 0x405e4a, 0x405e4d, 0x405e60, 0x405e61, 0x405e64,
    0x405e30, 0x405e31, 0x405e34, 0x4003f0, 0x4003f1, 0x400083]

/-- PID 1 alone, inside the panic code. -/
def PanicDead (t : KernelState) : Prop := Solo pid1 t ∧ t.RIP.toNat ∈ panicPCs

private theorem dead_of_tables {t u : KernelState} (solo : Solo pid1 t) (tables : KernelTables t u)
    {next : BitVec 64} (ip : u.RIP = next) (mem : next.toNat ∈ panicPCs) : PanicDead u :=
  ⟨solo.of_tables tables, by rw [ip]; exact mem⟩

private theorem dead_plain {h t w i u es} (inv : Invariant installed h t w)
    (sel : Control.selected t) (solo : Solo pid1 t) (row : GateEffectSite) (atRow : t.RIP = row.pc)
    (st : Engine.step P t (.run i) = .next u es) {next : BitVec 64} (ip : u.RIP = next)
    (mem : next.toNat ∈ panicPCs) (keep : stackChange ⟨t, .run i, u, es⟩ = .keep) :
    ((stackChange ⟨t, .run i, u, es⟩ = .keep ∨ ∃ g, stackChange ⟨t, .run i, u, es⟩ = .push g) ∧
      PanicDead u) ∨ stackChange ⟨t, .run i, u, es⟩ = .retire :=
  .inl ⟨.inl keep, dead_of_tables solo
    (kernelTables_of_effect (row.step inv.endpoint.refined.machine sel atRow st).1) ip mem⟩

private theorem dead_call {h t w i u es} {pc dest : BitVec 64} (inv : Invariant installed h t w)
    (sel : Control.selected t) (solo : Solo pid1 t) (ip : t.RIP = pc)
    (st : Engine.step P t (.run i) = .next u es)
    (direct : gateCallLength pc.toNat = some 5) (target : relativeBranchAt pc.toNat = some dest)
    (mem : dest.toNat ∈ panicPCs) :
    ((stackChange ⟨t, .run i, u, es⟩ = .keep ∨ ∃ g, stackChange ⟨t, .run i, u, es⟩ = .push g) ∧
      PanicDead u) ∨ stackChange ⟨t, .run i, u, es⟩ = .retire := by
  obtain ⟨_, ⟨_, push⟩, next, _⟩ :=
    Census.stepSpec_of_direct_call (pc := pc) direct target inv sel ip st
  obtain ⟨_, _, _, _, tables, _⟩ := Receive.direct_call_exec inv.endpoint.refined.machine sel
    (ip ▸ direct) (ip ▸ target) st
  exact .inl ⟨.inr ⟨_, push⟩, dead_of_tables solo tables next mem⟩

/-- A step of the panic code stays in it (keeping or pushing), or retires at `gate_stop`. -/
theorem panicDead_step {h t w d u es} (inv : Invariant installed h t w) (old : PanicDead t)
    (st : Engine.step P t d = .next u es) :
    ((stackChange ⟨t, d, u, es⟩ = .keep ∨ ∃ g, stackChange ⟨t, d, u, es⟩ = .push g) ∧
      PanicDead u) ∨ stackChange ⟨t, d, u, es⟩ = .retire := by
  obtain ⟨solo, pc⟩ := old
  have sel := Receive.selected_of_solo solo
  by_cases own : ∃ i, d = .run i
  · obtain ⟨i, rfl⟩ := own
    simp only [panicPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
    rcases pc with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
    · obtain ⟨_, ⟨_, keep⟩, next, _⟩ := Census.F405e40.step405e40 inv sel (BitVec.eq_of_toNat_eq pc) st
      exact dead_plain inv sel solo Census.F405e40.row405e40 (BitVec.eq_of_toNat_eq pc) st next (by decide) keep
    · obtain ⟨_, ⟨_, keep⟩, next, _⟩ := Census.F405e40.step405e41 inv sel (BitVec.eq_of_toNat_eq pc) st
      exact dead_plain inv sel solo Census.F405e40.row405e41 (BitVec.eq_of_toNat_eq pc) st next (by decide) keep
    · exact dead_call (pc := 0x405e44) (dest := 0x405e30) inv sel solo (BitVec.eq_of_toNat_eq pc) st (by decide +kernel) (by decide +kernel) (by decide)
    · obtain ⟨_, ⟨_, keep⟩, next, _⟩ := Census.F405e49.step405e49 inv sel (BitVec.eq_of_toNat_eq pc) st
      exact dead_plain inv sel solo Census.F405e49.row405e49 (BitVec.eq_of_toNat_eq pc) st next (by decide) keep
    · obtain ⟨_, ⟨_, keep⟩, next, _⟩ := Census.F405e49.step405e4a inv sel (BitVec.eq_of_toNat_eq pc) st
      exact dead_plain inv sel solo Census.F405e49.row405e4a (BitVec.eq_of_toNat_eq pc) st next (by decide) keep
    · exact dead_call (pc := 0x405e4d) (dest := 0x405e30) inv sel solo (BitVec.eq_of_toNat_eq pc) st (by decide +kernel) (by decide +kernel) (by decide)
    · obtain ⟨_, ⟨_, keep⟩, next, _⟩ := Census.F405e60.step405e60 inv sel (BitVec.eq_of_toNat_eq pc) st
      exact dead_plain inv sel solo Census.F405e60.row405e60 (BitVec.eq_of_toNat_eq pc) st next (by decide) keep
    · obtain ⟨_, ⟨_, keep⟩, next, _⟩ := Census.F405e60.step405e61 inv sel (BitVec.eq_of_toNat_eq pc) st
      exact dead_plain inv sel solo Census.F405e60.row405e61 (BitVec.eq_of_toNat_eq pc) st next (by decide) keep
    · exact dead_call (pc := 0x405e64) (dest := 0x405e30) inv sel solo (BitVec.eq_of_toNat_eq pc) st (by decide +kernel) (by decide +kernel) (by decide)
    · obtain ⟨_, ⟨_, keep⟩, next, _⟩ := Census.F405e30.step405e30 inv sel (BitVec.eq_of_toNat_eq pc) st
      exact dead_plain inv sel solo Census.F405e30.row405e30 (BitVec.eq_of_toNat_eq pc) st next (by decide) keep
    · obtain ⟨_, ⟨_, keep⟩, next, _⟩ := Census.F405e30.step405e31 inv sel (BitVec.eq_of_toNat_eq pc) st
      exact dead_plain inv sel solo Census.F405e30.row405e31 (BitVec.eq_of_toNat_eq pc) st next (by decide) keep
    · exact dead_call (pc := 0x405e34) (dest := 0x4003f0) inv sel solo (BitVec.eq_of_toNat_eq pc) st (by decide +kernel) (by decide +kernel) (by decide)
    · obtain ⟨_, ⟨_, keep⟩, next, _⟩ := Census.F4003f0.step4003f0 inv sel (BitVec.eq_of_toNat_eq pc) st
      exact dead_plain inv sel solo Census.F4003f0.row4003f0 (BitVec.eq_of_toNat_eq pc) st next (by decide) keep
    · exact dead_call (pc := 0x4003f1) (dest := 0x400083) inv sel solo (BitVec.eq_of_toNat_eq pc) st (by decide +kernel) (by decide +kernel) (by decide)
    · exact .inr (Census.F400083.step400083 inv sel (BitVec.eq_of_toNat_eq pc) st).2.1.2
  · obtain view | no := solo.interleaving (fun _ _ => False)
      (fun i eq _ => own ⟨i, eq⟩) st
    · have same : u.RIP = t.RIP := (congrArg (fun x : KernelState => x.RIP) view.cpu).trans rfl
      exact .inl ⟨.inl (stackChange_of_nonrun (fun i eq => own ⟨i, eq⟩)), view.solo solo,
        by rw [same]; exact pc⟩
    · exact no.elim

/-- No RET of a decoder is panic code. -/
theorem panicDead_ret {rets : List Nat} (apart : rets.all (fun r => !panicPCs.contains r) = true)
    {t : KernelState} (dead : PanicDead t) : t.RIP.toNat ∉ rets := by
  intro mem
  have := List.all_eq_true.mp apart _ mem
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
  exact this dead.2

/-- A live CALL into the panic code: it pushes, into `PanicDead`. -/
theorem panic_call {h t w i u es} {pc dest : BitVec 64} (inv : Invariant installed h t w)
    (sel : Control.selected t) (solo : Solo pid1 t) (ip : t.RIP = pc)
    (st : Engine.step P t (.run i) = .next u es)
    (direct : gateCallLength pc.toNat = some 5) (target : relativeBranchAt pc.toNat = some dest)
    (mem : dest.toNat ∈ panicPCs) :
    ∃ g, stackChange ⟨t, .run i, u, es⟩ = .push g ∧ PanicDead u := by
  obtain ⟨_, ⟨_, push⟩, next, _⟩ :=
    Census.stepSpec_of_direct_call (pc := pc) direct target inv sel ip st
  obtain ⟨_, _, _, _, tables, _⟩ := Receive.direct_call_exec inv.endpoint.refined.machine sel
    (ip ▸ direct) (ip ▸ target) st
  exact ⟨_, push, dead_of_tables solo tables next mem⟩

/-! ### The main lemma -/

/-- **The leg skeleton.** A contract `LegS sites rets R` from a body fact `Body s t`, where `s`
is the CALL state and `t` a state of the body:
* `sitesCall`: the CALL sites are 5-byte CALLs; `retsGate`: the RETs are gate RETs, not panic
  code;
* `enter`: the CALL edge gives the body fact at its after-state;
* `solo`: PID 1 is alone at a selected body state;
* `same`: an edge that leaves PID 1's view intact keeps the body fact;
* `run`: PID 1's own instruction at a body state that is not a RET (with the invariant at both
  ends) keeps the stack and the body fact, or calls into the panic code;
* `saved`: at a RET, the body fact has the CALL's `rbx rbp r12–r15` (`rsp` comes from the frame);
* `exit`: PID 1's RET at a body state gives `R`. -/
theorem leg_core (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) {sites rets : List Nat}
    {R : KernelState → KernelState → Prop} (Body : KernelState → KernelState → Prop)
    (sitesCall : ∀ site ∈ sites, gateCallLength site = some 5)
    (retsGate : ∀ r ∈ rets, GateRet r)
    (retsLive : rets.all (fun r => !panicPCs.contains r) = true)
    (enter : ∀ {h c j} {e : Edge}, Invariant installed h e.before c → Control.selected e.before →
      e.before.RIP.toNat ∈ sites → Engine.step P e.before (.run j) = .next e.after e.events →
      Control.selected e.after ∧ Body e.before e.after)
    (solo : ∀ s {h t w}, Invariant installed h t w → Control.selected t → Body s t →
      Solo pid1 t)
    (same : ∀ s {t u}, SameProcessView t u → Body s t → Body s u)
    (run : ∀ s {h t w h' w' i u es}, Invariant installed h t w → Invariant installed h' u w' →
      Control.selected t → Body s t →
      t.RIP.toNat ∉ rets → Engine.step P t (.run i) = .next u es →
      (stackChange ⟨t, .run i, u, es⟩ = .keep ∧ Control.selected u ∧ Body s u) ∨
        ∃ g, stackChange ⟨t, .run i, u, es⟩ = .push g ∧ PanicDead u)
    (saved : ∀ s t, Body s t → t.RIP.toNat ∈ rets →
      ∀ r ∈ [X86.Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], t.regValue r = s.regValue r)
    (exit : ∀ s {h t w i u es}, Invariant installed h t w → Control.selected t → Body s t →
      t.RIP.toNat ∈ rets → Engine.step P t (.run i) = .next u es →
      u.external = t.external → stackPtr u = stackPtr t + 8 → R s u) :
    LegS sites rets R := by
  intro h0 e0 w0 i site inv0 sel0 ret _dec step mem chain
  obtain ⟨pre, f, body, c, j, split, stackEq, sitesEq, arch, selC, callPC, decision, len, stC,
    interval, path, _, _, spRet⟩ :=
    ret_split retAligned liveFrames inv0 sel0 (retsGate _ ret) step chain
  have five : f.length = 5 := by
    have := sitesCall site mem
    rw [len] at this
    exact Option.some.inj this
  have frameEq : f = ⟨f.edge, 5⟩ := by
    cases f
    simp only at five
    rw [five]
  refine ⟨pre, f.edge, body, c, split, frameEq ▸ stackEq, sitesEq, arch, selC, callPC, ?_⟩
  suffices key : (∀ r ∈ [X86.Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
      e0.before.regValue r = f.edge.before.regValue r) ∧ R f.edge.before e0.after ∧
      ∀ y ∈ f.edge :: body, Control.selected y.before by
    obtain ⟨lo, hi, op⟩ := retsGate _ ret
    refine ⟨fun r mem => ?_, key.2.1, key.2.2⟩
    by_cases isRsp : r = .rsp
    · subst isRsp
      exact spRet
    · have kept := Sub.Kept.regSpec_ret lo hi op inv0 sel0 rfl step r (by simpa using isRsp)
      rw [kept]
      apply key.1 r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      rcases mem with h | h | h | h | h | h | h
      all_goals first | exact (isRsp h).elim | (subst h; simp)
  let s := f.edge.before
  have first := enter arch selC (callPC ▸ mem) stC
  have invB : Invariant installed ((pre ++ [f.edge]) ++ body) e0.before w0 := by
    simpa [split] using inv0
  have walk := field_in_frame2 (fun t => Control.selected t ∧ Body s t) PanicDead
    (fun {h w h' w'} {e} src dst old st => by
      obtain ⟨t, d, u, es⟩ := e
      obtain ⟨selT, body⟩ := old
      by_cases own : ∃ i, d = .run i
      · obtain ⟨i, rfl⟩ := own
        by_cases atRet : t.RIP.toNat ∈ rets
        · obtain ⟨lo, hi, op⟩ := retsGate _ atRet
          exact .inr (.inl (gate_ret_execution src.endpoint.refined.machine selT lo hi op st).2.1)
        · rcases run s src dst selT body atRet st with ⟨keep, selU, next⟩ | dead
          · exact .inl ⟨keep, selU, next⟩
          · exact .inr (.inr dead)
      · obtain view | no := (solo s src selT body).interleaving (fun _ _ => False)
          (fun i eq _ => own ⟨i, eq⟩) st
        · exact .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i, eq⟩),
            Receive.selected_of_solo (view.solo (solo s src selT body)), same s view body⟩
        · exact no.elim)
    (fun {h w} {e} src old st => by
      obtain ⟨t, d, u, es⟩ := e
      exact panicDead_step src old st)
    first interval path invB
  obtain ⟨final, every⟩ := walk
  have quiet : ∀ y ∈ f.edge :: body, Control.selected y.before := by
    intro y mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact selC
    · rcases every y m with ⟨selY, _⟩ | dead
      · exact selY
      · exact Receive.selected_of_solo dead.1
  rcases final with ⟨_, selE, atE⟩ | dead
  · obtain ⟨lo, hi, op⟩ := retsGate _ ret
    obtain ⟨_, sp, ext⟩ := gate_ret_step inv0.endpoint.refined.machine sel0 lo hi op step
    exact ⟨saved s _ atE ret, exit s inv0 sel0 atE ret step ext sp, quiet⟩
  · exact (panicDead_ret retsLive dead ret).elim

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc

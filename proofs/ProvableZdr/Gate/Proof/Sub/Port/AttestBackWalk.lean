import ProvableZdr.Gate.Proof.Sub.Port.Leg.CallHistory
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Census.Rows.F4011a0P06

/-! # The way back from the ATTEST encoder's length load 0x402eb8 to the encoder start 0x402d7e

Uses the gate's carried facts in place of a standalone forward stack invariant: the stack
alignment (`inv.extra.stack.toSS`), PID 1's top-slot chain and RSP bounds (`inv.extra.pid1Frames`).

Supports `AttestCursor143` and `AttestPreIoctlScalar` via layer-A path lemmas.
Between 0x402d7e and the load at 0x402eb8 the code is straight, with six calls (memset at 0x402d90;
tstr at 0x402df9, 0x402e47, 0x402e89; bstr at 0x402e68, 0x402eab) and exits only to the failure path.
This file builds the walk back as a chain of segments. Each segment gives `BackTo`: the history
splits at an earlier state where PID 1 runs at a known PC, and the edges in between hold no PID-1 run
at 0x402eb8.

Provides the segment relation, its composition, the straight segments
(`NoExceptionalIncoming.visible_history`), and "no child" at selected encoder states (the encoder
is outside `ChildWindow`). -/

namespace ProvableZdr.Gate.Proof.AttestWalk
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup CryptoBridge Receive

/-- No PID-1 instruction at the length load 0x402eb8 among these edges. -/
def NoLoadRun (steps : List Edge) : Prop := ∀ e ∈ steps, parentInstruction e ≠ some 0x402eb8

/-- From the state `x` with history `H`, the history goes back to an earlier state `a` where PID 1
is selected at `pc`; the edges from `a` to `x` hold no PID-1 run at 0x402eb8. -/
def BackTo (H : List Edge) (x : KernelState) (pc : BitVec 64) : Prop :=
  ∃ front a steps c, H = front ++ steps ∧ Invariant installed front a c ∧ Control.selected a ∧
    a.RIP = pc ∧ DispatcherPath a steps x ∧ NoLoadRun steps

theorem path_append {a m t : KernelState} {xs ys : List Edge}
    (p1 : DispatcherPath a xs m) (p2 : DispatcherPath m ys t) : DispatcherPath a (xs ++ ys) t := by
  induction p1 with
  | nil => exact p2
  | cons step allow _ ih => exact .cons step allow (ih p2)

/-- Segments compose. -/
theorem BackTo.trans {H : List Edge} {x : KernelState} {p q : BitVec 64} (one : BackTo H x p)
    (two : ∀ {front a c}, Invariant installed front a c → Control.selected a → a.RIP = p →
      BackTo front a q) : BackTo H x q := by
  obtain ⟨front, a, steps, c, rfl, invA, selA, pcA, path, nr⟩ := one
  obtain ⟨front', a', steps', c', rfl, inv', sel', pc', path', nr'⟩ := two invA selA pcA
  refine ⟨front', a', steps' ++ steps, c', by simp, inv', sel', pc', path_append path' path, ?_⟩
  intro e mem
  rcases List.mem_append.mp mem with m | m
  · exact nr' e m
  · exact nr e m

/-- **A straight segment.** If the PCs `p.pc 0 … p.pc p.steps` are entered only in order
(`NoExceptionalIncoming`) and none of `p.pc 0 … p.pc (p.steps - 1)` is 0x402eb8, a selected state at
`p.pc p.steps` goes back to one at `p.pc 0`. -/
theorem back_straight {p : InstructionPath} (safe : NoExceptionalIncoming p) {n : Nat}
    (len : p.steps = n + 1) (away : ∀ j < p.steps, p.pc (j + 1) ≠ 0x400000)
    (pcs : ∀ j < p.steps, p.pc j ≠ 0x402eb8)
    {H : List Edge} {x : KernelState} {w : Cursor} (inv : Invariant installed H x w)
    (sel : Control.selected x) (atEnd : x.RIP = p.pc p.steps) : BackTo H x (p.pc 0) := by
  obtain ⟨pre, suffix, hEq, seq, _⟩ := NoExceptionalIncoming.visible_history safe inv away
    (Nat.le_refl _) ⟨_, Control.activeContext sel.1 sel.2, atEnd⟩
  rw [len, List.range_succ_eq_map, List.map_cons, List.map_map] at seq
  obtain ⟨i0, e0, r0, rfl, _, run0, seq0⟩ := List.filterMap_eq_cons_iff.mp seq
  obtain ⟨_, _, sel0, ip0⟩ := parentInstruction_source run0
  have split : H = (pre ++ i0) ++ e0 :: r0 := by rw [hEq]; simp
  obtain ⟨c, inv0⟩ := inv_step_source inv split
  obtain ⟨st, path⟩ := last_segment (e := e0) (split ▸ inv.reached)
  refine ⟨pre ++ i0, e0.before, e0 :: r0, c, split, inv0, sel0, ip0, .cons st (fun _ => trivial) path, ?_⟩
  intro e mem hpi
  have inL : (0x402eb8 : BitVec 64) ∈ (e0 :: r0).filterMap parentInstruction :=
    List.mem_filterMap.mpr ⟨e, mem, hpi⟩
  simp only [List.filterMap_cons, run0] at inL
  rw [seq0] at inL
  simp only [List.mem_cons, List.mem_map, List.mem_range, Function.comp] at inL
  rcases inL with hz | ⟨j, hj, hpc⟩
  · exact pcs 0 (by rw [len]; omega) hz.symm
  · exact pcs (j + 1) (by rw [len]; omega) hpc

/-- A selected PID 1 outside `ChildWindow` has no outstanding child (the copy of
`CallSetup.selected_outside_no_child`, whose file is outside the build). -/
theorem noChild_outside {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (out : ¬ ChildWindow s.RIP.toNat) : outstandingChild h = none := by
  cases child : outstandingChild h with
  | none => rfl
  | some tid => exact (out (inv.endpoint.refined.lifetime.parent tid child sel.1 sel.2)).elim

/-! ## Part 2: no run at 0x402eb8 under a live encoder call; the activation certificate -/

/-- The six encoder CALLs between 0x402d7e and 0x402eb8 (memset at 0x402d90, tstr at 0x402df9,
0x402e47 and 0x402e89, bstr at 0x402e68 and 0x402eab). -/
def encCalls : List (BitVec 64) := [0x402d90, 0x402df9, 0x402e47, 0x402e68, 0x402e89, 0x402eab]

theorem encCalls_rspIn : ∀ c ∈ encCalls, Sub.Pid1Stack.rspIn c.toNat = (0x4479d0, 0x4479d0) := by
  intro c mem
  simp only [encCalls, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel : Sub.Pid1Stack.rspIn 0x402d90 = (0x4479d0, 0x4479d0))
  · exact (by decide +kernel : Sub.Pid1Stack.rspIn 0x402df9 = (0x4479d0, 0x4479d0))
  · exact (by decide +kernel : Sub.Pid1Stack.rspIn 0x402e47 = (0x4479d0, 0x4479d0))
  · exact (by decide +kernel : Sub.Pid1Stack.rspIn 0x402e68 = (0x4479d0, 0x4479d0))
  · exact (by decide +kernel : Sub.Pid1Stack.rspIn 0x402e89 = (0x4479d0, 0x4479d0))
  · exact (by decide +kernel : Sub.Pid1Stack.rspIn 0x402eab = (0x4479d0, 0x4479d0))

/-- **No PID-1 run at 0x402eb8 under a live encoder call.** At 0x402eb8 (gate_phase's body) the
stack alignment puts gate_phase's own frame on top, with slot 0x447ff8, and the top-slot chain
puts every live slot at or above the top slot. An encoder CALL runs at RSP = 0x4479d0 (the RSP
table, by the archived bounds at the CALL), so its frame's slot is 0x4479c8, below 0x447ff8. -/
theorem no_load_under_frame {h : List Edge} {s : KernelState} {w : Cursor}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x402eb8)
    {above : List CallFrame} {F : CallFrame} {rest : List CallFrame}
    (cs : callStack h = above ++ F :: rest) (call : F.edge.before.RIP ∈ encCalls) : False := by
  have aligned := inv.extra.stack.toSS.visible _ (Control.activeContext sel.1 sel.2)
  unfold Census.AlignedAt at aligned
  have fo : Census.FrameTable.frameOf s.RIP.toNat = .rel 18446744073709550040 .phase := by
    rw [pc]
    decide +kernel
  rw [show (Machine.ThreadContext.capture s).RIP = s.RIP from rfl, fo] at aligned
  obtain ⟨f, tail, cs', _, phase, _, _, _⟩ := aligned
  obtain ⟨_, _, _, _, fslot, _, _⟩ := phase rfl
  have memF : F ∈ callStack h := by rw [cs]; simp
  have linked := inv.extra.pid1Frames.2.2.1.linked
  rw [cs'] at linked
  have lo := (Sub.Pid1Stack.linked_bounds linked F (cs' ▸ memF)).1
  rw [fslot] at lo
  obtain ⟨_, l, u⟩ := Sub.Pid1Stack.frame_source inv
    (fun split => (Sub.Kept.past_of_inv inv split).frames.2.1) memF
  rw [encCalls_rspIn _ call] at l u
  have sp : X86Proofs.stackPtr F.edge.before = 0x4479d0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm u l)
  have slot : F.slot.toNat = 0x4479c8 := by
    show (X86Proofs.pushAddr F.edge.before).toNat = 0x4479c8
    unfold X86Proofs.pushAddr
    rw [sp]
    rfl
  rw [slot] at lo
  exact absurd lo (by decide)

/-- The CALL `e` is an encoder call, its frame is on, and no PID-1 run at 0x402eb8 since `e`. -/
def ActNoLoad (len : Nat) (pre : List Edge) (e : Edge) (h : List Edge) (_ : KernelState) : Prop :=
  e.before.RIP ∈ encCalls ∧
    Leg.FrameOn len pre e h ∧ ∃ body, h = (pre ++ [e]) ++ body ∧ NoLoadRun body

/-- **The activation certificate**: `ActNoLoad` until the frame leaves the stack. -/
theorem actNoLoad_certificate (len : Nat) (pre : List Edge) (e : Edge) :
    Leg.Certificate (ActNoLoad len pre e) (Leg.ActDone len pre e) := by
  refine ⟨?_, ?_⟩
  · intro h s w d u es w' _ _ _ live other _
    obtain ⟨ok, frame, body, rfl, nr⟩ := live
    refine ⟨ok, ?_, body ++ [⟨s, d, u, es⟩], by simp, ?_⟩
    · obtain ⟨above, cs⟩ := frame
      exact ⟨above, by rw [Leg.callStack_other other]; exact cs⟩
    · intro x mem
      rcases List.mem_append.mp mem with m | m
      · exact nr x m
      · rw [List.mem_singleton] at m
        subst m
        intro hpi
        obtain ⟨i, dec, selS, _⟩ := parentInstruction_source hpi
        exact other i dec selS
  · intro h s w i u es w' inv _ _ live sel _
    obtain ⟨ok, frame, body, rfl, nr⟩ := live
    by_cases on : Leg.FrameOn len pre e ((pre ++ [e]) ++ body ++ [⟨s, .run i, u, es⟩])
    · refine .inl ⟨ok, on, body ++ [⟨s, .run i, u, es⟩], by simp, ?_⟩
      intro x mem
      rcases List.mem_append.mp mem with m | m
      · exact nr x m
      · rw [List.mem_singleton] at m
        subst m
        intro hpi
        obtain ⟨_, _, _, ip⟩ := parentInstruction_source hpi
        obtain ⟨above, cs⟩ := frame
        exact no_load_under_frame inv sel ip cs ok
    · exact .inr on

/-- The certificate starts at a direct CALL into tstr or bstr. -/
theorem actNoLoad_start {call ret dest : BitVec 64} (site : Leg.CallSite call ret dest)
    (callIn : call ∈ encCalls) :
    ∀ {pre e w w'}, Invariant installed pre e.before w → Invariant installed (pre ++ [e]) e.after w' →
      MachineInv e.before → Control.selected e.before → e.before.RIP = call →
      (∃ i, e.decision = .run i) → Engine.step P e.before e.decision = .next e.after e.events →
      ActNoLoad 5 pre e (pre ++ [e]) e.after := by
  intro pre e w w' inv _ _ sel pc run step
  obtain ⟨i, dec⟩ := run
  rcases e with ⟨b, d, a, ev⟩
  change d = .run i at dec
  subst dec
  have stepI : Engine.step P b (.run i) = .next a ev := step
  have pc' : b.RIP = call := pc
  have sel' : Control.selected b := sel
  obtain ⟨_, esNil, _, _, _, _, stack⟩ := Receive.direct_call_exec (dest := dest)
    inv.endpoint.refined.machine sel' (by rw [pc']; exact site.len) (by rw [pc']; exact site.target) stepI
  subst esNil
  refine ⟨?_, ⟨[], by simpa using stack⟩, [], by simp, fun _ m => by simp at m⟩
  show b.RIP ∈ encCalls
  rw [pc']
  exact callIn

/-- RET instructions are not at 0x402eb8 (the byte there is `0x48`). -/
theorem not_load_of_ret {e : Edge} (op : Qemu.image.byte (0x23000 + (e.before.RIP.toNat - 0x400000)) = 0xc3) :
    e.before.RIP ≠ 0x402eb8 := by
  intro pc
  rw [pc] at op
  exact absurd op (by decide +kernel)

/-- **A direct call leg** (tstr or bstr), from its continuation back to its CALL. -/
theorem back_call {call ret dest : BitVec 64} (site : Leg.CallSite call ret dest)
    (callIn : call ∈ encCalls) (callNe : call ≠ 0x402eb8)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s) (sb : Census.SwitchBounds)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {H : List Edge} {x : KernelState} {w : Cursor} (inv : Invariant installed H x w)
    (sel : Control.selected x) (pc : x.RIP = ret) (clear : outstandingChild H = none) :
    BackTo H x call := by
  obtain ⟨pre, eCall, body, eR, idle, c, _, _, split, invC, selC, pcC, _, live, _, _, _, _, _, op,
      _, _, _, idleNone⟩ :=
    Leg.callLeg_activation (Live := ActNoLoad 5) site
      (fun pre e => actNoLoad_certificate 5 pre e) (actNoLoad_start site callIn)
      rmi sb liveFrames retAligned inv sel pc clear
  obtain ⟨_, _, body', eqB, nr⟩ := live
  have bodyEq : body = body' := List.append_cancel_left eqB
  subst bodyEq
  obtain ⟨st, path⟩ := last_segment (e := eCall) (split ▸ inv.reached)
  refine ⟨pre, eCall.before, eCall :: (body ++ eR :: idle), c, split, invC, selC, pcC,
    .cons st (fun _ => trivial) path, ?_⟩
  intro e mem hpi
  simp only [List.mem_cons, List.mem_append] at mem
  rcases mem with rfl | m | rfl | m
  · obtain ⟨_, _, _, ip⟩ := parentInstruction_source hpi
    exact callNe (pcC.symm.trans ip)
  · exact nr e m hpi
  · obtain ⟨_, _, _, ip⟩ := parentInstruction_source hpi
    exact not_load_of_ret op ip
  · rw [idleNone e m] at hpi
    cases hpi

/-! ## Part 3: the indirect memset call at 0x402d90 -/

/-- The last PID-1 arrival at memset's continuation 0x402d96 is a gate RET: the indirect CALL at
0x402d90 itself goes to memset's entry 0x4066d0 (census row `step402d90`). The site-specific copy
of `Leg.call_landing_ret`. -/
theorem landing_402d96 (sb : Census.SwitchBounds)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    {h t w} (inv : Invariant installed h t w) (sel : Control.selected t) (pc : t.RIP = 0x402d96)
    (clear : outstandingChild h = none) :
    ∃ pre e idle c i, h = pre ++ e :: idle ∧ Invariant installed pre e.before c ∧
      e.decision = .run i ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      parentAt e.after 0x402d96 ∧ (∀ x ∈ idle, idleAt x 0x402d96) ∧ Control.selected e.before ∧
      0x400000 ≤ e.before.RIP.toNat ∧ e.before.RIP.toNat < 0x407000 ∧
      Qemu.image.byte (0x23000 + (e.before.RIP.toNat - 0x400000)) = 0xc3 := by
  obtain ⟨pre, e, idle, c, rfl, src, step, pos, rest, kind⟩ :=
    Leg.last_parent_or_kernel_of_clear inv sel clear (by rw [pc]; decide)
  rw [pc] at pos rest
  rcases kind with own | hidden
  · obtain ⟨i, dec, selE, _⟩ := parentInstruction_source own
    have stepI : Engine.step P e.before (.run i) = .next e.after e.events := dec ▸ step
    cases Census.strict_run_census_of_switch sb src (rmi src) selE stepI with
    | syscall task entry found phase _ =>
      exfalso
      obtain ⟨ctx, sc, _⟩ := pos
      simp [Control.scrubContext, found, phase] at sc
    | ordinary row next =>
      have selU : Control.selected e.after :=
        ⟨row.current.trans selE.1, by rw [row.task]; exact selE.2⟩
      have ripU : e.after.RIP = 0x402d96 := (Census.parentAt_selected_eq selU pos).symm
      rcases next with live | strict | ret
      · rcases live_gate_arrival live stepI pos (by decide) (by decide) with ⟨quiet, _⟩ | ⟨_, e', _, _, _, cc⟩
        · simp [parentInstruction, selE.1, selE.2] at quiet
        · have crypto : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ (0x402d96 : BitVec 64).toNat := by
            decide +kernel
          exact (crypto _ cc.call rfl).elim
      · rcases strict with adj | ⟨lo, hi, rel⟩ | rep | ind
        · rw [ripU] at adj
          have pv : previousStart (0x402d96 : BitVec 64).toNat = some 0x402d90 := by decide +kernel
          rw [pv] at adj
          have atCall : e.before.RIP = 0x402d90 := BitVec.eq_of_toNat_eq (Option.some.inj adj).symm
          have lands := (Census.F4011a0P06.step402d90 src selE atCall stepI).2.2.1
          rw [ripU] at lands
          exact absurd lands (by decide)
        · rw [ripU] at rel
          have listed := relative_source_listed lo hi (by decide) (by decide) rel
          have none : gateDirectSources (0x402d96 : BitVec 64).toNat = [] := by decide +kernel
          rw [none] at listed
          simp at listed
        · rw [ripU] at rep
          exact absurd rep (by decide +kernel)
        · rw [ripU] at ind
          exact absurd ind (by decide +kernel)
      · exact ⟨pre, e, idle, c, i, rfl, src, dec, stepI, pos, rest, selE, ret⟩
  · exfalso
    obtain ⟨ctx, shown, ip⟩ := pos
    obtain ⟨p, mem, rip⟩ := hiddenContextInstall src (rmi src) step hidden shown
    rw [ip] at rip
    have sys : (syscallPCs.map BitVec.toNat).all
        (fun n => (BitVec.add (BitVec.ofNat 64 n) 2).toNat != (0x402d96 : BitVec 64).toNat) = true := by
      decide +kernel
    have no := List.all_eq_true.mp sys _ (List.mem_map.mpr ⟨p, mem, rfl⟩)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at no
    simp only [bne_iff_ne, ne_eq] at no
    exact no (by rw [← rip])

/-- **The memset leg**, from its continuation 0x402d96 back to the indirect CALL at 0x402d90 (the
site-specific copy of `Leg.callLeg_activation`, call length 6). -/
theorem back_memset (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (sb : Census.SwitchBounds) (liveFrames : Coverage.Pid1LiveFramesOwn)
    (retAligned : Receive.Pid1RetAlignedOwn)
    {H : List Edge} {x : KernelState} {w : Cursor} (inv : Invariant installed H x w)
    (sel : Control.selected x) (pc : x.RIP = 0x402d96) (clear : outstandingChild H = none) :
    BackTo H x 0x402d90 := by
  obtain ⟨pre1, eR, idle, c1, i, rfl, invR, _, stepR, posR, idles, selR, lo, hi, op⟩ :=
    landing_402d96 sb rmi inv sel pc clear
  obtain ⟨ripR, _, extR⟩ := gate_ret_step invR.endpoint.refined.machine selR lo hi op stepR
  obtain ⟨f, older, head, top⟩ := retAligned invR selR lo hi op
  have member : f ∈ callStack pre1 := head ▸ List.mem_cons_self
  have saved : SlotSaved eR.before f := liveFrames invR f member
  have selU : Control.selected eR.after := by simpa only [Control.selected, extR] using selR
  have landing : eR.after.RIP = 0x402d96 := (Census.parentAt_selected_eq selU posR).symm
  have cont : f.continuation = 0x402d96 :=
    (saved.stackTop_eq selR top).symm.trans (ripR.symm.trans landing)
  obtain ⟨-, j, decC, selC, _, lenC⟩ := callStack_origin member
  have prevC := frame_caller_pc member
  rw [cont] at prevC
  have pv : previousStart (0x402d96 : BitVec 64).toNat = some 0x402d90 := by decide +kernel
  rw [pv] at prevC
  have callPC : f.edge.before.RIP = 0x402d90 := BitVec.eq_of_toNat_eq (Option.some.inj prevC).symm
  have len6 : f.length = 6 := by
    rw [callPC] at lenC
    have g : gateCallLength (0x402d90 : BitVec 64).toNat = some 6 := by decide +kernel
    rw [g] at lenC
    exact (Option.some.inj lenC).symm
  have fEq : f = ⟨f.edge, 6⟩ := by rw [← len6]
  obtain ⟨pre, body, split, pushed, _, interval⟩ := callStack_interval (above := []) head
  have push : callStack (pre ++ [f.edge]) = f :: callStack pre := by
    rw [callStack_snoc, pushed]; rfl
  have whole : pre1 ++ eR :: idle = pre ++ f.edge :: (body ++ eR :: idle) := by rw [split]; simp
  obtain ⟨stepC, pathAll⟩ := last_segment (pre := pre) (e := f.edge) (post := body ++ eR :: idle)
    (whole ▸ inv.reached)
  obtain ⟨mid, pathBody, pathRest⟩ := Leg.path_split pathAll
  obtain ⟨rfl, _⟩ := Leg.path_head pathRest
  obtain ⟨cC, atC⟩ := inv.prefix pre.length f.edge (by rw [whole]; simp)
  have invC : Invariant installed pre f.edge.before cC := by simpa [whole] using atC
  have stepCI : Engine.step P f.edge.before (.run j) = .next f.edge.after f.edge.events := decC ▸ stepC
  have entry : f.edge.after.RIP = 0x4066d0 :=
    (Census.F4011a0P06.step402d90 invC selC callPC stepCI).2.2.1
  have live0 : ActNoLoad 6 pre f.edge (pre ++ [f.edge]) f.edge.after := by
    refine ⟨by rw [callPC]; decide, ⟨[], ?_⟩, [], by simp, fun _ m => by simp at m⟩
    rw [push]
    exact congrArg (· :: callStack pre) fEq
  have invBody : Invariant installed ((pre ++ [f.edge]) ++ body) eR.before c1 := by
    simpa [split] using invR
  rcases (actNoLoad_certificate 6 pre f.edge).prefix rmi invBody pathBody live0 with
    liveR | ⟨front, back, u, eqB, _, done⟩
  · obtain ⟨_, _, body', eqB', nr⟩ := liveR
    have bodyEq : body = body' := List.append_cancel_left eqB'
    subst bodyEq
    refine ⟨pre, f.edge.before, f.edge :: (body ++ eR :: idle), cC, whole, invC, selC, callPC,
      .cons stepC (fun _ => trivial) pathAll, ?_⟩
    intro e mem hpi
    simp only [List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | m | rfl | m
    · obtain ⟨_, _, _, ip⟩ := parentInstruction_source hpi
      rw [callPC] at ip
      exact absurd ip (by decide)
    · exact nr e m hpi
    · obtain ⟨_, _, _, ip⟩ := parentInstruction_source hpi
      exact not_load_of_ret op ip
    · rw [(idles e m).1] at hpi
      cases hpi
  · exfalso
    obtain ⟨above', iv'⟩ := Leg.FrameInterval.prefix interval eqB
    apply done
    refine ⟨above', ?_⟩
    have stack := Leg.callStack_of_interval push iv'
    rw [fEq] at stack
    simpa using stack

/-! ## Part 4: the walk from the load at 0x402eb8 back to the encoder start 0x402d7e -/

/-- The five direct encoder call sites (every field by `decide`). -/
theorem site_402df9 : Leg.CallSite 0x402df9 0x402dfe 0x4063b0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide⟩
theorem site_402e47 : Leg.CallSite 0x402e47 0x402e4c 0x4063b0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide⟩
theorem site_402e68 : Leg.CallSite 0x402e68 0x402e6d 0x406520 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide⟩
theorem site_402e89 : Leg.CallSite 0x402e89 0x402e8e 0x4063b0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide⟩
theorem site_402eab : Leg.CallSite 0x402eab 0x402eb0 0x406520 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide⟩

/-- The seven straight segments (each ends at the next CALL, the last at the load). -/
def seg1 : InstructionPath :=
  ⟨fun i => (#[0x402d7e, 0x402d83, 0x402d8b, 0x402d8e, 0x402d90] : Array (BitVec 64))[i]?.getD 0, 4⟩
def seg2 : InstructionPath :=
  ⟨fun i => (#[0x402d96, 0x402d9e, 0x402daa, 0x402db4, 0x402dbe, 0x402dc6, 0x402dd1, 0x402dd9, 0x402de5,
    0x402ded, 0x402df2, 0x402df9] : Array (BitVec 64))[i]?.getD 0, 11⟩
def seg3 : InstructionPath :=
  ⟨fun i => (#[0x402dfe, 0x402e00, 0x402e06, 0x402e0e, 0x402e16, 0x402e1c, 0x402e24, 0x402e28, 0x402e2b,
    0x402e33, 0x402e3b, 0x402e40, 0x402e47] : Array (BitVec 64))[i]?.getD 0, 12⟩
def seg4 : InstructionPath :=
  ⟨fun i => (#[0x402e4c, 0x402e4e, 0x402e54, 0x402e5b, 0x402e63, 0x402e68] : Array (BitVec 64))[i]?.getD 0, 5⟩
def seg5 : InstructionPath :=
  ⟨fun i => (#[0x402e6d, 0x402e6f, 0x402e75, 0x402e7d, 0x402e82, 0x402e89] : Array (BitVec 64))[i]?.getD 0, 5⟩
def seg6 : InstructionPath :=
  ⟨fun i => (#[0x402e8e, 0x402e90, 0x402e96, 0x402e9e, 0x402ea6, 0x402eab] : Array (BitVec 64))[i]?.getD 0, 5⟩
def seg7 : InstructionPath :=
  ⟨fun i => (#[0x402eb0, 0x402eb2, 0x402eb8] : Array (BitVec 64))[i]?.getD 0, 2⟩

set_option maxRecDepth 16384 in
theorem back_seg1 (coverage : GateTransferCoverage) {H : List Edge} {x : KernelState} {w : Cursor}
    (inv : Invariant installed H x w) (sel : Control.selected x) (pc : x.RIP = 0x402d90) :
    BackTo H x 0x402d7e :=
  back_straight (p := seg1) (NoExceptionalIncoming.of_transfers
      (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage) (n := 3) rfl
    (fun j hj => (by decide +kernel : ∀ k : Fin 4, seg1.pc (k.val + 1) ≠ 0x400000) ⟨j, hj⟩)
    (fun j hj => (by decide +kernel : ∀ k : Fin 4, seg1.pc k.val ≠ 0x402eb8) ⟨j, hj⟩) inv sel pc

set_option maxRecDepth 16384 in
theorem back_seg2 (coverage : GateTransferCoverage) {H : List Edge} {x : KernelState} {w : Cursor}
    (inv : Invariant installed H x w) (sel : Control.selected x) (pc : x.RIP = 0x402df9) :
    BackTo H x 0x402d96 :=
  back_straight (p := seg2) (NoExceptionalIncoming.of_transfers
      (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage) (n := 10) rfl
    (fun j hj => (by decide +kernel : ∀ k : Fin 11, seg2.pc (k.val + 1) ≠ 0x400000) ⟨j, hj⟩)
    (fun j hj => (by decide +kernel : ∀ k : Fin 11, seg2.pc k.val ≠ 0x402eb8) ⟨j, hj⟩) inv sel pc

set_option maxRecDepth 16384 in
theorem back_seg3 (coverage : GateTransferCoverage) {H : List Edge} {x : KernelState} {w : Cursor}
    (inv : Invariant installed H x w) (sel : Control.selected x) (pc : x.RIP = 0x402e47) :
    BackTo H x 0x402dfe :=
  back_straight (p := seg3) (NoExceptionalIncoming.of_transfers
      (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage) (n := 11) rfl
    (fun j hj => (by decide +kernel : ∀ k : Fin 12, seg3.pc (k.val + 1) ≠ 0x400000) ⟨j, hj⟩)
    (fun j hj => (by decide +kernel : ∀ k : Fin 12, seg3.pc k.val ≠ 0x402eb8) ⟨j, hj⟩) inv sel pc

set_option maxRecDepth 16384 in
theorem back_seg4 (coverage : GateTransferCoverage) {H : List Edge} {x : KernelState} {w : Cursor}
    (inv : Invariant installed H x w) (sel : Control.selected x) (pc : x.RIP = 0x402e68) :
    BackTo H x 0x402e4c :=
  back_straight (p := seg4) (NoExceptionalIncoming.of_transfers
      (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage) (n := 4) rfl
    (fun j hj => (by decide +kernel : ∀ k : Fin 5, seg4.pc (k.val + 1) ≠ 0x400000) ⟨j, hj⟩)
    (fun j hj => (by decide +kernel : ∀ k : Fin 5, seg4.pc k.val ≠ 0x402eb8) ⟨j, hj⟩) inv sel pc

set_option maxRecDepth 16384 in
theorem back_seg5 (coverage : GateTransferCoverage) {H : List Edge} {x : KernelState} {w : Cursor}
    (inv : Invariant installed H x w) (sel : Control.selected x) (pc : x.RIP = 0x402e89) :
    BackTo H x 0x402e6d :=
  back_straight (p := seg5) (NoExceptionalIncoming.of_transfers
      (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage) (n := 4) rfl
    (fun j hj => (by decide +kernel : ∀ k : Fin 5, seg5.pc (k.val + 1) ≠ 0x400000) ⟨j, hj⟩)
    (fun j hj => (by decide +kernel : ∀ k : Fin 5, seg5.pc k.val ≠ 0x402eb8) ⟨j, hj⟩) inv sel pc

set_option maxRecDepth 16384 in
theorem back_seg6 (coverage : GateTransferCoverage) {H : List Edge} {x : KernelState} {w : Cursor}
    (inv : Invariant installed H x w) (sel : Control.selected x) (pc : x.RIP = 0x402eab) :
    BackTo H x 0x402e8e :=
  back_straight (p := seg6) (NoExceptionalIncoming.of_transfers
      (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage) (n := 4) rfl
    (fun j hj => (by decide +kernel : ∀ k : Fin 5, seg6.pc (k.val + 1) ≠ 0x400000) ⟨j, hj⟩)
    (fun j hj => (by decide +kernel : ∀ k : Fin 5, seg6.pc k.val ≠ 0x402eb8) ⟨j, hj⟩) inv sel pc

set_option maxRecDepth 16384 in
theorem back_seg7 (coverage : GateTransferCoverage) {H : List Edge} {x : KernelState} {w : Cursor}
    (inv : Invariant installed H x w) (sel : Control.selected x) (pc : x.RIP = 0x402eb8) :
    BackTo H x 0x402eb0 :=
  back_straight (p := seg7) (NoExceptionalIncoming.of_transfers
      (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage) (n := 1) rfl
    (fun j hj => (by decide +kernel : ∀ k : Fin 2, seg7.pc (k.val + 1) ≠ 0x400000) ⟨j, hj⟩)
    (fun j hj => (by decide +kernel : ∀ k : Fin 2, seg7.pc k.val ≠ 0x402eb8) ⟨j, hj⟩) inv sel pc

/-- A direct encoder call leg, with "no child" at its continuation (outside `ChildWindow`). -/
theorem back_enc_call {c r d : BitVec 64} (site : Leg.CallSite c r d) (cIn : c ∈ encCalls)
    (cNe : c ≠ 0x402eb8) (rOut : ¬ ChildWindow r.toNat)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s) (sb : Census.SwitchBounds)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {front : List Edge} {a : KernelState} {cur : Cursor} (inv : Invariant installed front a cur)
    (sel : Control.selected a) (pc : a.RIP = r) : BackTo front a c :=
  back_call site cIn cNe rmi sb liveFrames retAligned inv sel pc
    (noChild_outside inv sel (by rw [pc]; exact rOut))

/-- **The way back from the length load 0x402eb8 to the encoder start 0x402d7e.** At a reached
state with PID 1 selected at 0x402eb8, the history goes back to an earlier state with PID 1
selected at 0x402d7e (with its invariant), along a path with no PID-1 run at 0x402eb8. -/
theorem attest_back_to_encoder (coverage : GateTransferCoverage)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s) (sb : Census.SwitchBounds)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {H : List Edge} {x : KernelState} {w : Cursor} (inv : Invariant installed H x w)
    (sel : Control.selected x) (pc : x.RIP = 0x402eb8) : BackTo H x 0x402d7e :=
  (back_seg7 coverage inv sel pc).trans fun i1 s1 p1 =>
  (back_enc_call site_402eab (by decide) (by decide) (by decide)
    rmi sb liveFrames retAligned i1 s1 p1).trans fun i2 s2 p2 =>
  (back_seg6 coverage i2 s2 p2).trans fun i3 s3 p3 =>
  (back_enc_call site_402e89 (by decide) (by decide) (by decide)
    rmi sb liveFrames retAligned i3 s3 p3).trans fun i4 s4 p4 =>
  (back_seg5 coverage i4 s4 p4).trans fun i5 s5 p5 =>
  (back_enc_call site_402e68 (by decide) (by decide) (by decide)
    rmi sb liveFrames retAligned i5 s5 p5).trans fun i6 s6 p6 =>
  (back_seg4 coverage i6 s6 p6).trans fun i7 s7 p7 =>
  (back_enc_call site_402e47 (by decide) (by decide) (by decide)
    rmi sb liveFrames retAligned i7 s7 p7).trans fun i8 s8 p8 =>
  (back_seg3 coverage i8 s8 p8).trans fun i9 s9 p9 =>
  (back_enc_call site_402df9 (by decide) (by decide) (by decide)
    rmi sb liveFrames retAligned i9 s9 p9).trans fun i10 s10 p10 =>
  (back_seg2 coverage i10 s10 p10).trans fun i11 s11 p11 =>
  (back_memset rmi sb liveFrames retAligned i11 s11 p11
    (noChild_outside i11 s11 (by rw [p11]; decide))).trans fun i12 s12 p12 =>
  back_seg1 coverage i12 s12 p12

end ProvableZdr.Gate.Proof.AttestWalk

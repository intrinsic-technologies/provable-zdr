import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Contracts.Receive.AttestMatchedDraw

/-! # `AttestReturnOrigin`: the edge that shows `0x401458`

The only measured flow into `0x401458` is the continuation of the CALL `0x401453` into
`0x400140`, whose single RET is `0x400157` (`flows_to_401458`, `rets_400140`). So an edge whose
visible PID-1 context is at `0x401458`:
* PID 1's own gate instruction: a SYSCALL hides the context; a CALL, a `.next` flow or a crypto
  return never lands there; a RET lands on its top frame's continuation (`ret_top`, which also
  gives `stackPtr = f.slot`), so the frame's CALL is `0x401453`, the RET lies in `0x400140`, and it
  is `0x400157`.
* any other edge after a hidden context: the kernel completes a carried SYSCALL at `pc + 2`, and
  no measured SYSCALL continues at `0x401458`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Census Census.Prov

set_option maxRecDepth 65536

/-! ### Flows into `0x401458` -/

/-- No measured flow reaches `0x401458` except the continuation of a CALL into `0x400140`. -/
theorem flows_to_401458 : successors.all (fun row =>
    match row.2 with
    | .next ts => !(ts.contains 0x401458)
    | .call t c => t != 0x401458 && (c != 0x401458 || t == 0x400140)
    | .syscall c => c != 0x401458
    | _ => true) = true := by decide +kernel

theorem rets_400140 : retsOf 0x400140 = [0x400157] := by decide +kernel

theorem crypto_not_401458 :
    ReleasePC.cryptoCalls.all (fun c => c.2.2 != 0x401458) = true := by decide +kernel

theorem reached_401458 : ReleasePC.reached 0x401458 = true := by decide +kernel

theorem next_ne {pc : Nat} {ts : List Nat} (mem : (pc, Flow.next ts) ∈ successors) :
    0x401458 ∉ ts := by
  have one := List.all_eq_true.mp flows_to_401458 _ mem
  simpa using one

theorem call_ne {pc t c : Nat} (mem : (pc, Flow.call t c) ∈ successors) :
    t ≠ 0x401458 ∧ (c = 0x401458 → t = 0x400140) := by
  have one := List.all_eq_true.mp flows_to_401458 _ mem
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at one
  exact ⟨one.1, fun hc => one.2.resolve_left (fun n => n hc)⟩

theorem sys_ne {pc c : Nat} (mem : (pc, Flow.syscall c) ∈ successors) : c ≠ 0x401458 := by
  have one := List.all_eq_true.mp flows_to_401458 _ mem
  simpa using one

/-! ### A RET pops its top frame from that frame's slot -/

/-- `ret_target` with the stack pointer: a RET pops the top frame, whose slot is `stackPtr`, and
lands on its continuation. -/
theorem ret_top {h : List Edge} {s u : KernelState} (parts : Parts h s)
    (active : Control.selected s) {np : NextPC}
    (mem : (s.RIP, StepKind.ord .retPop np) ∈ All.allEntries) (next : np.Holds s u) :
    np = .ret ∧ ∃ f tail, callStack h = f :: tail ∧ stackPtr s = f.slot ∧
      u.RIP = f.continuation := by
  have okT := List.all_eq_true.mp Sub.Pid1Stack.allEntries_topOk _ mem
  simp only [Sub.Pid1Stack.entryTopOk, Sub.Pid1Stack.rowTopOk, Bool.and_eq_true,
    beq_iff_eq] at okT
  obtain ⟨rfl, rt⟩ := okT
  refine ⟨rfl, ?_⟩
  have at_ : Sub.Pid1Stack.TopAt (Sub.Pid1Stack.topSpec s.RIP.toNat) (callStack h)
      (stackPtr s).toNat := parts.frames.2.2.1.visible _ (Control.activeContext active.1 active.2)
  unfold Sub.Pid1Stack.retTop at rt
  cases hT : Sub.Pid1Stack.topSpec s.RIP.toNat with
  | free => rw [hT] at rt; cases rt
  | empty => rw [hT] at rt; cases rt
  | offs ds =>
    rw [hT] at rt at_
    obtain ⟨f, tail, hcs, d, dm, slot⟩ := at_
    have d0 : d = 0 := by
      simp only [List.all_eq_true, beq_iff_eq] at rt
      exact rt d dm
    subst d0
    have hrsp : stackPtr s = f.slot := BitVec.eq_of_toNat_eq (by omega)
    have member : f ∈ callStack h := hcs ▸ List.mem_cons_self
    have topEq : stackTop s = f.continuation := (parts.liveFrames f member).stackTop_eq active hrsp
    exact ⟨f, tail, hcs, hrsp, next.2.trans topEq⟩

/-! ### `AttestReturnOrigin` -/

/-- **`AttestReturnOrigin`.** An edge after which PID 1's visible context is at `0x401458`, made
by PID 1's own instruction or installed by the kernel after a hidden context, is the RET
`0x400157` popping the top frame from its slot. -/
theorem attestReturnOrigin : Receive.AttestReturnOrigin := by
  intro h w e inv step arrived via
  obtain ⟨s, d, u, es⟩ := e
  change Invariant installed h s w at inv
  change Engine.step P s d = .next u es at step
  obtain ⟨ctx, shown, at_⟩ := arrived
  change Control.scrubContext u = some ctx at shown
  have parts := parts_of_inv inv
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := past_of_inv inv
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    have record : parentInstruction ⟨s, .run i, u, es⟩ = some s.RIP := by
      simp [parentInstruction, active.1, active.2]
    have urip_of : Control.selected u → u.RIP.toNat = 0x401458 := fun selU => by
      rw [Control.activeContext selU.1 selU.2] at shown
      cases Option.some.inj shown
      rw [show (ThreadContext.capture u).RIP = u.RIP from rfl] at at_
      rw [at_]
      rfl
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · have reached := Census.gate_reached_of_gateInstruction gate
      obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
      have spec := specFn inv active rfl step
      have okF := rowFn_of_mem mem
      cases kind with
      | sys =>
        obtain ⟨task, entry, found, phase, _, _, _⟩ := spec
        have scrubNone : Control.scrubContext u = none := by
          simp [Control.scrubContext, found, phase, bind, Option.bind]
        rw [scrubNone] at shown
        cases shown
      | ord se np =>
        obtain ⟨row, holds, next⟩ := spec
        have selU : Control.selected u :=
          ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
        have uN := urip_of selU
        cases se with
        | retPop =>
          obtain ⟨rfl, f, tail, cs, sp, urip⟩ := ret_top parts active mem next
          have retRow : (s.RIP.toNat, Flow.ret) ∈ successors := row_mem mem
          have member : f ∈ callStack h := cs ▸ List.mem_cons_self
          obtain ⟨_, _, _, contEq⟩ := frame_fn inv member
          have frow := selected_top_frame_flow inv parts past active reached cs
          have cN : Sub.Pid1Stack.callPC f + f.length = 0x401458 := by
            rw [← contEq, ← urip, uN]
          rw [cN] at frow
          have fn := (call_ne frow).2 rfl
          have r := mem_retsOf retRow
          rw [fn, rets_400140, List.mem_singleton] at r
          have sR : s.RIP = 0x400157 := BitVec.eq_of_toNat_eq (by rw [r]; rfl)
          exact ⟨by rw [record, sR], f, tail, cs, parts.liveFrames f member, sp⟩
        | callPush n =>
          obtain ⟨t, shape, _, _⟩ := call_row mem
          have urip : u.RIP = t := by
            rcases shape with rfl | rfl
            · exact next.1
            · exact next.1
          have flow : flowOf s.RIP.toNat (.ord (.callPush n) np) =
              .call t.toNat (s.RIP.toNat + n) := by
            rcases shape with rfl | rfl <;> rfl
          have rowMem : (s.RIP.toNat, Flow.call t.toNat (s.RIP.toNat + n)) ∈ successors :=
            flow ▸ row_mem mem
          exact absurd (by rw [← urip]; exact uN) (call_ne rowMem).1
        | retireConst v =>
          have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := okF
          simp only [Bool.and_eq_true] at ok
          obtain ⟨ts, flow, uIn⟩ :=
            next_step (se := .retireConst v) parts.stack.toSS active next ok.2
          have rowMem : (s.RIP.toNat, Flow.next ts) ∈ successors := flow ▸ row_mem mem
          exact absurd (uN ▸ uIn) (next_ne rowMem)
        | keep | add _ | setConst _ | fromR12 =>
          obtain ⟨ts, flow, uIn⟩ := next_step parts.stack.toSS active next okF
          have rowMem : (s.RIP.toNat, Flow.next ts) ∈ successors := flow ▸ row_mem mem
          exact absurd (uN ▸ uIn) (next_ne rowMem)
    · obtain ⟨_, _, selU, rest⟩ := LiveCryptoDF.liveCrypto_step_stack inv liveC active step
      have uN := urip_of selU
      rcases rest with ⟨notR, _, _⟩ |
          ⟨pre, e, suffix, im, ret, _, call, _, _, _, uRet, _, _, _, hi, _⟩
      · rw [uN, reached_401458] at notR
        cases notR
      · have e1 : (BitVec.ofNat 64 ret).toNat = ret :=
          Nat.mod_eq_of_lt (show ret < 2 ^ 64 by omega)
        rw [uRet, e1] at uN
        have one := List.all_eq_true.mp crypto_not_401458 _ call.call
        simp [uN] at one
  · have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i hd sel => own ⟨i, hd, sel⟩
    have empty : Control.scrubContext s = none := by
      rcases via with rec | ⟨empty, _⟩
      · obtain ⟨i, hd, sel, _⟩ := parentInstruction_source rec
        exact (own ⟨i, hd, sel⟩).elim
      · exact empty
    obtain ⟨frame, _⟩ :=
      Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv parts.machine step notOwn
    rcases frame.visible ctx shown with prev | ⟨oldT, entry, v, was, carries, rfl⟩
    · rw [empty] at prev
      cases prev
    · obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries parts.machine was carries
      obtain ⟨_, small, _⟩ := syscall_fn regs.row
      have back : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
        rw [Census.syscallComplete_rip, rip]
        exact Sub.Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
      have sN : pc.toNat + 2 = 0x401458 := by rw [← back, at_]; rfl
      exact absurd sN (sys_ne (sys_row regs.row))

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key

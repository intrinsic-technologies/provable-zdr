import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Since
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LastSet

/-! # PID 1 never comes back to its entry PC

`own_not_entry`: no instruction of PID 1 lands, selected, on the entry PC `0x400000`. Its census
row is a SYSCALL (PID 1 is then not selected), a CALL to a static target (never `0x400000`,
`callFn`), a RET to the continuation of a measured CALL, or a row whose successors are listed;
none of them is `0x400000` (`decide`). Inside a crypto call PID 1 lands outside the measured text
or on the continuation of the crypto CALL.

`ledger_entry`: at PID 1's instruction at `0x400000` its ledger is empty. By `LastSet` its
context there has not moved since boot: no instruction lands on `0x400000` and no SYSCALL returns
there. So PID 1 stayed on the one span `0x400000`, which holds no descriptor SYSCALL
(`ledger_stays`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

theorem next_not_entry : successors.all (fun r =>
    match r.2 with
    | .next ts => !ts.contains 0x400000
    | .call _ ret => ret != 0x400000
    | _ => true) = true := by
  decide +kernel

theorem crypto_not_entry : ReleasePC.cryptoCalls.all (fun r => r.2.2 != 0x400000) = true := by
  decide +kernel

theorem sys_not_entry : Coverage.syscallRows.all (fun r => r.1 + 2 != 0x400000) = true := by
  decide +kernel

/-- No instruction of PID 1 leaves it showing a context at `0x400000`. -/
theorem own_not_entry {h s w i u es} (inv : Invariant installed h s w) (parts : Parts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    {ctx : ThreadContext} (shown : Control.scrubContext u = some ctx) :
    ctx.RIP.toNat ≠ 0x400000 := by
  intro at0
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
      obtain rfl := Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans shown)
      change u.RIP.toNat = 0x400000 at at0
      cases se with
      | retPop =>
        obtain ⟨_, f, tail, cs, _, urip⟩ := ret_target inv parts active mem holds next
        have member : f ∈ callStack h := cs ▸ List.mem_cons_self
        obtain ⟨_, _, _, contEq⟩ := frame_fn inv member
        obtain ⟨t, _, frow⟩ := frame_flow inv member
        have one := List.all_eq_true.mp next_not_entry _ frow
        have uN : u.RIP.toNat = Sub.Pid1Stack.callPC f + f.length := by rw [urip, contEq]
        rw [uN] at at0
        simp [at0] at one
      | callPush n =>
        obtain ⟨t, shape, _, ok⟩ := call_row mem
        have urip : u.RIP = t := by
          rcases shape with rfl | rfl
          · exact next.1
          · exact next.1
        simp only [callFn, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok
        rw [urip] at at0
        exact ok.1.1 at0
      | retireConst v =>
        have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := okF
        simp only [Bool.and_eq_true] at ok
        obtain ⟨ts, flow, uIn⟩ :=
          next_step (se := .retireConst v) parts.stack.toSS active next ok.2
        have rowMem : (s.RIP.toNat, Flow.next ts) ∈ successors := flow ▸ row_mem mem
        have one := List.all_eq_true.mp next_not_entry _ rowMem
        rw [at0] at uIn
        simp [uIn] at one
      | keep | add _ | setConst _ | fromR12 =>
        obtain ⟨ts, flow, uIn⟩ := next_step parts.stack.toSS active next okF
        have rowMem : (s.RIP.toNat, Flow.next ts) ∈ successors := flow ▸ row_mem mem
        have one := List.all_eq_true.mp next_not_entry _ rowMem
        rw [at0] at uIn
        simp [uIn] at one
  · have selU := (LiveCryptoDF.liveCrypto_step_stack inv liveC active step).2.2.1
    obtain rfl := Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans shown)
    change u.RIP.toNat = 0x400000 at at0
    obtain ⟨pre, e, suffix, im, ret, _, call, _, _, land⟩ := crypto_step inv liveC active step
    have hit := (land (by omega) (by omega)).1
    have one := List.all_eq_true.mp crypto_not_entry _ call.call
    simp only [bne_iff_ne, ne_eq] at one
    exact one (hit.symm.trans at0)

/-- No SYSCALL of PID 1 returns to `0x400000`. -/
theorem complete_not_entry {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (v : BitVec 64) : (entry.complete v).RIP.toNat ≠ 0x400000 := by
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  obtain ⟨_, small, _⟩ := syscall_fn regs.row
  have back : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
    rw [Census.syscallComplete_rip, rip]
    exact Sub.Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
  have one := List.all_eq_true.mp sys_not_entry _ regs.row
  simp only [bne_iff_ne, ne_eq] at one
  rw [back]
  exact one

/-- The engine's parts from the carried facts at a source. -/
theorem partsOfHeld {h s} (held : Held h s) : Parts h s :=
  ⟨held.1, held.2.prefixData held.1, held.2.noKvmDevice, held.2.liveFrames, held.2.stack,
    held.2.stop, held.2.pid1Frames, held.2.pid1Frames.2.2.2.2, held.2.pid1Calls⟩

/-- The span of the entry PC. -/
def entrySpans : List Span := [Span.at 0x400000]

theorem entrySpans_safe : fdSafe entrySpans = true := by decide +kernel

theorem on_entry (g : List Edge) {c : ThreadContext} (rc : c.RIP.toNat = 0x400000) :
    ∃ p ∈ entrySpans, onSpan g c p :=
  ⟨Span.at 0x400000, List.mem_singleton_self _,
    ⟨by show 0x400000 ≤ c.RIP.toNat; omega, by show c.RIP.toNat ≤ 0x400000; omega, List.nil_prefix⟩⟩

/-- At PID 1's instruction at `0x400000` its ledger is empty. -/
theorem ledger_entry {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (at0 : s.RIP.toNat = 0x400000) :
    pid1FdLedger h = fun _ => none := by
  have shownS : Control.scrubContext s = some (ThreadContext.capture s) :=
    Control.activeContext active.1 active.2
  have rip0 : (ThreadContext.capture s).RIP.toNat = 0x400000 := at0
  -- Every source of `h` shows the boot context.
  have unmoved : Unmoved (ThreadContext.capture s) h := by
    rcases lastSet inv src _ shownS with since | ⟨pre, x, post, split, set, how, _⟩
    · exact since
    · exfalso
      have held := (src.past split).1
      obtain ⟨c, arch⟩ := inv.prefix pre.length x (by simp [split])
      have invX : Invariant installed pre x.before c := by simpa [split] using arch
      have stepX := Sub.Pid1Stack.reached_edge_step inv.reached (e := x) (by rw [split]; simp)
      by_cases own : OwnRun x
      · obtain ⟨j, dj, selX⟩ := own
        obtain ⟨xb, xd, xa, xe⟩ := x
        simp only at dj selX set stepX
        subst dj
        exact own_not_entry invX (partsOfHeld held) selX stepX set rip0
      · obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers invX held.1 stepX
          (fun i hd sel => own ⟨i, hd, sel⟩)
        rcases frame.visible _ set with prev | ⟨old, entry, v, was, carries, eq⟩
        · exact (how.resolve_left own) prev
        · exact complete_not_entry held.1 was carries v (by rw [← eq]; exact rip0)
  have stays : ∀ pre x post, h = pre ++ x :: post → StaysOn entrySpans ([] ++ pre) x.before := by
    intro pre x post split c here _
    have shownX := (unmoved x (by rw [split]; simp)).1
    rw [Here.unique here (.inl shownX)]
    exact on_entry _ rip0
  have last : StaysOn entrySpans h s := by
    intro c here _
    rw [Here.unique here (.inl shownS)]
    exact on_entry _ rip0
  exact ledger_stays entrySpans_safe [] h.length (Nat.le_refl _) inv
    (fun split => (src.past split).1.1) h rfl stays last ⟨_, .inl shownS⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources

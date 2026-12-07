import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Rsp
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Contracts.Coverage.ChildFrame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule

/-! # The `Pid1Stack` field across edges that are not a selected PID-1 run

Source-form step lemmas `Fields.Pid1Stack.step_{reply,resume,schedule}_of_source`: the witness
history is this execution's `h ++ [e]`.

* RET alignment at the target: PID 1's context at the target is its source context or a
  completed saved entry (`Census.nonPid1Frame_step`). Its alignment against `callStack h` comes
  from the source `StackSwitchR12`; the frame at its RIP is a RET frame because the RIP is a
  reached instruction (`FrameTable.ret_entry_frame_zero`) or a syscall return point
  (`retPoints_checked`), by the live control or `Pid1ParkedFacts`.
* The write-caller bound: the source field (live context), `Pid1ParkedFacts` (parked), or never
  (return points are not CALL sites).
* Live frames: a schedule keeps every gate byte (`KernelFrame.schedule_gateByte`); a reply or
  resume keeps the bytes of `Extra.ProtByte h` (`avoidRel_nonPid1Run` with the source
  `pid1Writes`), and the live slots lie in the BSS stack (`frame_slot_bounds`, from the archived
  `Pid1Frames` at each CALL). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs CallSetup

namespace Sub.Pid1Stack

/-- The RIP and slot facts of one PID-1 context. -/
def CtxFacts (ctx : Machine.ThreadContext) : Prop :=
  (0x400000 ≤ ctx.RIP.toNat → ctx.RIP.toNat < 0x407000 →
    ReleasePC.reached ctx.RIP.toNat = true ∨ ∃ pc ∈ syscallPCs, ctx.RIP = BitVec.add pc 2) ∧
  (ctx.RIP.toNat ∈ gateDirectSources 0x400160 →
    0x408000 ≤ (ctx.get .rsp - 8).toNat ∧ (ctx.get .rsp - 8).toNat + 8 ≤ 0x554728)

/-- A RET frame at an aligned context: the top live slot is the stack pointer. -/
theorem ret_of_facts {cs : List CallFrame} {ctx : Machine.ThreadContext}
    (al : Census.AlignedAt cs ctx) (facts : CtxFacts ctx)
    (lo : 0x400000 ≤ ctx.RIP.toNat) (hi : ctx.RIP.toNat < 0x407000)
    (op : Qemu.image.byte (0x23000 + (ctx.RIP.toNat - 0x400000)) = 0xc3) :
    ∃ f tail, cs = f :: tail ∧ ctx.get .rsp = f.slot := by
  have good : Census.FrameTable.frameOf ctx.RIP.toNat = .rel 0 .main ∨
      Census.FrameTable.frameOf ctx.RIP.toNat = .rel 0 .shared ∨
      Census.FrameTable.frameOf ctx.RIP.toNat = .phaseEpi 0 := by
    rcases facts.1 lo hi with reached | ⟨pc, site, rip⟩
    · obtain ⟨kind, mem, _⟩ := Census.All.stepSpec_of_reached (pc := ctx.RIP) reached
      have chk := List.all_eq_true.mp Census.FrameTable.ret_entry_frame_zero (ctx.RIP, kind) mem
      dsimp only at chk
      have hop : (Qemu.image.byte (0x23000 + (ctx.RIP.toNat - 0x400000)) == 0xc3) = true :=
        beq_iff_eq.mpr op
      simp only [hop, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at chk
      rcases chk with (m | s) | e
      · exact .inl m
      · exact .inr (.inl s)
      · exact .inr (.inr e)
    · obtain ⟨eq, _, ret⟩ := retPoint_row site
      rw [rip, eq] at op ⊢
      exact .inr (.inl (ret op))
  unfold Census.AlignedAt at al
  rcases good with g | g | g <;> rw [g] at al <;> dsimp only [Census.AlignedAtSpec] at al
  · obtain ⟨f, tail, hcs, hrsp, _⟩ := al
    exact ⟨f, tail, hcs, by rw [hrsp]; simp⟩
  · obtain ⟨f, tail, hcs, hrsp, _⟩ := al
    exact ⟨f, tail, hcs, by rw [hrsp]; simp⟩
  · obtain ⟨f, g, tail, hcs, _, _, _, _, hrsp, _⟩ := al
    exact ⟨f, g :: tail, hcs, by rw [hrsp]; simp⟩

/-- PID 1's selected context at the target of an edge that is not its own run: aligned against
the source stack, with its RIP and slot facts. -/
theorem target_ctx {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (parked : Pid1ParkedFacts s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬Control.selected s) (sel : Control.selected u) :
    Census.AlignedAt (callStack h) (Machine.ThreadContext.capture u) ∧
      CtxFacts (Machine.ThreadContext.capture u) := by
  obtain ⟨frame, _⟩ := Census.nonPid1Frame_step handlers inv src.machine step notOwn
  have ss := src.extra.stack.toSS
  rcases frame.visible _ (Control.activeContext sel.1 sel.2) with
    prev | ⟨old, entry, v, was, carries, eq⟩
  · refine ⟨ss.visible _ prev, ?_⟩
    by_cases on : Control.selected s
    · rw [Option.some.inj (prev.symm.trans (Control.activeContext on.1 on.2))]
      exact captured inv src.machine on
    · obtain ⟨t, found, phase⟩ := parked_of_scrub prev on
      exact parked t _ found phase
  · rw [eq]
    exact ⟨(ss.syscalls old entry was carries).1 v,
      completed (measured_of_carries src.machine was carries) v⟩

/-- The field from the target's live frames, for an edge that is not a selected PID-1 run. -/
theorem pid1Stack_nonRun {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (parked : Pid1ParkedFacts s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬Control.selected s)
    (live : LiveFrames (h ++ [⟨s, d, u, es⟩]) u) : Coverage.Pid1Stack u := by
  obtain ⟨_, keep⟩ := Census.nonPid1Frame_step handlers inv src.machine step notOwn
  have cs : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, keep]; rfl
  refine ⟨⟨h ++ [⟨s, d, u, es⟩], inv.reached.snoc step, live, ?_⟩, ?_⟩
  · intro sel lo hi op
    obtain ⟨al, facts⟩ := target_ctx inv src parked step notOwn sel
    rw [cs]
    exact ret_of_facts al facts lo hi op
  · intro sel site
    exact (target_ctx inv src parked step notOwn sel).2.2 site

/-! ## Live frames -/

/-- Live frames across a schedule: every gate byte is kept. -/
theorem liveFrames_schedule {h s w u es tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.schedule tid) = .next u es) :
    LiveFrames (h ++ [⟨s, .schedule tid, u, es⟩]) u := by
  obtain ⟨_, keep⟩ := Census.nonPid1Frame_step handlers inv src.machine step
    (fun i hd => by cases hd)
  intro f mem j hj
  rw [callStack_snoc, keep] at mem
  exact (KernelFrame.schedule_gateByte src.machine step _).trans (src.extra.liveFrames f mem j hj)

/-- Live frames across an edge that is not a selected PID-1 run: the kernel keeps the bytes of
`Extra.ProtByte h` (source `pid1Writes`), which cover every live slot. -/
theorem liveFrames_nonRun {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1Frames pre x.before)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬Control.selected s) :
    LiveFrames (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨_, keep⟩ := Census.nonPid1Frame_step handlers inv src.machine step notOwn
  have pk := src.extra.prefixData src.machine
  obtain ⟨rel, _⟩ := avoidRel_nonPid1Run (Q := Extra.ProtByte h) pk src.extra.noKvmDevice
    src.machine notOwn
    (fun _ call _ => src.extra.pid1Writes.reply call)
    (fun _ task entry wait _ => src.extra.pid1Writes.resume task entry wait) step
  intro f mem
  rw [callStack_snoc, keep] at mem
  change f ∈ callStack h at mem
  obtain ⟨lo, hi⟩ := frame_slot_bounds inv (fun split => (arch split).2.1) mem
  refine AvoidRel.slotSaved rel pk (src.extra.liveFrames f mem) lo hi ?_
  intro j hj
  refine .inl ⟨f, mem, j, hj, ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## The restated leaves, from the source tuple -/

theorem step_schedule_of_source {h s w u es tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (frames : Pid1Frames h s)
    (step : Engine.step P s (.schedule tid) = .next u es) : Coverage.Pid1Stack u :=
  pid1Stack_nonRun inv src frames.1 step (fun i hd => by cases hd)
    (liveFrames_schedule inv src step)

theorem step_reply_of_source {h s w u es answers}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (frames : Pid1Frames h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1Frames pre x.before)
    (step : Engine.step P s (.reply answers) = .next u es) : Coverage.Pid1Stack u :=
  pid1Stack_nonRun inv src frames.1 step (fun i hd => by cases hd)
    (liveFrames_nonRun inv src arch step (fun i hd => by cases hd))

theorem step_resume_of_source {h s w u es tid answers}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (frames : Pid1Frames h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1Frames pre x.before)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Coverage.Pid1Stack u :=
  pid1Stack_nonRun inv src frames.1 step (fun i hd => by cases hd)
    (liveFrames_nonRun inv src arch step (fun i hd => by cases hd))

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof

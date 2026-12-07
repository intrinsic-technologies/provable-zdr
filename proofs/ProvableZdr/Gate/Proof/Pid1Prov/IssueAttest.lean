import ProvableZdr.Gate.Proof.Pid1Prov.IssueComplete
import ProvableZdr.Gate.Census.Rows.F4011a0P07

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls CallSetup CryptoBridge Census Census.Prov

/-- Use the draw operand at the unique wrapper caller, including a retry. -/
theorem writeBounds_random_of_draw {h s w i u es}
    (draw : ∀ {pre t v}, Invariant installed pre t v → SourceFacts pre t → Control.selected t →
      t.RIP = 0x401453 → t.regValue .rdi = 0x4479f0)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x400155) (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x400155 : BitVec 64) ∈ syscallPCs)
  apply writeBoundsFromInputs inv on site step
  have table := issueTable_of_parent inv src.extra.transfers src.prefixMachine on site (pc ▸ by decide)
  let b := (0x400155, Wrappers.pre400155)
  obtain ⟨start,⟨f,top,_,source,_,kept⟩,values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv src.extra.transfers src.prefixMachine on (by rw [pc]; rfl)
  have only : gateDirectSources (wrapperEntryPC b).toNat = [0x401453] := by decide +kernel
  have loc : f.edge.before.RIP = 0x401453 := BitVec.toNat_inj.mp (List.mem_singleton.mp (only ▸ source))
  obtain ⟨_,_,prior,before,sel⟩ :=
    atTopCaller inv src top
  have buf := draw prior before sel loc
  have arg : s.regValue .rdi = 0x4479f0 := (values .rdi).trans ((kept .rdi (by decide)).trans buf)
  have nr : (Engine.syscallNumber (ThreadContext.capture s)).toNat = 318 := by
    change ((s.regValue .rax).setWidth 32).toNat = _
    rw [values .rax]; rfl
  refine ⟨table,?_⟩
  rw [nr]
  constructor <;> intro tag <;> try contradiction
  intro j small
  change ¬ Extra.ProtByte _ ((s.regValue .rdi).toNat+j)
  rw [arg]
  have spec : FrameTable.frameOf f.edge.before.RIP.toNat = .rel 0xfffffffffffff9d8 .phase := by rw [loc]; decide +kernel
  have slot := (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.phaseCaller_slot)
    inv src.extra.transfers (sourceFrameArchive src) top spec
  exact phaseLocal_clear inv src.extra.transfers (sourceFrameArchive src)
    (protectedAtIssue inv on site step)
    top spec slot (by change 0x4479d0 ≤ 0x4479f0+j; omega) (by change 0x4479f0+j < 0x447fc8; omega)

private def ioctlArgs : InstructionPath := ⟨fun j => ([0x402eec,0x402ef4,0x402efc] : List (BitVec 64)).getD j 0,2⟩

private theorem ioctlCallerArg {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (on : Control.selected s) (pc : s.RIP = 0x402efc) : s.regValue .rsi = 0x447a50 := by
  refine (field_of_path_steps_when PriorTransfers (b := ioctlArgs)
    (fun {h e} old pre a tail eq => old (pre := pre) (post := tail ++ [e]) (by simp [eq]))
    (fun earlier prior => earlier.noExceptional prior (by unfold ProtectedInterior; decide +kernel) (by decide +kernel))
    0 (fun _ t => t.regValue .rsi = 0x447a50) (by decide +kernel)
    (fun view old => (Receive.register_view view _).trans old) ?_
    past inv (k := 2) (by decide) (by decide) ⟨_,Control.activeContext on.1 on.2,pc⟩).2
  intro j _ hist t v i u es _ prior sel pc previous step
  have cases_ : j.val = 0 ∨ j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
  rcases cases_ with first | last
  · have place : t.RIP = 0x402eec := pc.trans (by rw [first]; rfl)
    obtain ⟨eff,_,ext⟩ := F4011a0P07.row402eec.step prior.endpoint.refined.machine sel place step
    have stack : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (prior.endpoint.refined.machine.dispatcher.stack _
      (Control.activeContext sel.1 sel.2) (.inl (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [place]; decide)))
    have reg : u.regValue .rsi = t.regValue .rsp + 0x80 := eff.writes
    exact ⟨by unfold KernelTables; rw [ext],reg.trans (by rw [stack]; rfl)⟩
  · have place : t.RIP = 0x402ef4 := pc.trans (by rw [last]; rfl)
    obtain ⟨eff,_,ext⟩ := F4011a0P07.row402ef4.step prior.endpoint.refined.machine sel place step
    have kept : u.regValue .rsi = t.regValue .rsi := eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
    exact ⟨by unfold KernelTables; rw [ext],kept.trans (previous (by omega))⟩

/-- Only the response pointer in the 32-byte NSM header affects write
separation. The driver's length cap suffices for any encoded request length. -/
theorem writeBounds_ioctl_of_response {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000f6)
    (response : ∀ sp, s.external.space? ⟨0⟩ = some sp →
      littleEndianAt ((List.range 32).map (fun j => sp.readByte s.external.backing (0x447a50+j))) 16 8 = 0x44e040)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x4000f6 : BitVec 64) ∈ syscallPCs)
  apply writeBoundsFromInputs inv on site step
  have table := issueTable_of_parent inv src.extra.transfers src.prefixMachine on site (pc ▸ by decide)
  let b := (0x4000f6, Wrappers.pre4000f6)
  obtain ⟨start,⟨f,top,_,source,_,kept⟩,values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv src.extra.transfers src.prefixMachine on (by rw [pc]; rfl)
  have only : gateDirectSources (wrapperEntryPC b).toNat = [0x402efc] := by decide +kernel
  have loc : f.edge.before.RIP = 0x402efc := BitVec.toNat_inj.mp (List.mem_singleton.mp (only ▸ source))
  obtain ⟨_,_,prior,earlier,_,sel⟩ := callerArchive inv src.extra.transfers src.prefixMachine (List.mem_of_head? top)
  have addr : s.regValue .rdx = 0x447a50 :=
    (values .rdx).trans ((kept .rsi (by decide)).trans (ioctlCallerArg prior earlier sel loc))
  have nr : (Engine.syscallNumber (ThreadContext.capture s)).toNat = 16 := by
    change ((s.regValue .rax).setWidth 32).toNat = _
    rw [values .rax]; rfl
  refine ⟨table,CopyBounds.of_issue inv on site step ?_⟩
  rw [nr]
  constructor <;> intro tag <;> try contradiction
  change PrefixTransfers.NsmWriteDisjoint _ s.external (s.regValue .rdx)
  rw [addr]
  have spec : FrameTable.frameOf f.edge.before.RIP.toNat = .rel 0xfffffffffffff9d8 .phase := by rw [loc]; decide +kernel
  have slot := (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.phaseCaller_slot)
    inv src.extra.transfers (sourceFrameArchive src) top spec
  have cover := protectedAtIssue inv on site step
  constructor
  · intro j small
    exact ⟨⟨by change 0x408000 ≤ 0x447a50+j; omega,by change 0x447a50+j-0x408000 < 0x14c728; omega⟩,
      phaseLocal_clear inv src.extra.transfers (sourceFrameArchive src) cover top spec slot
        (by change 0x4479d0 ≤ 0x447a50+j; omega) (by change 0x447a50+j < 0x447fc8; omega)⟩
  · intro sp space raw j small
    have decoded : littleEndianAt raw 16 8 = 0x44e040 := response sp space
    rw [decoded]
    obtain ⟨g,m,b,stack,gs,ms,bs⟩ := phaseSlots_of_rows checkedRootRows checkedRootContinuations
      inv src.extra.transfers (sourceFrameArchive src) top spec
    apply (privconst% ProvableZdr.Gate.Proof.Pid1Prov.IssueCases ProvableZdr.Gate.Proof.Pid1Prov.clearAtSlots)
      (bases := [0x4479c8,0x447ff8,0x44bf98,0x44bff8]) (lo := 0x44e040) (n := 0x3000) cover
    · simp only [stack,List.map_cons,List.map_nil,slot,gs,ms,bs]; rfl
    · decide
    · exact Nat.lt_of_lt_of_le small (Nat.min_le_left _ _)

end ProvableZdr.Gate.Proof.Pid1Prov

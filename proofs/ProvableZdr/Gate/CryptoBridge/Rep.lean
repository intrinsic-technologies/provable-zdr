import ProvableZdr.Gate.CryptoBridge.Projected
import LinuxUserProofs.Step.StringModel

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Platform LinuxUserProofs.Bridge

/-- Transport one hardware iteration. The two evaluated repeat conditions must agree;
the successor can remain mid-REP. Exact writes and live flags apply to this iteration alone. -/
theorem paired_rep_iteration [Bindings] {r : RamState} {s : KernelState} {tid watch live}
    {code : CodeMap} {pr : RamState → Prop} {ps : KernelState → Prop}
    {er : RamState → Effect} {es : KernelState → Effect} {rr : RamState → Bool} {rs : KernelState → Bool}
    (ramRule : StepEffectRep pr code er rr) (ramExact : StepExactRep pr code er)
    (readyRam : ReadyMidRep r) (ramCode : CodeIn code r) (ramPre : pr r)
    (ref : KernelData.UserExecution s.external tid) (selected : s.external.userExecution? tid = some ref)
    (before : Ascon.AtCPU watch r s) (i : StepInputs) (readyLinux : ReadyMidRepAt i.tsc i.pageFaultPresent s)
    (processRule : StepEffectRepAt i.tsc i.pageFaultPresent ps code es rs)
    (processExact : StepExactRepAt i.tsc i.pageFaultPresent ps code es)
    (processCode : CodeIn code s) (processPre : ps (attemptState s i.bits))
    (allowed : Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    (common : ProjectedEffects live (clearRep r) (clearRep s) (er r) (es (attemptState s i.bits)))
    (sameRepeat : rr r = rs (attemptState s i.bits))
    (full : ∀ w ∈ (er r).writes, w.Full)
    (separate : ∀ w ∈ (er r).writes, ∀ a, w.component.Covers a →
      NoWriteAlias watch (Memory.space s.external) a) :
    ∃ t u, Machine.step r = some (.next t) ∧ Ordinary tid s i u ∧
      Ascon.AtCPU watch t u ∧ SameFlags live t u ∧ ReadyMidRep t ∧ ReadyMidRepAt 0 false u ∧
      t.Repeat_String_Operation = rr r ∧ t.Repeat_String_Operation = u.Repeat_String_Operation ∧
      (er r).Holds (clearRep r) (clearRep t) ∧ (es (attemptState s i.bits)).Holds (clearRep s) (clearRep u) ∧
      t.external = (applyWrites r (er r).writes).external ∧
      u.external = (applyWrites s (es (attemptState s i.bits)).writes).external := by
  obtain ⟨t, stepR, rt, flagR, rh⟩ := ramRule r readyRam ramCode ramPre
  have rm := ramExact r readyRam ramCode ramPre t stepR
  letI : Bindings := Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate
    (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  let a := attemptState s i.bits
  have ar : ReadyMidRep a := readyLinux.attemptState i.bits
  obtain ⟨u, stepU, ru, flagU, uh⟩ := processRule a ar processCode processPre
  have pm := (processExact a ar processCode processPre u stepU).trans
    (applyWrites_external_congr (show a.external = s.external from rfl) _)
  have proc : (es a).Holds (clearRep s) (clearRep u) :=
    ⟨uh.rip, uh.writes, uh.flags, uh.agrees.agree, uh.agrees.memory, uh.agrees.rest, uh.agrees.grow⟩
  obtain ⟨backing, layout⟩ := proc.agrees.grow
  have cpl : s.CPL = 3 := (ReadyToStep.model (s := clearRep s) readyLinux).cpl
  have ord : Ordinary tid s i u := ⟨ref, selected, run_of_step _ _ _ ref i cpl
    allowed stepU (classify_of_readyMidRepAt ref ru (SameTasks.of_backing layout))⟩
  have storedR : (clearRep t).external = (applyWrites (clearRep r) (er r).writes).external :=
    rm.trans (applyWrites_external_congr (show r.external = (clearRep r).external from rfl) _)
  have storedU : (clearRep u).external = (applyWrites (clearRep s) (es a).writes).external :=
    pm.trans (applyWrites_external_congr (show s.external = (clearRep s).external from rfl) _)
  have obsBefore : Ascon.AtCPU watch (clearRep r) (clearRep s) :=
    ⟨before.rip, before.regs, before.direction, before.bytes⟩
  obtain ⟨obs, flags⟩ := observes_of_projected (r := clearRep r) (s := clearRep s)
    (t := clearRep t) (u := clearRep u) obsBefore rh proc common full separate storedR storedU
  have ready : ReadyToStepAt 0 false (clearRep u) := ReadyToStepAt.of_inputs (s := clearRep u) ru
  exact ⟨t, u, stepR, ord, ⟨obs.rip, obs.regs, obs.direction, obs.bytes⟩, flags, rt, ready, flagR, flagR.trans (sameRepeat.trans flagU.symm),
    rh, proc, rm, pm⟩

end ProvableZdr.Gate.CryptoBridge

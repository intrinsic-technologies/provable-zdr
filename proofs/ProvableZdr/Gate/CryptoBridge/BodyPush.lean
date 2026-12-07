import ProvableZdr.Gate.CryptoBridge.BodyRule
import ProvableZdr.Gate.CryptoBridge.Interleaving

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Bridge

attribute [local instance] bodyBindings

/-- Step one linked register save. The progress equalities allow the next save to be
looked up at its successor PC with its actual stack pointer. The frame uses this row's own writes. -/
theorem LinkedRule.stepSave {text} (row : LinkedRule text) (x : Save) (encoded : row.bytes = x.bytes)
    {r : RamState} {s : KernelState} {tid watch flags inside} (i : StepInputs)
    (bare : ReadyToStep r)
    (bareCode : CodeIn (codeRange row.pc row.bytes) r) (barePre : DataPushPre row.pc r)
    (ref : KernelData.UserExecution s.external tid) (selected : s.external.userExecution? tid = some ref)
    (before : Ascon.AtCPU watch r s) (flagEq : SameFlags flags r s)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (code : CodeIn (codeRange row.pc row.bytes) s)
    (pre : ForAllInputs (DataPushPre row.pc) (attemptState s i.bits))
    (allowed : LinuxUser.Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    (bound : ∀ a, (Component.mem (pushAddr s) 8).Covers a → inside a.toNat)
    (watched : ∀ a, (Component.mem (pushAddr s) 8).Covers a →
      NoWriteAlias watch (LinuxUserProofs.Memory.space s.external) a)
    (outside : ∀ a : BitVec 64, ¬ inside a.toNat → ∀ w, (Component.mem (pushAddr s) 8).Covers w →
      NoWriteAlias (· = a) (LinuxUserProofs.Memory.space s.external) w) :
    ∃ t u, X86.Machine.step r = some (.next t) ∧ Ordinary tid s i u ∧ Ascon.AtCPU watch t u ∧
      ReadyToStep t ∧ ReadyToStepAt 0 false u ∧ SameFlags flags t u ∧
      (row.ramEffect r).Holds r t ∧ (row.effect (attemptState s i.bits)).Holds s u ∧
      t.RIP = row.pc + BitVec.ofNat 64 row.bytes.length ∧ u.RIP = t.RIP ∧
      stackPtr t = pushAddr r ∧ stackPtr u = pushAddr s ∧
      FootprintFrame (row.writes s i) inside s u := by
  obtain ⟨t, u, st, su, obs, rt, ru, flags', er, eu, frame⟩ := x.paired_effect row.pc i bare
    (encoded ▸ bareCode) barePre ref selected before flagEq ready (encoded ▸ code) pre allowed
    bound watched outside
  obtain ⟨tip, tsp⟩ := x.progress er
  have linuxProgress : (x.effect row.pc s).Holds s u := eu
  obtain ⟨uip, usp⟩ := x.progress linuxProgress
  rw [row.ramStack.save x encoded, row.stack.save x encoded]
  refine ⟨t, u, st, su, obs, rt, ru, flags', er, eu, ?_, uip.trans tip.symm, tsp, usp, ?_⟩
  · simpa [encoded] using tip
  · simpa [BodyRule.writes, row.stack.save x encoded] using frame

end ProvableZdr.Gate.CryptoBridge

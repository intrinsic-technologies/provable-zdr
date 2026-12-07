import ProvableZdr.Gate.CryptoBridge.Writes
import LinuxUserProofs.Bridge.Ascon
import X86Proofs.Lift.Lemma.Lockstep
import LinuxUserProofs.Step.Effect
import LinuxUserProofs.Step.Tasks

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift
open LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.Bridge

/-- The independently evaluated backends agree on control flow, register/memory writes,
and each flag that the continuation will read. A dead flag may be oracle-dependent. -/
structure ProjectedEffects (live : StatusFlag → Prop) (r : RamState) (s : KernelState)
    (er es : Effect) : Prop where
  rip : er.rip = es.rip
  writes : er.writes = es.writes
  flags : ∀ f, live f → ∃ v, er.flag r f = some v ∧ es.flag s f = some v

def SameFlags (live : StatusFlag → Prop) (r : RamState) (s : KernelState) : Prop :=
  ∀ f, live f → (StatusFlags.ofRFLAGS r.RFLAGS).get f = (StatusFlags.ofRFLAGS s.RFLAGS).get f

private theorem untouched {σ : Type} [PhysicalMemory σ] [MemoryLayout σ]
    {t u : X86.State σ} {e : Effect} (rule : e.Holds t u) (reg : Lift.Reg)
    (plain : reg.isFlag = false) (absent : ¬ ∃ w ∈ e.writes, w.component = reg.component) :
    reg.read u = reg.read t := by
  apply Reg.read_of_agreesExcept rule.agrees
  rintro h
  rcases Effect.mem_components.mp h with written | ⟨_, flags⟩ | pc
  · exact absent written
  · exact Reg.component_ne_flags plain flags
  · exact Reg.component_ne_rip reg pc

theorem reg_of_projected {r t : RamState} {s u : KernelState} {er es : Effect}
    (ram : er.Holds r t) (process : es.Holds s u) (writes : er.writes = es.writes)
    (full : ∀ w ∈ er.writes, w.Full) (reg : Lift.Reg) (plain : reg.isFlag = false)
    (cc : reg ≠ .fcc) (before : reg.read r = reg.read s) : reg.read t = reg.read u := by
  by_cases hit : ∃ w ∈ er.writes, w.component = reg.component
  · have left := writtenValue_of_holds plain cc (Write.allHold_iff.mp ram.writes) full hit
    have right := writtenValue_of_holds plain cc (Write.allHold_iff.mp process.writes)
      (writes ▸ full) (writes ▸ hit)
    exact left.trans ((congrArg (writtenValue reg) writes).trans right.symm)
  · exact (untouched ram reg plain hit).trans
      (before.trans (untouched process reg plain (writes ▸ hit)).symm)

theorem observes_of_projected {r t : RamState} {s u : KernelState} {watch live} {er es : Effect}
    (before : Ascon.AtCPU watch r s) (ram : er.Holds r t) (process : es.Holds s u)
    (same : ProjectedEffects live r s er es) (full : ∀ w ∈ er.writes, w.Full)
    (separate : ∀ w ∈ er.writes, ∀ a, w.component.Covers a → NoWriteAlias watch (Memory.space s.external) a)
    (ramMem : t.external = (applyWrites r er.writes).external)
    (processMem : u.external = (applyWrites s es.writes).external) :
    Ascon.AtCPU watch t u ∧ SameFlags live t u := by
  refine ⟨⟨ram.rip.trans (same.rip.trans process.rip.symm), ?_, ?_, ?_⟩, ?_⟩
  · change t.GPR = u.GPR
    apply Vector.ext
    intro i hi
    let n : BitVec 5 := ⟨i, hi⟩
    have eq := reg_of_projected ram process same.writes full (.gpr n) rfl (by intro eq; cases eq)
      (congrArg (fun g => (⟨64, g[gprIndex n]⟩ : Value)) before.regs)
    exact congrArg (fun v => Value.get 64 v) eq
  · have eq := reg_of_projected ram process same.writes full .df rfl (by decide)
      (congrArg (fun x => (⟨1, x⟩ : Value)) before.direction)
    exact congrArg (fun v => Value.get 1 v) eq
  · exact bytes_of_exact _ before.bytes separate ramMem (same.writes.symm ▸ processMem)
  · intro f used
    obtain ⟨v, le, ri⟩ := same.flags f used
    have left := ram.flag f
    have right := process.flag f
    rw [le] at left
    rw [ri] at right
    exact Eq.trans left (Eq.symm right)

/-- Transport one ordinary instruction while projecting out dead status flags. -/
theorem paired_step_projected [Bindings] {r : RamState} {s : KernelState} {tid watch live}
    {code : CodeMap} {pr : RamState → Prop} {ps : KernelState → Prop}
    {er : RamState → Effect} {es : KernelState → Effect}
    (ramRule : StepEffect pr code er) (ramExact : StepExact pr code er)
    (readyRam : ReadyToStep r) (ramCode : CodeIn code r) (ramPre : pr r)
    (ref : KernelData.UserExecution s.external tid) (selected : s.external.userExecution? tid = some ref)
    (before : Ascon.AtCPU watch r s) (i : StepInputs) (readyLinux : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (processRule : StepEffectAt i.tsc i.pageFaultPresent ps code es)
    (processExact : StepExactAt i.tsc i.pageFaultPresent ps code es)
    (processCode : CodeIn code s) (processPre : ps (attemptState s i.bits))
    (allowed : Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    (common : ProjectedEffects live r s (er r) (es (attemptState s i.bits)))
    (full : ∀ w ∈ (er r).writes, w.Full)
    (separate : ∀ w ∈ (er r).writes, ∀ a, w.component.Covers a →
      NoWriteAlias watch (Memory.space s.external) a) :
    ∃ t u, Machine.step r = some (.next t) ∧ Ordinary tid s i u ∧
      Ascon.AtCPU watch t u ∧ ReadyToStep t ∧ ReadyToStepAt 0 false u ∧
      SameFlags live t u ∧ (er r).Holds r t ∧ (es (attemptState s i.bits)).Holds s u ∧
      t.external = (applyWrites r (er r).writes).external ∧
      u.external = (applyWrites s (es (attemptState s i.bits)).writes).external := by
  obtain ⟨t, rs, rt, rh⟩ := ramRule r readyRam ramCode ramPre
  have rm := ramExact r readyRam ramCode ramPre t rs
  letI : Bindings := Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate
    (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  let a := attemptState s i.bits
  have ar : ReadyToStep a := readyLinux.attemptState i.bits
  obtain ⟨u, us, ru, uh⟩ := processRule a ar processCode processPre
  have m := processExact a ar processCode processPre u us
  have proc : (es a).Holds s u := ⟨uh.rip, uh.writes, uh.flags,
    uh.agrees.agree, uh.agrees.memory, uh.agrees.rest, uh.agrees.grow⟩
  obtain ⟨backing, layout⟩ := proc.agrees.grow
  have ord : Ordinary tid s i u := ⟨ref, selected, run_of_step _ _ _ ref i readyLinux.model.cpl
    allowed us (classify_of_ready ref ru (SameTasks.of_backing layout))⟩
  have mem := m.trans (applyWrites_external_congr (show a.external = s.external from rfl) _)
  obtain ⟨observed, flags⟩ := observes_of_projected before rh proc common full separate rm mem
  exact ⟨t, u, rs, ord, observed, rt, ReadyToStepAt.of_inputs ru, flags, rh, proc, rm, mem⟩

end ProvableZdr.Gate.CryptoBridge

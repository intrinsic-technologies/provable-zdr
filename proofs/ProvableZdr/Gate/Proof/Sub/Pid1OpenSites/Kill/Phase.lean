import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.Walk
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R4011a0P09
import ProvableZdr.Gate.Census.Rows.F4011a0P09

/-! # `KillPhase`: the session's phase at the kill CALL 0x403860

The parent's wait loop after the deadline sleep (`Pid1Prov/Wait4Rows.lean`, `.collect`):

```
40383f  mov $1,%edi ; mov %rbp,%rsi ; xor %edx,%edx
403849  call clock_nanosleep wrapper
40384e  cmp $-4,%rax
403852  je  40383f          ; EINTR: sleep again
403854  test %rax,%rax
403857  js  4057d3          ; error
40385d  mov %r13,%rdi
403860  call kill wrapper
```

Each instruction has a single predecessor, and the walk goes back one PID-1 instruction at a time
inside the child window (`Kill.stepBackW`): the `js` was not taken, so SF = 0 after the `test`,
so `rax` was nonnegative; the `je` and the `cmp` keep `rax`. At the sleep's continuation
`0x40384e` with a nonnegative `rax`, the session collects: that is the premise `SleepWoken`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- At the kill CALL of the wait loop the session collects. -/
def KillPhase : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x403860 → ∃ keys j r, (monAt installed h).session.phase = .collecting keys j r

/-- At the deadline sleep's continuation `0x40384e` with a nonnegative result in `rax`, the
session collects: the sleep returned 0 on its absolute kill deadline, and the monitor fed that
deadline as a wake-up to `.waitingToKill`. -/
def SleepWoken : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x40384e → (s.regValue .rax).msb = false →
  ∃ keys j r, (monAt installed h).session.phase = .collecting keys j r

/-- `KillPhase` at a state with source facts. -/
def KillPhaseAt : Prop := ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
  Control.selected s → s.RIP = 0x403860 →
  ∃ keys j r, (monAt installed h).session.phase = .collecting keys j r

/-- `SleepWoken` at a state with source facts. -/
def SleepWokenAt : Prop := ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
  Control.selected s → s.RIP = 0x40384e → (s.regValue .rax).msb = false →
  ∃ keys j r, (monAt installed h).session.phase = .collecting keys j r

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs
open NoChild Sub.Kept Sub.Kept.RegRows.R4011a0P09

theorem msb_403852 (woken : Launch.SleepWokenAt) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403852) :
    (s.regValue .rax).msb = false → Coll h :=
  stepBackW_src inv src sel pc (by decide +kernel) (fun t => (t.regValue .rax).msb = false)
    (capReg .rax (·.msb = false)) fun {pre t v i u es} _ before srcB on mem ran => by
      have ip : t.RIP = 0x40384e := pred1 mem (by decide +kernel)
      have k : KeepsReg 0x40384e .rax := keeps_fast F4011a0P09.row40384e reg40384e .rax (by decide)
      obtain ⟨tab,kept⟩ := k before on ip ran
      exact ⟨tab,fun _ q => woken before srcB on ip (by rw [← kept]; exact q)⟩

theorem msb_403854 (woken : Launch.SleepWokenAt) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403854) :
    (s.regValue .rax).msb = false → Coll h :=
  stepBackW_src inv src sel pc (by decide +kernel) (fun t => (t.regValue .rax).msb = false)
    (capReg .rax (·.msb = false)) fun {pre t v i u es} _ before srcB on mem ran => by
      have ip : t.RIP = 0x403852 := pred1 mem (by decide +kernel)
      have m := before.endpoint.refined.machine
      obtain ⟨ext,gprs,_,_,_,_⟩ := Launch.jcc8_exact_step 4 0xeb m on ip (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) ran
      exact ⟨by unfold KernelTables; rw [ext],
        fun _ q => msb_403852 woken before srcB on ip (by rw [← regValue_of_gpr gprs .rax]; exact q)⟩

theorem sf_403857 (woken : Launch.SleepWokenAt) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403857) :
    (StatusFlags.ofRFLAGS s.RFLAGS).SF = false → Coll h :=
  stepBackW_src inv src sel pc (by decide +kernel) (fun t => (StatusFlags.ofRFLAGS t.RFLAGS).SF = false)
    (capFlags (·.SF = false)) fun {pre t v i u es} _ before srcB on mem ran => by
      have ip : t.RIP = 0x403854 := pred1 mem (by decide +kernel)
      obtain ⟨eff,_,ext⟩ := F4011a0P09.row403854.step before.endpoint.refined.machine on ip ran
      have sf := (Launch.testFlags_self_s_z_o (u := u) (v := t.regValue .rax) eff.flags).1
      exact ⟨by unfold KernelTables; rw [ext],
        fun _ q => msb_403854 woken before srcB on ip (sf.symm.trans q)⟩

theorem coll_40385d (woken : Launch.SleepWokenAt) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x40385d) : Coll h :=
  stepBackW_src inv src sel pc (by decide +kernel) (fun _ => True) (fun _ q => q)
    (fun {pre t v i u es} _ before srcB on mem ran => by
      have ip : t.RIP = 0x403857 := pred1 mem (by decide +kernel)
      have m := before.endpoint.refined.machine
      obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step 8 0x1f76 m on ip (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) ran
      refine ⟨by unfold KernelTables; rw [ext], fun rip _ => ?_⟩
      rcases dest with ⟨_,taken⟩ | ⟨fall,_⟩
      · rw [rip] at taken; exact absurd taken (by decide)
      · refine sf_403857 woken before srcB on ip ?_
        cases hs : (StatusFlags.ofRFLAGS t.RFLAGS).SF
        · rfl
        · simp [condHolds,hs] at fall) trivial

theorem coll_403860 (woken : Launch.SleepWokenAt) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x403860) : Coll h :=
  stepBackW_src inv src sel pc (by decide +kernel) (fun _ => True) (fun _ q => q)
    (fun {pre t v i u es} _ before srcB on mem ran => by
      have ip : t.RIP = 0x40385d := pred1 mem (by decide +kernel)
      obtain ⟨_,_,ext⟩ := F4011a0P09.row40385d.step before.endpoint.refined.machine on ip ran
      exact ⟨by unfold KernelTables; rw [ext], fun _ _ => coll_40385d woken before srcB on ip⟩) trivial

/-- `KillPhaseAt` from the sleep's outcome at states with source facts. -/
theorem killPhase_at (woken : Launch.SleepWokenAt) : Launch.KillPhaseAt :=
  fun inv src sel pc => coll_403860 woken inv src sel pc

/-- `KillPhase` from source facts at every reachable state and the sleep's outcome. -/
theorem killPhase_of (facts : Facts) (woken : Launch.SleepWoken) : Launch.KillPhase :=
  fun inv sel pc => killPhase_at (fun inv _ => woken inv) inv (facts inv) sel pc

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill

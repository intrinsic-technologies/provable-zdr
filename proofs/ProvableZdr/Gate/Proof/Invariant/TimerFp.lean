import ProvableZdr.Gate.Proof.Invariant.TimerSignalFrame
import ProvableZdr.Gate.Proof.Files.GeneratedFrame

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser

/-- External state of a successful FXSAVE64, using the platform bindings that
signal delivery installs. The generated proof supplies this frame on the pin. -/
def FpPlatformFrame (p : Machine.Platform) : Prop := ∀ (s u : KernelState) (address : BitVec 64),
  (letI : X86.Machine.Bindings := p.bindings
   letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
   (X86.Instructions.Operations.FXSAVE true s.DS address 64).run s) = (.ok (),u) →
    Files.GeneratedExternal s.external u.external

theorem saved_fp_view {p : Machine.Platform} (frame : FpPlatformFrame p) : SavedFpView p := by
  intro s u addr saved
  letI : X86.Machine.Bindings := p.bindings
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
  unfold Signal.Frame.saveFpArea at saved
  cases run : (X86.Instructions.Operations.FXSAVE true s.DS addr 64).run s with
  | mk result next =>
    rw [run] at saved
    cases result with
    | ok v =>
      cases v
      cases saved
      obtain ⟨back,changes⟩ := (frame s u addr run).changes
      rcases changes with same | ⟨tid,t,trap,_,found,_,same⟩
      · rw [same]; rfl
      · rw [same]
        exact signalView_set (k := {s.external with backing := back}) found {t with phase := .trapped trap} rfl
    | error reason => cases reason <;> contradiction

end ProvableZdr.Gate.Proof.Timerfd

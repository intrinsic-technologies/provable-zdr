import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Bytes

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A certified crypto invocation retains PID 1 as its only task through
every prefix, including interleaved network decisions. -/
theorem crypto_solo {h s w} (inv : Invariant installed h s w) (live : Control.LiveCrypto h s) :
    CryptoBridge.Solo pid1 s := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  obtain ⟨pre,e,tail,im,ret,cut,call,c,edges,inside,_⟩ := live
  obtain ⟨prior,before⟩ := inv.prefix pre.length e (by simp [cut])
  rw [cut,List.take_left] at before
  obtain ⟨solo,ready,event⟩ := (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
    ProvableZdr.Gate.Proof.Census.LiveCryptoDF.cryptoCall_after_state) before call
  exact ((privconst% ProvableZdr.Gate.Census.LiveCryptoDF
    ProvableZdr.Gate.Proof.Census.LiveCryptoDF.liveCrypto_suffix_state)
    c c.path c.entry solo ready event edges inside).1

theorem parent_gate_with_child {h s w tid task} (inv : Invariant installed h s w)
    (selected : Control.selected s) (other : tid ≠ pid1) (found : s.external.task? tid = some task) :
    Control.GateInstruction s :=
  (inv.endpoint.refined.machine.control selected).resolve_right fun live =>
    other ((crypto_solo inv live).only _ _ found)

theorem parent_processor {h s w tid task} (inv : Invariant installed h s w)
    (selected : Control.selected s) (other : tid ≠ pid1) (found : s.external.task? tid = some task) :
    VM.ProcessorReady s ∧ VM.SyscallSetup s :=
  ⟨VM.ReadyMidRepAt.processor ((parent_gate_with_child inv selected other found).mid {}),
    inv.endpoint.refined.machine.syscall selected⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

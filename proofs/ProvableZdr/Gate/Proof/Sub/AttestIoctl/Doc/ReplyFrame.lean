import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ReplyArrival
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ParentSlot
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolWire
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Proof.Crypto.Memory

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup
open Sub.Pid1FdSources

/-- The parent executes no instruction after the archived completion. Peers preserve every
BSS byte while the parent context remains visible. -/
theorem ReplyArrival.bss {h s pre e tail v c w} (ret : ReplyArrival h s pre e tail v c)
    (inv : Invariant installed h s w) (src : SourceFacts h s) {a : Nat} (bss : Pid1BssAddress a) :
    Control.gateByte s a = Control.gateByte e.after a := by
  apply Cleanup.reached_observation_across (fun t => Control.gateByte t a)
    (pre := pre) (middle := tail) (by simpa only [List.append_assoc,List.singleton_append,← ret.split] using inv.reached)
  intro x mem
  obtain ⟨left,right,part⟩ := List.append_of_mem mem
  have whole : h = (pre ++ e :: left) ++ x :: right := by simp [ret.split,part]
  obtain ⟨_,prior⟩ := inv_at inv whole
  have earlier := src_at src whole
  obtain ⟨shown,notOwn⟩ := ret.idle x mem
  have idle : parentInstruction x = none := by
    cases eq : parentInstruction x with
    | none => rfl
    | some pc =>
      obtain ⟨i,d,sel,_⟩ := parentInstruction_source eq
      exact (notOwn ⟨i,d,sel⟩).elim
  exact KernelFrame.peer_bss_byte prior earlier.machine (earlier.extra.prefixData earlier.machine)
    earlier.extra.noKvmDevice (step_at inv whole) shown idle bss

/-- Both the eight-byte response length and the entire response survive to the wrapper RET. -/
theorem ReplyArrival.frame {h s pre e tail v c w} (ret : ReplyArrival h s pre e tail v c)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (raw : ByteArray) (size : raw.size ≤ 12288)
    (count : wordAt e.after 0x447a68 raw.size) (bytes : bytesAt e.after 0x44e040 raw) :
    wordAt s 0x447a68 raw.size ∧ bytesAt s 0x44e040 raw := by
  obtain ⟨task,found,_⟩ := inv.endpoint.pid1Process.task
  have anchor : ∃ a, (Control.gateByte s a).isSome = true :=
    ⟨0x408000,inv.endpoint.refined.machine.images.gateBssReadable found (by decide) (by decide)⟩
  constructor
  · apply ReadParts.bytesAt_keep count anchor
    intro j small
    rw [Crypto.littleBytes_size] at small
    exact ret.bss inv src (by unfold Pid1BssAddress; omega)
  · apply ReadParts.bytesAt_keep bytes anchor
    intro j small
    exact ret.bss inv src (by unfold Pid1BssAddress; omega)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc

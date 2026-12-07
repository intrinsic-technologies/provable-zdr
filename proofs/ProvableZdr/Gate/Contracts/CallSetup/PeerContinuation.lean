import ProvableZdr.Gate.Contracts.CallSetup.AtCryptoContinuation
import ProvableZdr.Gate.Contracts.CallSetup.ValidatorReturn
import ProvableZdr.Gate.Contracts.CallSetup.PeerSource

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 CryptoBridge Census

set_option maxRecDepth 32768 in
private theorem noValidatorFallthrough (k : ValidatorSite) :
    All.allEntries.all (fun row => !(rowTargets row.1 row.2).contains (BitVec.ofNat 64 k.continuation)) = true := by cases k <;> decide +kernel

theorem ValidatorSite.Copied.quiet {k : ValidatorSite} {h s u addr} (origin : k.Copied h s addr) (suffix : List Edge)
    (view : SameProcessView s u) : k.Copied (h ++ suffix) u addr := by
  apply origin.append suffix
  intro bs _ old
  unfold bytesAt Spec.Gate.memory at old ⊢
  simpa only [KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing] using old

theorem CopiedPeerAt.quiet {h s u addr} (origin : CopiedPeerAt h s addr) (suffix : List Edge)
    (view : SameProcessView s u) : CopiedPeerAt (h ++ suffix) u addr :=
  ValidatorSite.Copied.quiet (k := .peer) origin suffix view

/-- Recover the first successful validator return across intervening timer or network decisions. -/
theorem validatorOriginAtContinuation (k : ValidatorSite) (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = BitVec.ofNat 64 k.continuation) (first : Edge) (before : first.before = s) (ok : success s) :
    k.Copied (h ++ [first]) s 0x447bb8 := by
  let obs (h : List Edge) (t : KernelState) (_ : Machine.ThreadContext) :=
    Solo pid1 t ∧ ∀ e : Edge, e.before = t → success t → k.Copied (h ++ [e]) t 0x447bb8
  have all := @historyAtCryptoContinuation (BitVec.ofNat 64 k.continuation) k.caller (BitVec.ofNat 64 k.entry) obs rmi sb handlers
    (fun row mem => by simpa using List.all_eq_true.mp (noValidatorFallthrough k) row mem) (by cases k <;> decide)
    (by
      intro site mem
      have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != BitVec.ofNat 64 k.continuation) = true := by cases k <;> decide +kernel
      simpa using List.all_eq_true.mp checked site mem)
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
    (by cases k <;> decide +kernel) (by cases k <;> decide)
  have found : obs h s (Machine.ThreadContext.capture s) := by
    apply all _ _ frames inv _ (Control.activeContext sel.1 sel.2) pc
    · intro hist t d u es ctx _ _ other step archived
      obtain ⟨solo,source⟩ := archived
      obtain ⟨task,present,user⟩ := solo.user
      have active : Control.selected t := ⟨solo.current,by simp [present,user,Task.Phase.isUser]⟩
      obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (other i eq active).elim) step
      · refine ⟨view.solo solo,?_⟩
        intro next _ good
        have eax := congrArg (fun k : KernelState => (k.regValue .rax).setWidth 32) view.cpu
        have prior := source ⟨t,d,u,es⟩ rfl (eax.symm.trans good)
        exact prior.quiet [next] view
      · contradiction
    · intro hist src i u es v live selected step after pos
      obtain ⟨pre,call,body,split,site,issued,entry,out,inside,returned⟩ :=
        validatorFirstReturn k cover live selected.1 step after (by rw [pos]; cases k <;> decide)
      refine ⟨dispatcher_solo after.endpoint returned.1 (by rw [pos]; cases k <;> decide),?_⟩
      intro edge eq good
      refine ⟨pre,call,body,edge,[],by simp [split],site,issued,entry,inside,eq ▸ returned,eq ▸ good,?_⟩
      intro bs _ data
      simpa only [eq,out] using data
  exact found.2 first before ok

theorem validatorOriginAtContinuation_when (k : ValidatorSite)
    {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises) {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = BitVec.ofNat 64 k.continuation) (first : Edge) (before : first.before = s) (ok : success s) :
    k.Copied (h ++ [first]) s 0x447bb8 := by
  let obs (h : List Edge) (t : KernelState) (_ : Machine.ThreadContext) :=
    Solo pid1 t ∧ ∀ e : Edge, e.before = t → success t → k.Copied (h ++ [e]) t 0x447bb8
  have all := @historyAtCryptoContinuation_when (BitVec.ofNat 64 k.continuation) k.caller (BitVec.ofNat 64 k.entry) obs Q L handlers
    (fun row mem => by simpa using List.all_eq_true.mp (noValidatorFallthrough k) row mem) (by cases k <;> decide)
    (by
      intro site mem
      have checked : syscallPCs.all (fun ip => BitVec.add ip 2 != BitVec.ofNat 64 k.continuation) = true := by cases k <;> decide +kernel
      simpa using List.all_eq_true.mp checked site mem)
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
    (by cases k <;> decide +kernel) (by cases k <;> decide)
  have found : obs h s (Machine.ThreadContext.capture s) := by
    apply all _ _ q frames inv _ (Control.activeContext sel.1 sel.2) pc
    · intro hist t d u es ctx _ _ other step archived
      obtain ⟨solo,source⟩ := archived
      obtain ⟨task,present,user⟩ := solo.user
      have active : Control.selected t := ⟨solo.current,by simp [present,user,Task.Phase.isUser]⟩
      obtain view | dead := solo.interleaving (fun _ _ => False) (fun i eq => (other i eq active).elim) step
      · refine ⟨view.solo solo,?_⟩
        intro next _ good
        have eax := congrArg (fun k : KernelState => (k.regValue .rax).setWidth 32) view.cpu
        have prior := source ⟨t,d,u,es⟩ rfl (eax.symm.trans good)
        exact prior.quiet [next] view
      · contradiction
    · intro hist src i u es v qs live selected step after pos
      obtain ⟨pre,call,body,split,site,issued,entry,out,inside,returned⟩ :=
        validatorFirstReturn_on k (L.past (L.trunc qs)).transfers live selected.1 step after (by rw [pos]; cases k <;> decide)
      refine ⟨dispatcher_solo after.endpoint returned.1 (by rw [pos]; cases k <;> decide),?_⟩
      intro edge eq good
      refine ⟨pre,call,body,edge,[],by simp [split],site,issued,entry,inside,eq ▸ returned,eq ▸ good,?_⟩
      intro bs _ data
      simpa only [eq,out] using data
  exact found.2 first before ok

end ProvableZdr.Gate.Proof.CallSetup

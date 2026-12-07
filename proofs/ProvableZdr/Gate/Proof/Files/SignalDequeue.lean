import ProvableZdr.Gate.Proof.Files.SignalActions
import ProvableZdr.Gate.Proof.Files.FatalStep

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Global init still has its thread-group identity and all processes use
default or ignored signal dispositions. -/
structure DeliveryReady (k : KernelData) : Prop where
  root : k.hostFacts.nestedPidNamespace = .known false
  init : (k.task? pid1).map Task.process = some ProcessId.namespaceInit
  actions : defaultActions k

theorem DeliveryReady.of_process {k} (p : Pid1ProcessFacts k) (actions : defaultActions k) : DeliveryReady k := by
  obtain ⟨t,found,identity,_,_⟩ := p.task
  exact ⟨p.rootNamespace,by rw [found,Option.map_some,identity],actions⟩

private theorem DeliveryReady.modify {k tid} (old : DeliveryReady k) (f : Task → Task)
    (identity : ∀ t, (f t).process = t.process) : DeliveryReady (k.modifyTask tid f) := by
  refine ⟨old.root,?_,old.actions⟩
  rw [task?_modifyTask]
  split
  · rename_i eq
    subst tid
    simpa only [Option.map_map,Function.comp_def,identity] using old.init
  · exact old.init

/-- The two pending-signal sources and the wake flag update made by
deliverSignalsUpTo before it consults the selected signal's disposition. -/
def dequeueSignal (k : KernelData) (tid : Tid) (t : Task) (info : Signal.Info) : KernelData :=
  let next := if t.pendingSignals.contains info then k.setTask tid {t with pendingSignals := t.pendingSignals.erase info}
    else k.modifyProcess t.process fun p => {p with sharedPending := p.sharedPending.erase info}
  next.modifyTask tid fun t => {t with sharedSignalWake := !(t.unblockedSignals (next.sharedPending t)).isEmpty}

theorem dequeue_signal_frame {k tid t info} (ready : DeliveryReady k) (found : k.task? tid = some t) :
    CopyFrame k (dequeueSignal k tid t info) ∧ DeliveryReady (dequeueSignal k tid t info) := by
  unfold dequeueSignal
  split
  · refine ⟨(CopyFrame.setTask _ _ _).trans (.modifyTask _ _ _),DeliveryReady.modify ?_ _ (fun _ => rfl)⟩
    refine ⟨ready.root,?_,ready.actions⟩
    rw [task?_setTask]
    split
    · subst tid
      have original := ready.init
      rw [found] at original
      exact original
    · exact ready.init
  · let k' := k.modifyProcess t.process fun p => {p with sharedPending := p.sharedPending.erase info}
    have after : DeliveryReady k' := ⟨ready.root,ready.init,ready.actions.dequeue t.process info⟩
    refine ⟨?_,DeliveryReady.modify after _ (fun _ => rfl)⟩
    have before : CopyFrame k (k.modifyProcess t.process fun p => {p with sharedPending := p.sharedPending.erase info}) :=
      ⟨rfl,rfl,fun old => ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩⟩
    exact before.trans (.modifyTask _ _ _)

end ProvableZdr.Gate.Proof.Files

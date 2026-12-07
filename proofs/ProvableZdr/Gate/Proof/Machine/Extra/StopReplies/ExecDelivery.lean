import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.ExecCaller
import ProvableZdr.Gate.Proof.Machine.Extra.ScheduleDelivery

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

private theorem deliver {h s u v tid answers events es} (held : Held h s v.external)
    (ready : Files.DeliveryReady v.external) (inactive : ∀ t, v.external.task? tid = some t → t.rseq = none)
    (clear : Machine.debugPending v = false) (done_ : Engine.deliverSignals P v tid events = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have stop := held.stop
  have atV : ScheduleState (paused s v.external).external v.external :=
    ⟨(Resources.initial stop held.noStart).tables rfl rfl rfl rfl rfl rfl,fun id t row => saved_of_stop stop id t row⟩
  have after := atV.delivery ready inactive done_
  have kept := ChildKept.default_delivery ready done_
  have stores := KernelFrame.delivery_storage ready inactive done_
  have disk := congrArg KernelData.fileSystem stores.fields
  apply collapse (a := []) (b := []) (es := []) (fs := []) (m := paused s v.external)
  apply after.resources.stop stop kept.exe (debug_of_saved after.saved (fun _ _ _ _ _ => (delivery_debug ready done_).trans clear))
    (fun _ _ _ hit en => issue_of_task_rows stop _ _ kept.tasks hit en)
  intro id old new e w _ _ _ _ space _ _ args
  apply waitArgs_of_space (s := paused s v.external) (u := u) _ disk args
  change u.external.spaces.get? new.space = v.external.spaces.get? old.space
  rw [stores.spaces,space]

theorem returned {h s u tid answers es r value} (held : Held h s r.kernel)
    (mi : MachineInv s) (ready : Files.DeliveryReady r.kernel) (inactive : NoRseq {s with external := r.kernel})
    (out : r.outcome = .returns value) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨o,k,events⟩ := r
  cases out
  let mid := {s with external := k}
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true] at done_
  -- lean-x86: a restart code is a gap on both sides of the clone-restart test.
  have gapIte : ∀ (c : Prop) {_ : Decidable c} (a b),
      (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
    intro c _ a b
    by_cases hc : c <;> simp [hc]
  split at done_
  case isTrue =>
    exfalso
    repeat' (first | contradiction | exact gapIte _ _ _ done_ | split at done_)
  cases hc : k.pendingSyscall? tid with
  | none => simp [hc] at done_
  | some call =>
    simp only [hc] at done_
    obtain ⟨_,row,ph⟩ := pendingSyscall_lookup call
    let next := Engine.resumeSyscall mid call (Engine.returnFromSyscall call.entry value)
    have live : Files.DeliveryReady next.external := by
      refine ⟨ready.root,?_,ready.actions⟩
      change ((k.setTask tid {call.task with phase := .user}).task? pid1).map _ = _
      rw [task?_setTask]; split
      · rename_i eq
        subst tid; simpa only [row,Option.map_some] using ready.init
      · exact ready.init
    have unreg (t) (hit : next.external.task? tid = some t) : t.rseq = none := by
      change (k.setTask tid _).task? tid = some t at hit
      rw [task?_setTask,ite_eq_left rfl] at hit
      cases hit
      exact inactive tid call.task row
    have cpu := saved_of_stop held.stop _ _ row
    rw [ph] at cpu
    apply deliver (v := next) _ live unreg cpu done_
    exact setCaller (fresh := {call.task with phase := .user}) held row ph (.inr rfl) (held.stop.exitWork _ _ row).1 rfl (fun _ mem => mem)

theorem executed {h s u tid answers es r ip sp} (held : Held h s r.kernel)
    (mi : MachineInv s) (ready : Files.DeliveryReady r.kernel) (inactive : NoRseq {s with external := r.kernel})
    (out : r.outcome = .executes ip sp) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true,out] at done_
  split at done_ <;> try contradiction
  split at done_ <;> try contradiction
  exact deliver (v := (Loader.startThread P ip sp).installUser {s with external := r.kernel}) held ready (inactive _) rfl done_

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec

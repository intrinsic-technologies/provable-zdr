import ProvableZdr.Gate.Contracts.Receive.ReadFrameSyscall
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineNoWait
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitFrame
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.OutsideFrame
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ThreadDelivery
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.TraceProofs.ProjectionDomain

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs

def WaitFreePhase : Task.Phase → Prop
  | .blocked .. => False
  | .exiting w => w.wait = none
  | _ => True

def WaitFree (tid : Tid) (k : KernelData) : Prop :=
  ∀ t, k.task? tid = some t → WaitFreePhase t.phase

namespace WaitFree

theorem held {tid k t} (free : WaitFree tid k) (row : k.task? tid = some t) : t.heldWait = none := by
  have prior := free _ row
  cases ph : t.phase <;> simp_all [Task.heldWait,WaitFreePhase]

theorem live {h s tid t} (src : SourceFacts h s) (safe : Llama2c.PrefixConfined engineElf)
    (image : EngineAt s tid) (row : s.external.task? tid = some t) (fresh : t.exitWork = none) :
    WaitFree tid s.external := by
  intro b found
  cases Option.some.inj (found.symm.trans row)
  have empty := engineHeldWaitAtExitStart src safe image row fresh
  cases ph : t.phase <;> simp_all [WaitFreePhase,Task.exitWork,Task.heldWait]

theorem set {tid k} (old : WaitFree tid k) (id : Tid) (new : Task) (free : WaitFreePhase new.phase) :
    WaitFree tid (k.setTask id new) := by
  intro t row
  rw [task?_setTask] at row
  split at row
  · cases row; exact free
  · exact old _ row

theorem modify {tid k} (old : WaitFree tid k) (id : Tid) (f : Task → Task)
    (phase : ∀ t, (f t).phase = t.phase) : WaitFree tid (k.modifyTask id f) := by
  intro t row
  rw [task?_modifyTask] at row
  split at row
  · subst id
    obtain ⟨b,atB,rfl⟩ := Option.map_eq_some_iff.mp row
    rw [phase]; exact old _ atB
  · exact old _ row

theorem group {tid k} (old : WaitFree tid k) (pid proc status) :
    WaitFree tid (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  intro t hit
  by_cases none_ : t.exitWork = none
  · obtain ⟨b,row,ph⟩ := Sub.ChildExecPath.PhaseFrame.groupExit _ _ _ _ _ tid t hit none_
    exact ph ▸ old _ row
  · cases ph : t.phase <;> simp [Task.exitWork,ph] at none_
    rename_i work
    change work.wait = none
    have staged := groupExitWaitOrigin (tid := tid) (work := work) (members := k.threadsInOrder pid)
      (pid := pid) (proc := proc) (status := status) (by rw [hit]; simp [Task.exitWork,ph])
    rcases staged with prior | ⟨b,mem,wait⟩
    · obtain ⟨b,row,was⟩ := Option.bind_eq_some_iff.mp prior
      have free := old _ row
      cases mode : b.phase <;> simp [Task.exitWork,mode] at was
      cases was
      simpa only [mode,WaitFreePhase] using free
    · have row : k.task? tid = some b :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_filter.mp (List.mem_mergeSort.mp mem)).1
      exact wait.trans (old.held row)

theorem scan {tid k u} (old : WaitFree tid k) (steps : KernelFrame.Scan k u) : WaitFree tid u := by
  induction steps with
  | refl => exact old
  | clearWake => exact old.modify _ _ (fun _ => rfl)
  | @dequeue k id t ready row info =>
    let mid := if t.pendingSignals.contains info then k.setTask id {t with pendingSignals := t.pendingSignals.erase info}
      else k.modifyProcess t.process fun p => {p with sharedPending := p.sharedPending.erase info}
    have next : WaitFree tid mid := by
      dsimp only [mid]
      split
      · by_cases eq : tid = id
        · subst id; exact old.set _ _ (old t row)
        · intro b hit
          rw [task?_setTask,if_neg (Ne.symm eq)] at hit
          exact old b hit
      · exact old
    exact next.modify id (fun t => {t with sharedSignalWake := !(t.unblockedSignals (mid.sharedPending t)).isEmpty}) (fun _ => rfl)
  | fatal ready ran =>
    obtain ⟨_,_,_,eq⟩ := KernelFrame.fatal_group ready ran
    rw [eq]; exact old.group _ _ _
  | trans _ _ ih jh => exact jh (ih old)

theorem delivery {tid s u who es out intr} (old : WaitFree tid s.external) (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals P s who es intr = .next u out) : WaitFree tid u.external := by
  obtain ⟨v,events,scanned,refresh⟩ := KernelFrame.delivery_end ready ran
  have kept := old.scan scanned
  simp only [Rseq.onUserReturn] at refresh
  cases ref : Rseq.refreshIfNotified v.external who with
  | error err => rw [ref] at refresh; cases err <;> contradiction
  | ok k =>
    rw [ref] at refresh; cases refresh
    unfold Rseq.refreshIfNotified at ref
    split at ref
    · have same := rseq_refresh_phase (q := tid) ref
      intro t hit
      rw [hit,Option.map_some] at same
      obtain ⟨b,found,ph⟩ := Option.map_eq_some_iff.mp same.symm
      exact ph ▸ kept _ found
    · cases ref; exact kept

end WaitFree
end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

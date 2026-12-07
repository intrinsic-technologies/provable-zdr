import ProvableZdr.Gate.Proof.Invariant.TimerExitNotify
import ProvableZdr.Gate.Proof.Files.Notify

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContextNotify
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- The resource tables, filesystem contexts and socket records of a notification. -/
def resources (k : KernelData) :=
  ((k.ttys, k.fileSystem, k.backing, k.spaces, k.pipes, k.openFiles, k.drivers.kvm), k.fsContexts, k.sockets)

local macro "resultLaw%" nm:ident : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Invariant.TimerExitNotify (`ProvableZdr.Gate.Proof.Timerfd ++ nm.getId.eraseMacroScopes)))

private abbrev Returns {α : Type} (Q : α → Prop) (m : SysM α) := (resultLaw% Returns) Q m

local notation "resultRet" => (resultLaw% ret)
local notation "resultStop" => (resultLaw% stop)
private theorem resultSeq {α β} {P : α → Prop} {Q : β → Prop} {m : SysM α} {f : α → SysM β}
    (pre : Returns P m) (rest : ∀ a, P a → Returns Q (f a)) : Returns Q (m >>= f) :=
  (resultLaw% seq) pre rest
local notation "resultTail" => (resultLaw% tail)
local notation "resultEither" => (resultLaw% either)
local notation "resultLoop" => (resultLaw% loop)

variable {base : KernelData}
private abbrev Kept (base k : KernelData) := resources k = resources base

private theorem reparent_children (k : KernelData) (children parent ext) (free : (Kept base) k) :
    (Kept base) (k.reparentChildren children parent ext) := by
  unfold KernelData.reparentChildren
  apply List.foldlRecOn (motive := (Kept base)) _ _ free
  exact fun _ old _ _ => old

private theorem change_group (k : KernelData) (pid f) (free : (Kept base) k) :
    (Kept base) (k.modifyProcess pid f) := free

private theorem prepare {k u : KernelData} {pid q} (free : (Kept base) k)
    (ran : k.prepareParentNotification pid = .ok (u,q)) : (Kept base) u := by
  cases childEq : k.process? pid with
  | none => simp [KernelData.prepareParentNotification, childEq] at ran
  | some child =>
    cases ownerEq : child.parentThread with
    | none =>
      cases auto : child.externalParent.isNone && k.tasks.isEmpty <;>
        simp [KernelData.prepareParentNotification, childEq, ownerEq, auto, Pure.pure, Except.pure] at ran <;>
        obtain ⟨rfl, rfl⟩  := ran <;> exact free
    | some owner =>
      cases taskEq : k.task? owner with
      | none => simp [KernelData.prepareParentNotification, childEq, ownerEq, taskEq] at ran
      | some task =>
        cases parentEq : k.process? task.process with
        | none => simp [KernelData.prepareParentNotification, childEq, ownerEq, taskEq, parentEq] at ran
        | some parent =>
          let action := parent.action Signal.SIGCHLD
          cases already : (action.handler == Signal.SIG_IGN || parent.groupExit.isSome ||
            parent.sharedPending.any (·.number == Signal.SIGCHLD)) <;>
            cases need : (!action.ignores Signal.SIGCHLD || Signal.member task.blockedSignals Signal.SIGCHLD) <;>
            cases reap : (action.handler == Signal.SIG_IGN || action.flags &&& Signal.SA_NOCLDWAIT != 0) <;>
            simp only [action] at already need reap <;>
            simp only [KernelData.prepareParentNotification, childEq, ownerEq, taskEq, parentEq,
              already, need, reap, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at ran <;>
            obtain ⟨rfl, rfl⟩  := ran <;> exact free

private theorem prepared (k : KernelData) (pid) (free : (Kept base) k) :
    Returns (fun p : KernelData × Bool => (Kept base) p.1)
      (liftM ((k.prepareParentNotification pid).mapError Stop.gap)) := by
  constructor
  intro c last v ran
  cases got : k.prepareParentNotification pid with
  | error e => rw [got] at ran; contradiction
  | ok p =>
    rcases p with ⟨u,q⟩
    rw [got] at ran; cases ran; exact prepare free got

theorem finished {k u : KernelData} {pid status notify es} (free : (Kept base) k)
    (ran : k.finishProcess pid status notify = .ok (u,es)) : (Kept base) u := by
  let marked := k.modifyProcess pid fun p => {p with groupExit := some status, leaderExitStatus := some notify}
  change (do let (next,queue) ← marked.prepareParentNotification pid
             if queue then pure ({next with notifyingChild := some pid}, [])
             else pure (next, [Event.exit pid status])) = _ at ran
  cases got : marked.prepareParentNotification pid with
  | error e => rw [got] at ran; contradiction
  | ok pair =>
    obtain ⟨next,q⟩ := pair
    have ok := prepare (k := marked) free got
    rw [got] at ran
    cases q <;> cases ran <;> exact ok

local macro "exfn " nm:ident : term => pure (Lean.mkIdent
  (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit (`LinuxUser.Syscalls.Exit ++ nm.getId.eraseMacroScopes)))
local macro "unfold_exit " nm:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit
    (`LinuxUser.Syscalls.Exit ++ nm.getId.eraseMacroScopes))))

private theorem passed (k : KernelData) (ancestors) (free : (Kept base) k) :
    Returns (Kept base) ((exfn passOverAncestors) k ancestors) := by
  unfold_exit passOverAncestors
  with_reducible refine resultSeq (P := (Kept base)) ?_ (fun v ok => resultRet ok)
  with_reducible refine resultLoop (Kept base) ancestors k free ?_
  intro x acc ok
  repeat' first | (refine resultRet ?_; exact ok) | exact resultStop _ | with_reducible refine resultTail (fun _ => ?_) | dsimp only | split

private theorem adopter (k : KernelData) (free : (Kept base) k) :
    Returns (fun p : KernelData × Tid => (Kept base) p.1) ((exfn initAdopter) k) := by
  unfold_exit initAdopter
  repeat' first | (refine resultRet ?_; exact free) | exact resultStop _ | with_reducible refine resultTail (fun _ => ?_) | dsimp only | split

theorem queued {k u : KernelData} {pid a answers rest} (free : Kept base k)
    (got : k.queueParentNotification pid a answers = some (u,rest)) : Kept base u := by
  have change := (privconst% ProvableZdr.Gate.Proof.Files.Notify ProvableZdr.Gate.Proof.Files.queued_resources) got
  have same := congrArg resources change
  exact same.trans free

theorem parent {k u : KernelData} {answers es} (got : k.notifyParent answers = some (u,es)) :
    resources u = resources k := by
  have change := (privconst% ProvableZdr.Gate.Proof.Files.Notify ProvableZdr.Gate.Proof.Files.notify_resources) got
  have same := congrArg resources change
  exact same

/-- The SIGCHLD that `adoptChildren` queues is read with `readWith`; the queued kernel keeps the
resources. -/
private theorem read_queued {k : KernelData} {pid allocated} (free : (Kept base) k) :
    Returns (Kept base) (readWith (k.queueParentNotification pid allocated)) := by
  constructor
  intro c l v ran
  unfold readWith at ran
  obtain ⟨c0, m0, hget, ran⟩ := run_bind_ok ran
  cases hget
  split at ran
  · next value rest heq =>
    obtain ⟨_, m1, rm, rfin⟩ := run_bind_ok ran
    cases rm; cases rfin
    exact queued free heq
  · cases ran

private theorem adopted (k : KernelData) (children adopter) (free : (Kept base) k) :
    Returns (Kept base) ((exfn adoptChildren) k children adopter) := by
  unfold_exit adoptChildren
  have start := reparent_children k children (some adopter) .unknown free
  have finish (kernel : KernelData) (rest : List ProcessId) (ok : (Kept base) kernel) :
      Returns (Kept base) ((forIn rest kernel fun pid (acc : KernelData) => do
        let packet ← liftM ((acc.prepareParentNotification pid).mapError Stop.gap)
        pure (ForInStep.yield packet.1)) >>= fun (u : KernelData) => pure u) := by
    refine resultSeq (P := (Kept base)) ?_ (fun v held => resultRet held)
    apply resultLoop (Kept base) rest kernel ok
    intro pid acc held
    exact resultSeq (prepared acc pid held) (fun ⟨_,_⟩ safe => resultRet safe)
  dsimp only
  split
  · refine resultSeq (prepared _ _ start) ?_
    rintro ⟨next,q⟩ ok
    dsimp only
    split
    · repeat' first
        | (exact finish _ _ (by assumption))
        | (with_reducible refine resultSeq (read_queued start) (fun _ held => ?_))
        | exact resultStop _
        | (with_reducible refine resultTail (fun _ => ?_))
        | dsimp only
        | split
    · exact finish _ _ ok
  · exact resultRet start

set_option maxHeartbeats 900000 in
private theorem reparent_held (k : KernelData) (tid : Tid) (task : Task) (free : (Kept base) k) :
    Returns (Kept base) ((exfn reparent) k tid task) := by
  unfold_exit reparent
  dsimp only
  repeat' first
    | (intro item acc held)
    | (with_reducible refine resultSeq (P := fun _ => False) (resultStop _) (fun _ h => nomatch h))
    | (with_reducible refine resultRet ?_; first | exact free | exact held)
    | (with_reducible refine resultRet (reparent_children _ _ _ _ ?_); exact free)
    | with_reducible refine resultEither _ (fun _ => ?_) (fun _ => ?_)
    | (with_reducible refine resultSeq (resultLoop (Kept base) _ _ (by assumption) ?_) (fun v hv => ?_))
    | (with_reducible refine resultRet ?_; assumption)
    | (with_reducible refine resultRet ?_; exact reparent_children _ _ _ _ (by assumption))
    | (with_reducible refine adopted _ _ _ ?_; first | assumption | split <;> assumption)
    | (with_reducible refine adopted _ _ _ (change_group _ _ _ ?_); assumption)
    | with_reducible exact resultStop _
    | (with_reducible refine resultSeq (passed _ _ (by assumption)) (fun _ held => ?_))
    | (with_reducible refine resultSeq (adopter _ (by assumption)) (fun p held => ?_); rcases p with ⟨_,_⟩)
    | (with_reducible refine resultTail (fun _ => ?_))
    | dsimp only
    | split
  all_goals apply (resultLaw% ret)
  all_goals first
    | assumption
    | exact reparent_children _ _ _ _ free
    | solve_by_elim
    | (change resources _ = resources base; assumption)

theorem reparent {k u : KernelData} {tid t ctx last}
    (ran : ((exfn reparent) k tid t).run ctx = .ok (u,last)) : resources u = resources k :=
  (resultLaw% Returns.holds) (reparent_held k tid t (base := k) rfl) ran

end ProvableZdr.Gate.Proof.Pid1Entries.FsContextNotify

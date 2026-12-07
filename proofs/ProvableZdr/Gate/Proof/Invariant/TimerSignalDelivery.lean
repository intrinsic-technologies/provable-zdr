import ProvableZdr.Gate.Proof.Invariant.TimerSignalFrame
import ProvableZdr.Gate.Proof.Invariant.TimerFatalView

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs

def ViewPost (initial : KernelData) : Step.Result → Prop
  | .next s _ => SignalViewAt initial s.external
  | _ => True

private theorem keep_modify {i k} (old : SignalViewAt i k) (tid : Tid) (f : Task → Task)
    (same : ∀ t, (f t).process = t.process) : SignalViewAt i (k.modifyTask tid f) :=
  (signalView_modify k tid f same).trans old

local macro "killStep" : term => do
  let fn := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Engine `LinuxUser.Engine.killProcessStep)
  `(@$fn:ident)

local macro "finishSignals" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Engine `LinuxUser.Engine.finishSignalDelivery))

private theorem mask_view {initial k} (old : SignalViewAt initial k) (tid mask) :
    SignalViewAt initial (KernelData.setSignalMask k tid mask) := by
  unfold KernelData.setSignalMask
  simp only [Id.run]
  split
  · rename_i task lookup
    split
    · exact old
    · let next := k.retargetSignals tid task (mask &&& ~~~task.blockedSignals)
      let updatedTask := {task with blockedSignals := mask}
      let final := {updatedTask with sharedSignalWake := !(updatedTask.unblockedSignals (next.sharedPending updatedTask)).isEmpty}
      exact (signalView_set_after lookup (signalView_retarget k tid task _) final rfl).trans old
  · exact old

private theorem delivered_view {initial k} (old : SignalViewAt initial k) (tid sig act) :
    SignalViewAt initial (Signal.Frame.delivered k tid sig act) := by
  have reset (v : KernelData) (h : SignalViewAt initial v) :
      SignalViewAt initial (Signal.Frame.resetOneShot v tid sig act) := by
    unfold Signal.Frame.resetOneShot
    repeat first | exact h | split
  unfold Signal.Frame.delivered
  apply reset
  apply keep_modify
  · split <;> first | exact old | exact mask_view old _ _
  · intro _; rfl

private def WritePost (initial : KernelData) :
    Except (KernelData × Signal.Frame.Growths) (Step.Result × Signal.Frame.Growths) → Prop
  | .error (k, _) => SignalViewAt initial k
  | .ok (.next s _, _) => SignalViewAt initial s.external
  | _ => True

private theorem write_frame {p s initial}
    (safe : SignalViewAt initial s.external)
    (fp : SavedFpView p) (tid signal act info events growths) :
    WritePost initial (Engine.writeFrame p s tid signal act info events growths) := by
  unfold Engine.writeFrame
  split
  · trivial
  cases rr : Rseq.refresh s.external tid with
  | error stop => cases stop <;> trivial
  | ok k =>
    dsimp only
    have excl := (signalView_refresh rr).trans safe
    let v : KernelState := {s with external := k}
    have keep := signal_frame_view (s := v) (act := act) (info := info) (g := growths)
      excl fp
    cases delivery : Signal.Frame.deliver p v act info growths with
    | error err =>
      rw [delivery] at keep
      change Signal.Frame.deliver p {s with external := k} act info growths = _ at delivery
      cases err <;> first | trivial | exact keep
    | ok pair =>
      obtain ⟨entered,g⟩ := pair
      rw [delivery] at keep
      change Signal.Frame.deliver p {s with external := k} act info growths = _ at delivery
      exact keep_modify (delivered_view keep tid signal act) tid (fun task => {task with phase := .user}) (fun _ => rfl)

def FatalView (initial : KernelData) : Prop :=
  ∀ (s : KernelState) pid status events forced, SignalViewAt initial s.external →
    ViewPost initial (killStep s pid status events forced)

private theorem force_view {i k} (old : SignalViewAt i k) (tid fatal) :
    SignalViewAt i (Engine.forceSigsegv k tid fatal) := by
  unfold Engine.forceSigsegv
  split
  · exact old
  · dsimp only
    split
    · exact old
    · apply keep_modify
      · unfold KernelData.clearUnkillable
        split <;> exact old
      · intro _; rfl
private theorem reset_view {i k} (old : SignalViewAt i k) (tid sig act) :
    SignalViewAt i (Signal.Frame.resetOneShot k tid sig act) := by
  unfold Signal.Frame.resetOneShot
  repeat first | exact old | split

private theorem handler_post {s p initial} (safe : SignalViewAt initial s.external)
    (fp : SavedFpView p) (kill : FatalView initial) (tid signal action info events growths) :
    ViewPost initial (Engine.enterHandlerGrowing p s tid signal action info events growths).1 := by
  unfold Engine.enterHandlerGrowing
  have first := write_frame safe fp tid signal action info events growths
  cases wrote : Engine.writeFrame p s tid signal action info events growths with
  | ok pair =>
    obtain ⟨result,g⟩ := pair
    rw [wrote] at first
    cases result <;> exact first
  | error pair =>
    obtain ⟨k, g⟩ := pair
    rw [wrote] at first
    let v := Engine.forceSigsegv (Signal.Frame.resetOneShot k tid signal action) tid (signal == Signal.SIGSEGV)
    have keep : SignalViewAt initial v := force_view (reset_view first _ _ _) _ _
    dsimp only
    cases ht : v.task? tid with
    | none => trivial
    | some t =>
      dsimp only
      cases hp : v.process? t.process with
      | none => trivial
      | some proc =>
        dsimp only
        split
        · exact (signalView_set ht {t with phase := .user} rfl).trans keep
        cases handler : Engine.forcedHandler proc t Signal.SIGSEGV with
        | none => exact kill {s with external := v} _ _ _ _ keep
        | some h =>
          dsimp only
          have second := write_frame (s := {s with external := v}) keep fp tid
            Signal.SIGSEGV h Engine.forcedSigsegvInfo events g
          cases next : Engine.writeFrame p {s with external := v} tid Signal.SIGSEGV h
              Engine.forcedSigsegvInfo events g with
          | ok pair =>
            obtain ⟨r,g'⟩ := pair
            rw [next] at second
            cases r <;> exact second
          | error pair =>
            obtain ⟨k',g'⟩ := pair
            rw [next] at second
            exact kill {s with external := k'} _ _ _ _ second
private theorem finish_post {initial s} (safe : SignalViewAt initial s.external) (events interrupted) :
    ViewPost initial (finishSignals s events interrupted) := by
  cases interrupted with
  | none => exact safe
  | some pair => obtain ⟨n,code⟩ := pair; exact safe

private theorem signal_fuel {p initial} (fp : SavedFpView p) (kill : FatalView initial)
    (fuel : Nat) (s : KernelState) (tid events interrupted growths) (safe : SignalViewAt initial s.external) :
    ViewPost initial (Engine.deliverSignalsUpTo p fuel s tid events interrupted growths) := by
  let clean (k : KernelData) := if (k.task? tid).any (·.sharedSignalWake) then
    k.modifyTask tid (fun t => {t with sharedSignalWake := false}) else k
  have finished (v : KernelState) (es intr) (hv : SignalViewAt initial v.external) :
      ViewPost initial (finishSignals {v with external := clean v.external} es intr) := by
    apply finish_post
    unfold clean
    split
    · apply keep_modify hv; intro _; rfl
    · exact hv
  induction fuel generalizing s events interrupted growths with
  | zero => exact finished _ _ _ safe
  | succ n ih =>
    simp only [Engine.deliverSignalsUpTo]
    cases ht : s.external.task? tid with
    | none => simpa only [clean,ht] using finished s events interrupted safe
    | some t =>
      cases hs : t.nextSignal? <|> t.nextSignal? (s.external.sharedForDelivery t) with
      | none => simpa only [clean,ht,hs] using finished s events interrupted safe
      | some info =>
        dsimp only
        rw [hs]
        dsimp only
        cases hp : s.external.process? t.process with
        | none => trivial
        | some proc =>
          let kern := if t.pendingSignals.contains info then
            s.external.setTask tid {t with pendingSignals := t.pendingSignals.erase info}
            else s.external.modifyProcess t.process (fun pr => {pr with sharedPending := pr.sharedPending.erase info})
          let v : KernelState := {s with external := kern.modifyTask tid fun t => {t with
            sharedSignalWake := !(t.unblockedSignals (kern.sharedPending t)).isEmpty}}
          have hv : SignalViewAt initial v.external := by
            apply keep_modify
            · unfold kern
              split
              · exact (signalView_set ht {t with pendingSignals := t.pendingSignals.erase info} rfl).trans safe
              · exact safe
            · intro _; rfl
          let action := proc.action info.number
          let w := match interrupted with
            | none => v
            | some (num,code) => Engine.settleInterrupted v num code (some action)
          have hw : SignalViewAt initial w.external := by unfold w; split <;> exact hv
          dsimp only
          change ViewPost initial (if action.ignores info.number then
              Engine.deliverSignalsUpTo p n v tid events interrupted growths
            else if action.handler != Signal.SIG_DFL then
              match Engine.enterHandlerGrowing p w tid info.number action info events growths with
              | (.next next es,g) => Engine.deliverSignalsUpTo p n next tid es none g
              | (r,_) => r
            else if v.external.unkillable t.process && !Signal.unblockable info.number then
              Engine.deliverSignalsUpTo p n v tid events interrupted growths
            else match Signal.defaultAction info.number with
              | .terminate core => killStep v t.process (.killed info.number core) events false
              | .ignore | .stop => .gap (.feature "a stop signal's default action"))
          by_cases ignored : action.ignores info.number = true
          · rw [ite_eq_left ignored]; exact ih _ _ _ _ hv
          rw [ite_eq_right ignored]
          by_cases user : (action.handler != Signal.SIG_DFL) = true
          · rw [ite_eq_left user]
            have handled := handler_post hw fp kill tid info.number action info events growths
            cases h : Engine.enterHandlerGrowing p w tid info.number action info events growths with
            | mk res g =>
              rw [h] at handled
              cases res <;> first | trivial | exact ih _ _ _ _ handled
          · rw [ite_eq_right user]
            split
            · exact ih _ _ _ _ hv
            · cases Signal.defaultAction info.number <;> first | trivial | exact kill _ _ _ _ _ hv

private theorem return_post {initial tid r} (safe : ViewPost initial r) :
    ViewPost initial (Rseq.onUserReturn tid r) := by
  cases r <;> try trivial
  rename_i s es
  simp only [Rseq.onUserReturn]
  cases h : Rseq.refreshIfNotified s.external tid with
  | error stop => cases stop <;> trivial
  | ok k =>
    unfold Rseq.refreshIfNotified at h
    split at h
    · exact (signalView_refresh h).trans safe
    · cases h; exact safe

theorem signals_view {s initial p} (safe : SignalViewAt initial s.external)
    (fp : SavedFpView p) (kill : FatalView initial) (tid events interrupted g) :
    ViewPost initial (Engine.deliverSignals p s tid events interrupted g) := by
  unfold Engine.deliverSignals
  apply return_post
  cases ht : s.external.task? tid with
  | none => exact finish_post safe _ _
  | some t =>
    dsimp only
    split
    · exact signal_fuel fp kill _ _ _ _ _ _ safe
    · exact finish_post safe _ _

theorem trapped_view {s : KernelState} {initial p tid}
    (safe : SignalViewAt initial s.external)
    (fp : SavedFpView p) (kill : FatalView initial)
    (ref : KernelData.TaskAt s.external tid) (trap : Trap) (failing : List Nat) :
    ViewPost initial (Engine.trapped p s ref trap failing) := by
  unfold Engine.trapped
  simp only [Id.run]
  cases hp : s.external.process? ref.task.process with
  | none => trivial
  | some proc =>
    dsimp only
    split <;> try trivial
    split <;> try trivial
    rename_i sig eq
    cases h : Engine.forcedHandler proc ref.task sig with
    | none => exact kill _ _ _ _ _ safe
    | some action =>
      dsimp only
      cases hi : Signal.trapInfo s ref.task trap sig with
      | none => trivial
      | some pair =>
        obtain ⟨info,fault⟩ := pair
        let v : KernelState := {s with external := s.external.modifyTask tid (fun t => {t with signalFault := fault})}
        have hv : SignalViewAt initial v.external := keep_modify safe tid _ (fun _ => rfl)
        have post := handler_post hv fp kill tid sig action info [Event.trap tid trap] {failing}
        dsimp only
        cases hh : Engine.enterHandlerGrowing p v tid sig action info [Event.trap tid trap] {failing} with
        | mk result g =>
          rw [hh] at post
          cases result <;> first | trivial | exact signals_view post fp kill _ _ _ _

theorem fatal_view_of_init {k : KernelData} (process : Pid1ProcessFacts k) : FatalView k := by
  intro s pid status events forced kept
  obtain ⟨task,found,group,_⟩ := process.task
  have identity : (s.external.task? pid1).map Task.process = some ProcessId.namespaceInit := by
    have preserved := congrArg (fun x => x.2.2) kept
    change (s.external.task? pid1).map Task.process = (k.task? pid1).map Task.process at preserved
    rw [preserved,found,Option.map_some,group]
  have root := (congrArg (fun x => x.2.1) kept).trans process.rootNamespace
  cases ran : killStep s pid status events forced with
  | next u es => exact (fatal_delivery_view root (Option.map_eq_some_iff.mp identity) ran).trans kept
  | _ => trivial

end ProvableZdr.Gate.Proof.Timerfd

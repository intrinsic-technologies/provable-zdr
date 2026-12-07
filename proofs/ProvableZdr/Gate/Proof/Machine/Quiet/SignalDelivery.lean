import ProvableZdr.Gate.Proof.Machine.Quiet.SignalFrame
import ProvableZdr.Gate.Proof.Files.Return

namespace ProvableZdr.Gate.Proof.Quiet.Signals
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Signal delivery updates tasks, signal masks and process dispositions between user-memory stores. -/
class SignalControl (I : KernelData → Prop) : Prop extends SignalMemory I where
  modify {k : KernelData} (tid : Tid) (f : Task → Task) : I k → I (k.modifyTask tid f)
  set {k : KernelData} {tid t} : k.task? tid = some t → ∀ v, I k → I (k.setTask tid v)
  process {k : KernelData} (pid : ProcessId) (f : LinuxUser.Process → LinuxUser.Process) :
    I k → I (k.modifyProcess pid f)
  mask {k : KernelData} (tid mask) : I k → I (k.setSignalMask tid mask)

variable {I : KernelData → Prop} [SignalControl I]

theorem keep_refresh {k u : KernelData} {tid} (ok : Rseq.refresh k tid = .ok u) : I k → I u :=
  Files.refresh_relation (fun a b => I a → I b) (fun _ h => h) (fun before after => after ∘ before)
    (fun ok => SignalMemory.copy ok) (fun _ _ => SignalControl.modify _ _) (fun _ _ => SignalControl.modify _ _) ok

def ViewPost (I : KernelData → Prop) : Step.Result → Prop
  | .next s _ => I s.external
  | _ => True

local macro "killStep" : term => do
  let fn := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Engine `LinuxUser.Engine.killProcessStep)
  `(@$fn:ident)

local macro "finishSignals" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Engine `LinuxUser.Engine.finishSignalDelivery))

private theorem reset_view {k} (old : I k) (tid sig act) :
    I (Signal.Frame.resetOneShot k tid sig act) := by
  unfold Signal.Frame.resetOneShot
  repeat first | exact old | exact SignalControl.process _ _ old | split

private theorem delivered_view {k} (old : I k) (tid sig act) :
    I (Signal.Frame.delivered k tid sig act) := by
  unfold Signal.Frame.delivered
  apply reset_view
  apply SignalControl.modify
  split <;> first | exact old | exact SignalControl.mask _ _ old

private def WritePost (I : KernelData → Prop) :
    Except (KernelData × Signal.Frame.Growths) (Step.Result × Signal.Frame.Growths) → Prop
  | .error (k, _) => I k
  | .ok (.next s _, _) => I s.external
  | _ => True

private theorem write_frame {p} {s : KernelState}
    (safe : I s.external)
    (fp : SavedFp I p) (tid signal act info events growths) :
    WritePost I (Engine.writeFrame p s tid signal act info events growths) := by
  unfold Engine.writeFrame
  split
  · trivial
  cases rr : Rseq.refresh s.external tid with
  | error stop => cases stop <;> trivial
  | ok k =>
    dsimp only
    have excl := keep_refresh rr safe
    let v : KernelState := {s with external := k}
    have keep := signalFrame (s := v) (act := act) (info := info) (g := growths)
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
      exact SignalControl.modify _ _ (delivered_view keep tid signal act)

/-- A successful fatal transition preserves the observation. -/
def FatalView (I : KernelData → Prop) : Prop :=
  ∀ (s : KernelState) pid status events forced, I s.external →
    ViewPost I (killStep s pid status events forced)

private theorem force_view {k} (old : I k) (tid fatal) :
    I (Engine.forceSigsegv k tid fatal) := by
  unfold Engine.forceSigsegv
  split
  · exact old
  · dsimp only
    split
    · exact old
    · apply SignalControl.modify
      apply SignalControl.process
      unfold KernelData.clearUnkillable
      split <;> first | exact old | exact SignalControl.process _ _ old
theorem enterHandlerGrowing {s : KernelState} {p} (safe : I s.external)
    (fp : SavedFp I p) (kill : FatalView I) (tid signal action info events growths) :
    ViewPost I (Engine.enterHandlerGrowing p s tid signal action info events growths).1 := by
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
    have keep : I v := force_view (reset_view first _ _ _) _ _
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
        · exact SignalControl.set ht _ keep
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

omit [SignalControl I] in
private theorem finish_post {s : KernelState} (safe : I s.external) (events interrupted) :
    ViewPost I (finishSignals s events interrupted) := by
  cases interrupted with
  | none => exact safe
  | some pair => obtain ⟨n,code⟩ := pair; exact safe

private theorem signal_fuel {p} (fp : SavedFp I p) (kill : FatalView I)
    (fuel : Nat) (s : KernelState) (tid events interrupted growths) (safe : I s.external) :
    ViewPost I (Engine.deliverSignalsUpTo p fuel s tid events interrupted growths) := by
  let clean (k : KernelData) := if (k.task? tid).any (·.sharedSignalWake) then
    k.modifyTask tid (fun t => {t with sharedSignalWake := false}) else k
  have finished (v : KernelState) (es intr) (hv : I v.external) :
      ViewPost I (finishSignals {v with external := clean v.external} es intr) := by
    apply finish_post
    unfold clean
    split
    · exact SignalControl.modify _ _ hv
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
          have hv : I v.external := by
            apply SignalControl.modify
            unfold kern
            split
            · exact SignalControl.set ht _ safe
            · exact SignalControl.process _ _ safe
          let action := proc.action info.number
          let w := match interrupted with
            | none => v
            | some (num,code) => Engine.settleInterrupted v num code (some action)
          have hw : I w.external := by unfold w; split <;> exact hv
          dsimp only
          change ViewPost I (if action.ignores info.number then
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
            have handled := enterHandlerGrowing hw fp kill tid info.number action info events growths
            cases h : Engine.enterHandlerGrowing p w tid info.number action info events growths with
            | mk res g =>
              rw [h] at handled
              cases res <;> first | trivial | exact ih _ _ _ _ handled
          · rw [ite_eq_right user]
            split
            · exact ih _ _ _ _ hv
            · cases Signal.defaultAction info.number <;> first | trivial | exact kill _ _ _ _ _ hv

private theorem return_post {tid r} (safe : ViewPost I r) :
    ViewPost I (Rseq.onUserReturn tid r) := by
  cases r <;> try trivial
  rename_i s es
  simp only [Rseq.onUserReturn]
  cases h : Rseq.refreshIfNotified s.external tid with
  | error stop => cases stop <;> trivial
  | ok k =>
    unfold Rseq.refreshIfNotified at h
    split at h
    · exact keep_refresh h safe
    · cases h; exact safe

theorem deliverSignals {s : KernelState} {p} (safe : I s.external)
    (fp : SavedFp I p) (kill : FatalView I) (tid events interrupted g) :
    ViewPost I (Engine.deliverSignals p s tid events interrupted g) := by
  unfold Engine.deliverSignals
  apply return_post
  cases ht : s.external.task? tid with
  | none => exact finish_post safe _ _
  | some t =>
    dsimp only
    split
    · exact signal_fuel fp kill _ _ _ _ _ _ safe
    · exact finish_post safe _ _

theorem trapped {s : KernelState} {p tid}
    (safe : I s.external)
    (fp : SavedFp I p) (kill : FatalView I)
    (ref : KernelData.TaskAt s.external tid) (trap : Trap) (failing : List Nat) :
    ViewPost I (Engine.trapped p s ref trap failing) := by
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
        have hv : I v.external := SignalControl.modify _ _ safe
        have post := enterHandlerGrowing hv fp kill tid sig action info [Event.trap tid trap] {failing}
        dsimp only
        cases hh : Engine.enterHandlerGrowing p v tid sig action info [Event.trap tid trap] {failing} with
        | mk result g =>
          rw [hh] at post
          cases result <;> first | trivial | exact deliverSignals post fp kill _ _ _ _

end ProvableZdr.Gate.Proof.Quiet.Signals

import ProvableZdr.Gate.Proof.Invariant.TimerSignalView
import LinuxUser.Signal.Frame

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs Signal.Frame

abbrev SignalViewAt (initial k : KernelData) := signalView k = signalView initial

/-- Local frame of the platform FXSAVE used by signal entry. -/
def SavedFpView (p : Machine.Platform) : Prop :=
  ∀ {s u : KernelState} {address}, Signal.Frame.saveFpArea p s address = .ok u →
    signalView u.external = signalView s.external

local macro "frameBody" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Signal.Frame `LinuxUser.Signal.Frame.deliverFrame))

private theorem grow_view {i k} (safe : SignalViewAt i k) (t : Task) (a n : Nat) (g : Growths) :
    SignalViewAt i (growFor k t a n g).1 := by
  unfold growFor
  split <;> try exact safe
  split <;> try exact safe
  unfold StackGrowth.grow
  split <;> exact safe
private theorem clear_view {i k} (safe : SignalViewAt i k) (t : Task) (a n : Nat) :
    SignalViewAt i (clearedPrefix k t a n) := by
  unfold clearedPrefix
  split
  · exact safe
  · rename_i sp _
    dsimp only
    cases h : k.copyToUser a (List.replicate (sp.accessiblePrefix k.backing .write a n) 0) with
    | none => exact safe
    | some _ => exact (signalView_copy h).trans safe
private def field_result (i : KernelData) :
    Except Unwritten (KernelData × Growths) → Prop
  | .ok (v, _) | .error (.failed v _) => SignalViewAt i v
  | .error (.gap _) => True

private theorem write_fields {k i} (old : SignalViewAt i k)
    (t : Task) (a : Nat) (fields : List Field) (g : Growths) :
    field_result i (Signal.Frame.writeGrowing k t a fields g) := by
  induction fields generalizing k g with
  | nil => exact old
  | cons field rest ih =>
    simp only [Signal.Frame.writeGrowing, List.foldlM_cons]
    generalize eq : growFor k t (a + field.offset) field.size g = pair
    obtain ⟨v, gv⟩ := pair
    have safe := grow_view old t (a + field.offset) field.size g
    rw [eq] at safe
    dsimp only at safe ⊢
    cases got : v.copyToUser (a + field.offset) (littleEndianBytes field.value field.size) with
    | some u =>
      exact ih ((signalView_copy got).trans safe) gv
    | none =>
      change field_result i (.error (writeFault v t (a + field.offset) field.size v gv))
      unfold writeFault
      split <;> first | trivial | exact safe
private theorem field_ok {k i t base fields g u g'}
    (safe : SignalViewAt i k)
    (ok : Signal.Frame.writeGrowing k t base fields g = .ok (u,g')) :
    SignalViewAt i u := by
  have keep := write_fields safe t base fields g
  rw [ok] at keep
  exact keep

def FrameView (i : KernelData) : Except Unwritten (KernelState × Growths) → Prop
  | .ok (s,_) => SignalViewAt i s.external
  | .error (.failed k _) => SignalViewAt i k
  | .error (.gap _) => True

private theorem field_failed {i k t base fields g e} (safe : SignalViewAt i k)
    (failed : Signal.Frame.writeGrowing k t base fields g = .error e) :
    FrameView i (.error e) := by
  have post := write_fields safe t base fields g
  rw [failed] at post
  cases e <;> exact post

set_option maxHeartbeats 3000000 in
private theorem deliver_frame_view {s : KernelState} {p act info g i out}
    (safe : SignalViewAt i s.external)
    (fp : SavedFpView p)
    (ok : frameBody p s act info g = out) :
    FrameView i out := by
  let ctx := Machine.ThreadContext.capture s
  change frameBody p s act info g = _ at ok
  conv at ok => lhs; whnf
  cases c : checkContext ctx with
  | error err => simp [ctx] at c; simp [c, Except.mapError] at ok; subst out; trivial
  | ok ignored =>
    change checkContext (Machine.ThreadContext.capture s) = _ at c
    simp only [c, Except.mapError, bind, Except.bind] at ok
    cases ht : s.external.currentTask? with
    | none => simp [ht, throw] at ok; subst out; trivial
    | some t =>
      simp only [ht] at ok
      generalize placement : place act t.signalStack ((Machine.ThreadContext.capture s).get .rsp) = loc at ok
      cases loc with
      | mk fpAddr base overflow =>
        simp (config := {maxSteps := 200000}) only at ok
        by_cases rest : (act.flags &&& Signal.SA_RESTORER == 0) = true
        · rw [if_pos rest] at ok; cases ok; exact safe
        rw [if_neg rest] at ok
        by_cases ov : (overflow || !AddressSpace.isUserRange fpAddr fpSize) = true
        · rw [if_pos ov] at ok; cases ok; exact safe
        rw [if_neg ov] at ok
        generalize grew : growFor s.external t fpAddr fpSize g = pair at ok
        obtain ⟨grown,gg⟩ := pair
        have gsafe := grow_view safe t fpAddr fpSize g
        rw [grew] at gsafe
        have csafe := (signalView_cow grown t.space fpAddr fpSize).trans gsafe
        let copied := grown.copyFilePages t.space fpAddr fpSize
        cases sf : Signal.Frame.saveFpArea p {s with external := copied} (BitVec.ofNat 64 fpAddr) with
        | error why =>
          change Signal.Frame.saveFpArea p {s with external := grown.copyFilePages t.space fpAddr fpSize} _ = _ at sf
          cases why with
          | unsupported => simp [sf, throw] at ok; subst out; trivial
          | fault =>
            simp only [sf, throw, MonadExceptOf.throw, Except.bind] at ok
            change .error (writeFault copied t fpAddr fpSize (Signal.Frame.clearedPrefix copied t fpAddr fpSize) gg) = out at ok
            cases ok
            unfold writeFault
            split
            · trivial
            · exact clear_view csafe _ _ _
        | ok saved =>
          have ssafe := (fp (s := {s with external := copied}) sf).trans csafe
          change Signal.Frame.saveFpArea p {s with external := grown.copyFilePages t.space fpAddr fpSize} _ = _ at sf
          simp only [sf, pure, Except.pure] at ok
          cases first : Signal.Frame.writeGrowing saved.external t fpAddr fpTrailerFields gg with
          | error e =>
            simp only [first] at ok; cases ok
            exact field_failed ssafe first
          | ok pair =>
            obtain ⟨k1,g1⟩ := pair
            have safe1 := field_ok ssafe first
            simp only [first] at ok
            split at ok
            · cases ok; exact safe1
            cases second : Signal.Frame.writeGrowing k1 t base (contextFields act t ctx fpAddr) g1 with
            | error e =>
              have keep := field_failed safe1 second
              simp only [ctx] at second
              simp only [second] at ok; cases ok; exact keep
            | ok pair =>
              obtain ⟨k2,g2⟩ := pair
              have safe2 := field_ok safe1 second
              simp only [ctx] at second
              simp only [second] at ok
              split at ok
              · cases third : Signal.Frame.writeGrowing k2 t (base + infoOffset) (infoFields info) g2 with
                | error e =>
                  simp only [third] at ok; cases ok; exact field_failed safe2 third
                | ok pair =>
                  obtain ⟨k3,g3⟩ := pair
                  have safe3 := field_ok safe2 third
                  simp only [third] at ok
                  cases ok
                  exact safe3
              · cases ok
                exact safe2
/-- Kernel data on a successful or partially written signal frame keeps its
open descriptions, the init task identity, and the PID namespace. -/
theorem signal_frame_view {s : KernelState} {p act info g i}
    (safe : SignalViewAt i s.external)
    (fp : SavedFpView p) : FrameView i (Signal.Frame.deliver p s act info g) := by
  unfold Signal.Frame.deliver
  cases h : frameBody p s act info g with
  | error e =>
    have keep := deliver_frame_view safe fp h
    cases e <;> dsimp only <;> first | trivial | (split <;> first | exact keep | trivial)
  | ok pair =>
    obtain ⟨u,gu⟩ := pair
    have keep := deliver_frame_view safe fp h
    dsimp only
    split <;> first | exact keep | trivial

end ProvableZdr.Gate.Proof.Timerfd

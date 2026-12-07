import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReaderPlace
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLogged

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng.ScratchDepth.Interior Img CheckpointNative

abbrev RouteLocality := ∀ {t root s}, ThreadAt instrs root t s → readerRegion.block t.fn t.label = true →
  frontier t.fn t.label = false → ExpiryLocal code t.cursor.body

variable {α : Type} {l : Launch} {obs : KernelState → Decision → List α}
  {Q : List α → Thread KernelData → Prop} {acc : List α} {outer : List (Frame KernelData)}

def AtFrontier (l : Launch) (x : State image) : Prop :=
  ∃ t, Running x l.tid t ∧ frontier t.fn t.label = true

def Endpoint (l : Launch) (Q : List α → Thread KernelData → Prop) (acc : List α) (x : State image) : Prop :=
  ∃ actual, Running x l.tid actual ∧ (frontier actual.fn actual.label = true ∨
    ∃ source, Q acc source ∧ Shifted source actual)

def Motion (l : Launch) (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (outer : List (Frame KernelData)) (acc : List α) (x : State image) (d : Decision) : Prop :=
  Engine.step P x.machine d = .reject ∨ ∃ y, (linuxUserVM image instrs.knows).step x d = .next y [] ∧
    Logged l.tid obs Q (observeTurn obs acc x.machine d) y ∧ Place l.tid outer y

/-- Replay the actual decision with the current native suffix. Either the
    current user thread is an endpoint, or all decisions have a classified result. -/
theorem decision {x} (locality : RouteLocality)
    (clean : ∀ {a t}, Q a t → ¬ Marked (sizeOf outer) t.stack)
    (F : CallerFrame l instrs (Here carry l .weights)) (held : F.holds x)
    (cur : Logged l.tid obs Q acc x) (place : Place l.tid outer x) :
    Endpoint l Q acc x ∨ (¬ AtFrontier l x ∧ ∀ d, NoOutsidePipeActions d → Motion l obs Q outer acc x d) := by
  by_cases cut : AtFrontier l x
  · obtain ⟨t,run,onCut⟩ := cut
    exact .inl ⟨t,run,.inl onCut⟩
  have environment (d) (ext : External d) : Motion l obs Q outer acc x d := by
    rcases F.quiet held ext with reject|⟨file,a,y,rfl,go,_⟩
    · exact .inl reject
    · exact .inr ⟨y,go,cur.trigger go,place.trigger cur.agrees go⟩
  cases cur with
  | @user source actual n ag run only shift tail =>
    have here := Logged.user ag run only shift tail
    have inside := place.running run
    have moving : frontier _ _ = false := Bool.eq_false_iff.mpr (fun e => cut ⟨_,run,e⟩)
    have rel := running_relation ag run
    have block := inside.block
    have orig := shift.boundary rel.boundary
    have loc : ExpiryLocal code source.cursor.body := by
      obtain ⟨_,_,rfl⟩ := shift
      exact locality orig block moving
    cases tail with
    | stop done_ => exact .inl ⟨_,run,.inr ⟨_,done_,shift⟩⟩
    | step inst rest =>
      refine .inr ⟨cut,?_⟩
      intro d passive
      by_cases ext : External d
      · exact environment d ext
      obtain ⟨_,next,shift'⟩ := shift.next loc inst
      rcases ag.lone_running instrs run only next d with rejected|⟨rfl,sched⟩|⟨i,y,rfl,go,run',ag',one,_⟩|
        ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
      · exact .inl (step_reject.mp rejected)
      · exact .inr ⟨_,sched,here,place⟩
      · exact .inr ⟨y,go,.user ag' run' one shift' rest,.user run' (readerGraph.next inside rel.boundary moving next)⟩
      all_goals first | exact (ext trivial).elim | exact False.elim passive
    | @call _ _ _ args k f fn site cont stack pred keep inst sys ready every rest =>
      refine .inr ⟨cut,?_⟩
      intro d passive
      by_cases ext : External d
      · exact environment d ext
      have next := shift.syscall orig inst sys
      rcases ag.lone_call instrs run only next sys d with rejected|⟨rfl,sched⟩|
        ⟨i,y,rfl,go,ag',one,phase,regs,pending,num,live⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
      · exact .inl (step_reject.mp rejected)
      · exact .inr ⟨_,sched,here,place⟩
      · have call : CallAt instrs.lifting l.tid args fn f site cont stack pred y regs x.machine.external :=
          ⟨ag',pending,num,live,one,rel.store ▸ shift.ready keep ready,phase⟩
        obtain ⟨issue,resume,frames⟩ := readerGraph.park inside rel.boundary moving next
        exact .inr ⟨y,go,.pending keep call every rest,.pending pending.position issue resume frames⟩
      all_goals first | exact (ext trivial).elim | exact False.elim passive
  | pending keeps call every rest =>
    refine .inr ⟨cut,?_⟩
    intro d passive
    by_cases ext : External d
    · exact environment d ext
    have here := Logged.pending keeps call every rest
    rcases call.pending.any call.agrees d with rejected|⟨rfl,sched⟩|⟨a,rfl⟩|
      ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
    · exact .inl (step_reject.mp rejected)
    · exact .inr ⟨_,sched,here,place⟩
    · rcases (every _ _ _ call).every a with rejected|⟨y,u,go,run,one,_⟩
      · exact .inl (step_reject.mp rejected)
      have more := rest _ _ _ a y u call go run
      exact .inr ⟨y,go,.user (call.agrees.reply go) run one (.start _) more,place.reply call go run one more clean⟩
    all_goals first | exact (ext trivial).elim | exact False.elim passive

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice

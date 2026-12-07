import ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites.Entry
import ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites.Game
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve

namespace ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointEntryStages Mallocng.ScratchDepth.Interior

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem readerChecked : CheckpointNoHeapObserve.Checked ⟨Fn.read_checkpoint.fn,place_read_checkpoint⟩ :=
  ⟨by check_decodes,by decide +kernel⟩

private def Point (l : Launch) (ds0 : List Decision) (v : Regs) (k : KernelData)
    (n : Nat) (x : State image) : Prop :=
  ∃ ds t m, AtPrefixVM l ds0 ds x t ∧ PrologueWalk n t (FopenThread v m) ∧ TimersExpired k m

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem walkGame {l ds0 v k b} (finish : ∀ {ds x m},
    AtPrefixVM l ds0 ds x (FopenThread v m) → TimersExpired k m → ReaderGame l b x)
    {n x} (point : Point l ds0 v k n x) : ReaderGame l (b+n) x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨ds,t,m,vm,walk,time⟩ := point
    cases walk
    exact finish vm time
  | succ n ih =>
    apply GameTurn.game (S := Point l ds0 v k (n+1)) _ point
    constructor
    · rintro x ⟨_,_,_,vm,_,_⟩
      obtain ⟨_,_,_,_,ag,run,_,_⟩ := vm
      exact StateFacts.of_running ag run
    · rintro x ⟨ds,t,m,vm,_,_⟩
      obtain ⟨_,_,_,_,_,_,_,facts⟩ := vm
      exact facts.1
    · rintro x ⟨ds,t,m,vm,_,_⟩
      obtain ⟨_,_,_,_,_,run,_,facts⟩ := vm
      exact PipeRow.ofUser facts.2.1 run.user
    · rintro x ⟨ds,t,m,vm,walk,_⟩
      obtain ⟨_,_,_,_,ag,run,_,_⟩ := vm
      cases walk with
      | next _ _ _ step _ =>
        obtain ⟨_,go,_⟩ := instrs.run_step step ag run {}
        exact advanceOfProductive (step_next go).1 rfl
    · rintro x ⟨ds,t,m,vm,_,_⟩
      obtain ⟨_,_,_,_,_,_,_,facts⟩ := vm
      exact facts.2.2.armedBound
    · rintro x ⟨ds,t,m,vm,walk,time⟩ d passive
      rcases vm with ⟨pref,ex,atX,noEntry,ag,run,only,facts⟩
      have vm : AtPrefixVM l ds0 ds x t := ⟨pref,ex,atX,noEntry,ag,run,only,facts⟩
      cases walk with
      | next fn loc writes step rest =>
        rcases ag.lone_running instrs run only step d with rej | ⟨rfl,sched⟩ |
          ⟨i,y,rfl,go,run',ag',only',same⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
        · exact .reject (step_reject.mp rej)
        · exact .schedule rfl sched
        · have obs := CheckpointNoHeapObserve.runObserved ag run (by rw [fn]; rfl) readerChecked i
          exact .run rfl go obs (by unfold armedCount armedTimers; rw [same.openFiles])
            (ih ⟨_,_,_,advancePrefix vm fn go ag' run' only' (runFacts ag run ag' run' facts writes step),rest,time⟩)
        · rcases ag.trigger_every f a with rej | ⟨opened,st,dl,tm,found,target,armed,go,_⟩
          · exact .reject (step_reject.mp rej)
          have full := PrologueWalk.next fn loc writes step rest
          have expired := full.expire f st dl tm
          have store := (running_relation ag run).store
          have files : m.openFiles = x.machine.external.openFiles := full.files.trans (congrArg _ store)
          rw [store] at expired
          exact .trigger rfl go ⟨_,_,_,advancePrefix vm fn go (ag.expired ..) (run.expired ..) only
            (CheckpointWalkStep.afterTrigger ag facts go),expired,time.appendExpiry tm (files ▸ found) target armed⟩
        · obtain ⟨_,_,hs,_,_⟩ := facts.2.2.staged
          exact .reject (engine_reap_noExternalZombie pid hs.zombies)
        · exact .reject (engine_network_absent id ev (facts.2.2.socketAbsent id))
        · exact passive.elim

theorem prologueEntry (rules : LocalRules) (l : Launch) (D : Nat)
    (next : Continues l fopenEntryAt (ReaderBudget.fopen l D))
    {ds H} (cut : CutState l .checkpoint ds H) (here : Here Concrete.carry l .checkpoint (atPrefix l ds))
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted) :
    ∃ x t, cutAt l ds x t ∧ ReaderGame l (ReaderBudget.row l D) x := by
  obtain ⟨x,t,n,vm,small,walk⟩ := startWalk cut here ex
  have game := walkGame (fun atVM time => next _ _ _ (atEntry rules cut here ex atVM time))
    (n := n) (x := x) ⟨ds,t,_,vm,walk,.refl _⟩
  obtain ⟨_,_,state,_,ag,run,only,_⟩ := vm
  exact ⟨x,t,⟨state.symm,ag,run,only⟩,game.weaken (Nat.add_le_add_left small _)⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites

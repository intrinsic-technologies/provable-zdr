import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Advance
import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Game
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve

namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86Proofs.CFG X86Proofs.Lift Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck
set_option maxRecDepth 18000
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointEntryStages Mallocng.ScratchDepth.Interior

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem readerChecked : CheckpointNoHeapObserve.Checked ⟨Fn.read_checkpoint.fn,place_read_checkpoint⟩ :=
  ⟨by check_decodes,by decide +kernel⟩

inductive CountedWalk : Nat → Thread KernelData → Thread KernelData → Prop where
  | done (t) : CountedWalk 0 t t
  | next {t u v n} (reader : t.fn = "read_checkpoint") (locality : ExpiryLocal image.code t.cursor.body)
      (writes : BodyKeeps t.cursor.body) (step : t.step image = .next u)
      (rest : CountedWalk n u v) : CountedWalk (n+1) t v

theorem CountedWalk.ofBlock {n t v} (steps : StepsN image n t v)
    (fn : t.fn = "read_checkpoint") (within : t.index + n ≤ (Fn.read_checkpoint.counts t.label).length)
    (body : ExpiryLocal image.code t.cursor.body) (writes : BodyKeeps t.cursor.body) :
    CountedWalk n t v := by
  induction steps with
  | zero => exact .done _
  | @succ k t u v step rest ih =>
    apply CountedWalk.next fn body writes step
    cases k with
    | zero => cases rest; exact .done _
    | succ k =>
      have found : image.func t.fn = some (Fn.read_checkpoint.ir place_read_checkpoint) := by rw [fn]; exact Llama2c.ReadCheckpoint.lookup
      have lt : t.index + 1 < ((Fn.read_checkpoint.ir place_read_checkpoint).counts t.label).length := by
        change _ < (Fn.read_checkpoint.counts t.label).length
        omega
      rw [Thread.step_inside found lt] at step
      split at step
      · rename_i cur adv
        cases step
        apply ih fn (by change t.index + 1 + (k+1) ≤ (Fn.read_checkpoint.counts t.label).length; omega)
          ((body.advance adv 0 {} ⟨.monotonic,0⟩ default).2.1)
        exact keepsAdvance writes adv
      · cases step
where
  keepsAdvance {n : Nat} {bd : Body KernelData n} (hb : BodyKeeps bd)
      {count scope m c} (go : bd.advance (dialect image.code) count scope m = some c) : BodyKeeps c.body := by
    induction count generalizing n m with
    | zero => cases go; exact hb
    | succ k ih =>
      cases bd with
      | terminate => cases go; trivial
      | letOp op operands tail =>
        simp only [Block.advance, dialect_eval] at go
        split at go
        · exact ih hb.2 go
        · cases go

theorem CountedWalk.expire {n t v} (h : CountedWalk n t v) (f st dl tm) :
    CountedWalk n (t.withStore (expiredKernel t.cursor.store f st dl tm))
      (v.withStore (expiredKernel v.cursor.store f st dl tm)) := by
  induction h with
  | done => exact .done _
  | next fn loc wr step _ ih => exact .next fn loc wr (stepExpiredOfLocal loc step ..) ih

theorem CountedWalk.files {n t v} (h : CountedWalk n t v) :
    v.cursor.store.openFiles = t.cursor.store.openFiles := by
  induction h with
  | done => rfl
  | next _ _ _ step _ ih => exact ih.trans (by rw [thread_step_store step])


theorem CountedWalk.trans {n m a b c} (p : CountedWalk n a b) (q : CountedWalk m b c) :
    CountedWalk (m+n) a c := by
  induction p with
  | done => exact q
  | next fn loc wr step _ ih => exact .next fn loc wr step (ih q)

abbrev BoundedWalk (b : Nat) (t u : Thread KernelData) := ∃ n, n ≤ b ∧ CountedWalk n t u

theorem BoundedWalk.trans {a b t u v} (h : BoundedWalk a t u) (k : BoundedWalk b u v) :
    BoundedWalk (a+b) t v := by
  obtain ⟨n,le,p⟩ := h; obtain ⟨m,le',q⟩ := k
  exact ⟨_,by omega,p.trans q⟩

theorem boundedBlock {b body v m u} (back : (Fn.read_checkpoint.ir place_read_checkpoint).blocks b = some body)
    (write : Llama2c.Main.BuildTokenizerSampler.BodyKeeps body) (positive : 0 < (Fn.read_checkpoint.counts b).length)
    (cap : (Fn.read_checkpoint.counts b).length ≤ 64)
    (step : (block b body v m []).blockStep image = .next u) : BoundedWalk 64 (block b body v m []) u := by
  refine ⟨_,?_,CountedWalk.ofBlock (StepsN.of_blockStep (F:=Fn.read_checkpoint.ir place_read_checkpoint) Llama2c.ReadCheckpoint.lookup step)
    rfl ?_ (CheckpointNative.Locality.read_checkpoint.blocks b _ back) write⟩
  · change max 1 ((Fn.read_checkpoint.counts b).length-0) ≤ 64; omega
  · change 0 + max 1 ((Fn.read_checkpoint.counts b).length-0) ≤ (Fn.read_checkpoint.counts b).length; omega

private def Point (l : Launch) (ds0 : List Decision) (mk : KernelData → Thread KernelData) (k : KernelData)
    (n : Nat) (x : State image) : Prop :=
  ∃ ds t m, AtPrefixVM l ds0 ds x t ∧ CountedWalk n t (mk m) ∧ TimersExpired k m

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem walkGame {l ds0 k b} (mk : KernelData → Thread KernelData)
    (storeMk : ∀ m, (mk m).cursor.store = m)
    (expireMk : ∀ m f st dl tm, (mk m).withStore (expiredKernel (mk m).cursor.store f st dl tm) = mk (expiredKernel m f st dl tm))
    (finish : ∀ {ds x m},
    AtPrefixVM l ds0 ds x (mk m) → TimersExpired k m → ReaderGame l b x)
    {n x} (point : Point l ds0 mk k n x) : ReaderGame l (b+n) x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨ds,t,m,vm,walk,time⟩ := point
    cases walk
    exact finish vm time
  | succ n ih =>
    apply GameTurn.game (S := Point l ds0 mk k (n+1)) _ point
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
          exact .ordinary (by intro h; exact h) go obs (by unfold armedCount armedTimers; rw [same.openFiles]; exact Nat.le_refl _)
            (ih ⟨_,_,_,advancePrefix vm fn go ag' run' only' (runFacts ag run ag' run' facts writes step),rest,time⟩)
        · rcases ag.trigger_every f a with rej | ⟨opened,st,dl,tm,found,target,armed,go,_⟩
          · exact .reject (step_reject.mp rej)
          have full := CountedWalk.next fn loc writes step rest
          have expired := full.expire f st dl tm
          have store := (running_relation ag run).store
          have files : m.openFiles = x.machine.external.openFiles := (congrArg KernelData.openFiles (storeMk m).symm).trans (full.files.trans (congrArg _ store))
          rw [expireMk,store] at expired
          exact .trigger rfl go ⟨_,_,_,advancePrefix vm fn go (ag.expired ..) (run.expired ..) only
            (CheckpointWalkStep.afterTrigger ag facts go),expired,time.appendExpiry tm (files ▸ found) target armed⟩
        · obtain ⟨_,_,hs,_,_⟩ := facts.2.2.staged
          exact .reject (engine_reap_noExternalZombie pid hs.zombies)
        · exact .reject (engine_network_absent id ev (facts.2.2.socketAbsent id))
        · exact passive.elim

theorem playWalk {l ds ds0 x t k kMid b budget} (mk : KernelData → Thread KernelData)
    (storeMk : ∀ m, (mk m).cursor.store = m)
    (expireMk : ∀ m f st dl tm, (mk m).withStore (expiredKernel (mk m).cursor.store f st dl tm) = mk (expiredKernel m f st dl tm))
    (finish : ∀ {ds x m}, AtPrefixVM l ds0 ds x (mk m) → TimersExpired k m → ReaderGame l b x)
    (vm : AtPrefixVM l ds0 ds x t) (walk : BoundedWalk budget t (mk kMid)) (time : TimersExpired k kMid) :
    ReaderGame l (b+budget) x := by
  obtain ⟨n,le,w⟩ := walk
  exact (walkGame mk storeMk expireMk finish (x:=x) (n:=n) ⟨ds,t,kMid,vm,w,time⟩).weaken (by omega)
end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites

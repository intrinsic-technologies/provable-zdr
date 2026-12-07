import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Walk
import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenEntry.Game
namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReopenEntry
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.Main Llama2c.Main.BuildTokenizerSampler Mallocng.ScratchDepth.Interior
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

open ConfigSites Llama2c.ReadCheckpoint.CheckpointEntryStages
private theorem kernelFactsBacking {l : Launch} {x y : KernelState}
    (before : KernelFacts l x)
    (store : y.external = { x.external with backing := y.external.backing })
    (nextPage : x.external.backing.nextPage ≤ y.external.backing.nextPage) :
    KernelFacts l y := by
  generalize y.external.backing = b at store nextPage
  cases y; dsimp only at store nextPage; subst store
  obtain ⟨t, p, hs, hge, hsig⟩ := before.staged
  exact ⟨⟨⟨before.noKvm.files, before.noKvm.vms⟩, before.noHandler, before.space, before.process,
     fun p hp => Nat.lt_of_lt_of_le (before.allocatedFiles p hp) nextPage,
     fun a p off loc => Nat.lt_of_lt_of_le (before.allocatedMappings a p off loc) nextPage,
     before.filesApart⟩,
    before.armedBound, before.timers, before.taskProcess, before.dataLimit,
    before.nofileLimit, before.fsContext, before.fileSystem, before.idsMapped,
    before.socketAbsent,
    ⟨t, p, ⟨hs.found, hs.group, hs.alone, hs.robust, hs.outsideInit, hs.children,
      hs.modeled, hs.external, hs.notifying, hs.zombies⟩, hge, hsig⟩,
    before.low, before.quiet⟩


/-- A counted reader ReadCheckpoint.block, with the certificates needed at every instruction. -/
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

theorem advancePrefix {l ds0 ds x t d y u} (atVM : AtPrefixVM l ds0 ds x t)
    (fn : t.fn = "read_checkpoint") (go : (linuxUserVM image instrs.knows).step x d = .next y [])
    (ag' : Agrees instrs.lifting y) (run' : Running y l.tid u) (only' : OnlyTask y.machine l.tid)
    (facts' : CheckpointWalkStep.Facts l y.machine) : AtPrefixVM l ds0 (ds ++ [d]) y u := by
  obtain ⟨pref,ex,atX,noEntry,ag,run,_,_⟩ := atVM
  have outside := (read_checkpoint_siteFacts ag run fn atX).2.1
  have nx := rowPrefixNext ex (atX.symm ▸ (step_next go).1)
  have no' : OrdinaryTravel.NoEntry l ds0 (ds ++ [d]) := by
    intro p lo hi lt
    have le : p.length ≤ ds.length := by simp at lt; omega
    have sub := List.prefix_of_prefix_length_le hi (List.prefix_append ds [d]) le
    rcases Nat.lt_or_eq_of_le le with short | eqn
    · exact noEntry p lo sub short
    · cases sub.eq_of_length_le (Nat.le_of_eq eqn.symm); exact outside
  exact ⟨pref.trans (List.prefix_append _ _),nx.1,nx.2,no',ag',run',only',facts'⟩

theorem runFacts {l : Launch} {x y : State image} {t u}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ag' : Agrees instrs.lifting y) (run' : Running y l.tid u)
    (facts : CheckpointWalkStep.Facts l x.machine) (writes : BodyKeeps t.cursor.body)
    (step : t.step image = .next u) : CheckpointWalkStep.Facts l y.machine := by
  have st := thread_step_store step
  have np := threadNextPage step
  have h₁ := (running_relation ag run).store
  have h₂ := (running_relation ag' run').store
  rw [h₁,h₂] at st np
  have files : BuildTokenizerSampler.Files t.cursor.store t.cursor.store :=
    ⟨h₁ ▸ facts.2.2.filesApart,rfl,fun _ _ _ _ => rfl⟩
  have kept := writes.next files step
  rw [h₁,h₂] at kept
  exact ⟨safeBacking facts.1 st kept.2.2,
    pipeFrameBacking facts.2.1 st,kernelFactsBacking facts.2.2 st (Nat.le_of_eq np.symm)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem readerChecked : CheckpointNoHeapObserve.Checked ⟨Fn.read_checkpoint.fn,place_read_checkpoint⟩ :=
  ⟨by check_decodes,by decide +kernel⟩

private def Point (l : Launch) (ds0 : List Decision) (mk : KernelData → Thread KernelData) (k : KernelData)
    (n : Nat) (x : State image) : Prop :=
  ∃ ds t m, AtPrefixVM l ds0 ds x t ∧ CountedWalk n t (mk m) ∧ TimersExpired k m

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem walkGame {l ds0 k b} (mk : KernelData → Thread KernelData)
    (storeMk : ∀ m, (mk m).cursor.store = m)
    (expireMk : ∀ m f st dl tm, (mk m).withStore (expiredKernel m f st dl tm) = mk (expiredKernel m f st dl tm)) (finish : ∀ {ds x m},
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
        · exact .schedule ⟨_,rfl⟩ sched
        · have obs := CheckpointNoHeapObserve.runObserved ag run (by rw [fn]; rfl) readerChecked i
          exact .progress (by simp [External]) rfl go obs (by unfold armedCount armedTimers; simp [same.openFiles])
            (ih ⟨_,_,_,advancePrefix vm fn go ag' run' only' (runFacts ag run ag' run' facts writes step),rest,time⟩)
        · rcases ag.trigger_every f a with rej | ⟨opened,st,dl,tm,found,target,armed,go,_⟩
          · exact .reject (step_reject.mp rej)
          have full := CountedWalk.next fn loc writes step rest
          have expired := full.expire f st dl tm
          have store := (running_relation ag run).store
          have files : m.openFiles = x.machine.external.openFiles := (congrArg KernelData.openFiles (storeMk m).symm).trans (full.files.trans (congrArg _ store))
          rw [store,storeMk,expireMk] at expired
          exact .trigger rfl go ⟨_,_,_,advancePrefix vm fn go (ag.expired ..) (run.expired ..) only
            (CheckpointWalkStep.afterTrigger ag facts go),expired,time.appendExpiry tm (files ▸ found) target armed⟩
        · obtain ⟨_,_,hs,_,_⟩ := facts.2.2.staged
          exact .reject (engine_reap_noExternalZombie pid hs.zombies)
        · exact .reject (engine_network_absent id ev (facts.2.2.socketAbsent id))
        · exact passive.elim

theorem blockWalk {b body v m u} (back : (Fn.read_checkpoint.ir place_read_checkpoint).blocks b = some body)
    (write : Llama2c.Main.BuildTokenizerSampler.BodyKeeps body)
    (positive : 0 < (Fn.read_checkpoint.counts b).length)
    (step : (block b body v m []).blockStep image = .next u) :
    CountedWalk (max 1 (Fn.read_checkpoint.counts b).length) (block b body v m []) u := by
  apply CountedWalk.ofBlock (StepsN.of_blockStep (F:=Fn.read_checkpoint.ir place_read_checkpoint) Llama2c.ReadCheckpoint.lookup step) rfl
  · change 0 + max 1 ((Fn.read_checkpoint.counts b).length-0) ≤ (Fn.read_checkpoint.counts b).length
    omega
  · exact CheckpointNative.Locality.read_checkpoint.blocks b _ back
  · exact write

theorem CountedWalk.trans {a b c n m} (h : CountedWalk n a b) (k : CountedWalk m b c) : CountedWalk (m+n) a c := by
  induction h with
  | done => exact k
  | next fn loc writes step rest ih => exact .next fn loc writes step (ih k)

end ProvableZdr.Llama2c.Parts.Checkpoint.ReopenEntry

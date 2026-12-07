import ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites.Walk
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointEntryStages
import ProvableZdr.Llama2c.MapWeights.EntryReady
import ProvableZdr.Llama2c.MapWeights.Entry
import ProvableZdr.Llama2c.CallLegs.LinkedReentry

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MmapEntry
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Img
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointEntryStages
open MmapSites Mallocng.ScratchDepth.Interior

private theorem firstStep {n} {u v : Thread KernelData} (steps : StepsN image n u v)
    (different : u.label ≠ v.label) : ∃ w, u.step image = .next w := by
  cases steps with
  | zero => exact (different rfl).elim
  | succ step _ => exact ⟨_,step⟩

open ProvableZdr.Llama2c.MapWeights in
private theorem mapperCount {l s d t es} (here : Here Concrete.carry l .weights s)
    (plain : ∀ f a, d ≠ .trigger f a) (next : Engine.step P s d = .next t es) :
    armedCount t.external ≤ armedCount s.external := by
  obtain ⟨ds,H,_,rfl,cut⟩ := here.2.1
  let p := (physicalPlan l (atPrefix l ds) H).withEndpointRanges
  have ready : Ready p := readyAtWeights cut here.1
  obtain ⟨u,placed,ag,run,only⟩ := enterCutNil here instrs
  have entered : Thread.enterFn image "memory_map_weights" p.outer.args p.outer.mem [] = some u := by
    rw [Thread.enterFn_of_func ProvableZdr.Llama2c.MapWeights.lookup]; exact placed
  cases Option.some.inj ((Prologue.enter p.outer []).symm.trans entered)
  obtain ⟨_,⟨_,_,path⟩,_⟩ := enterBody ready []
  obtain ⟨_,step⟩ := firstStep path (by change (0 : Nat) ≠ 1; decide)
  let x := launchThread image (atPrefix l ds) l.tid (some (ProvableZdr.Llama2c.MapWeights.block 0 (Fn.memory_map_weights.b0 π) p.outer.args p.outer.mem []))
  change Engine.step P x.machine d = _ at next
  change armedCount t.external ≤ armedCount x.machine.external
  rcases ag.lone_running instrs run only step d with rej | ⟨rfl,sched⟩ |
      ⟨_,_,rfl,go,_,_,_,same⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,e,rfl,_⟩ | ⟨_,rfl,_⟩
  · rw [step_reject.mp rej] at next; contradiction
  · rw [(step_next sched).1] at next; cases next; exact Nat.le_refl _
  · rw [(step_next go).1] at next; cases next
    unfold armedCount armedTimers; rw [same.openFiles]; exact Nat.le_refl _
  · exact (plain f a rfl).elim
  · obtain ⟨_,_,single,_,_⟩ := cut.kernel.staged
    change Engine.step P (atPrefix l ds) (.reapExternal pid) = _ at next
    rw [engine_reap_noExternalZombie pid single.zombies] at next; contradiction
  · change Engine.step P (atPrefix l ds) (.network id e) = _ at next
    rw [engine_network_absent id e (cut.kernel.socketAbsent id)] at next; contradiction
  · exact (engine_externalPipeEnd_ne_next next).elim

private def Endpoint (l : Launch) (q : List Decision) (last : Thread KernelData) (k : KernelData)
    (z : State image) : Prop :=
  ∃ ds m, AtPrefixVM l q ds z (last.withStore m) ∧ TimersExpired k m

theorem weightsGame {l q} {last : Thread KernelData} {k : KernelData}
    (finish : ∀ {ds z m}, AtPrefixVM l q ds z (last.withStore m) → TimersExpired k m →
      Here Concrete.carry l .weights z.machine ∧ weights l ds)
    {ds x m} (vm : AtPrefixVM l q ds x (last.withStore m)) (time : TimersExpired k m) :
    ReaderGame l 0 x := by
  let S := Endpoint l q last k
  have hit {z} (h : S z) : Here Concrete.carry l .weights z.machine := by
    obtain ⟨_,_,v,t⟩ := h; exact (finish v t).1
  have expire {z} (h : S z) (f a) :
      Engine.step P z.machine (.trigger f a) = .reject ∨
      ∃ y, (linuxUserVM image instrs.knows).step z (.trigger f a) = .next y [] ∧ S y := by
    obtain ⟨ds,m,v,t⟩ := h
    have here := (finish v t).1
    obtain ⟨pref,ex,atZ,no,ag,run,only,facts⟩ := v
    have store : m = z.machine.external := (running_relation ag run).store
    subst m
    rcases ag.trigger_every f a with reject | ⟨_,st,dl,tm,found,target,armed,go,_⟩
    · exact .inl (step_reject.mp reject)
    have nx := rowPrefixNext ex (atZ.symm ▸ (step_next go).1)
    refine .inr ⟨_,go,ds++[.trigger f a],_,⟨pref.trans (List.prefix_append _ _),nx.1,nx.2,?_,ag.expired ..,
      run.expired ..,only,CheckpointWalkStep.afterTrigger ag facts go⟩,t.appendExpiry tm found target armed⟩
    intro p lo hi lt
    have le : p.length ≤ ds.length := by simp at lt; omega
    have sub := List.prefix_of_prefix_length_le hi (List.prefix_append ds [.trigger f a]) le
    rcases Nat.lt_or_eq_of_le le with short | eqn
    · exact no p lo sub short
    cases sub.eq_of_length_le (Nat.le_of_eq eqn.symm)
    rintro ⟨pc,n,atPc,req⟩
    have eqPC := (atZ ▸ atPc.rip).symm.trans here.1.1.rip
    rw [eqPC] at req
    contradiction
  let inv : ExpiryInvariant l (Here Concrete.carry l .weights) := {
    live := fun s _ => ∃ z : State image, z.machine = s ∧ S z
    facts := fun ⟨_,eq,h⟩ before => (before (eq ▸ hit h)).elim
    turn := fun ⟨_,eq,h⟩ => .inl (eq ▸ hit h)
    count := by
      rintro _ _ d t es ⟨z,rfl,h⟩ plain go
      exact mapperCount (hit h) plain go
    expiry := by
      rintro _ _ f a _ ⟨z,rfl,h⟩ next
      rcases expire h f a with rej | ⟨y,go,h'⟩
      · rw [rej] at next; contradiction
      have eqn := (step_next go).1.symm.trans next
      exact ⟨y,by injection eqn,h'⟩ }
  let F : CallerFrame l instrs (Here Concrete.carry l .weights) := {
    holds := S
    safe := by
      rintro _ ⟨_,_,v,_⟩
      obtain ⟨_,_,_,_,_,_,_,safe,_⟩ := v
      exact safe
    keepWithPipe := fun h before => (before (hit h)).elim
    pipes := fun h before => (before (hit h)).elim
    observeOther := fun h before => (before (hit h)).elim
    reads := fun h before => (before (hit h)).elim
    calls := fun h before => (before (hit h)).elim
    expiryBudget := armedCount l.initial.external
    quiet := by
      intro z d h ext
      obtain ⟨ds,m,v,t⟩ := h
      have facts := v
      obtain ⟨_,_,_,_,_,_,_,_,_,ker⟩ := facts
      cases d with
      | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid ker.staged.choose_spec.choose_spec.1.zombies)
      | network id e => exact .inl (engine_network_absent id e (ker.socketAbsent id))
      | trigger f a =>
        rcases expire ⟨ds,m,v,t⟩ f a with rej | ⟨y,go,h'⟩
        · exact .inl rej
        have copy := h'
        obtain ⟨_,_,vm',_⟩ := copy
        obtain ⟨_,_,_,_,_,_,_,_,_,ker'⟩ := vm'
        exact .inr ⟨f,a,y,rfl,go,inv,0,⟨y,rfl,h'⟩,by simpa using ker'.armedBound⟩
      | _ => contradiction }
  have h : S x := ⟨ds,m,vm,time⟩
  exact ⟨⟨F,h,by simp [F]⟩,.finish (hit h),inv,0,⟨x,rfl,h⟩,Nat.le_refl _⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.MmapEntry

import ProvableZdr.Llama2c.Main.Cleanup.ReleaseSpan
import ProvableZdr.Llama2c.Main.Cleanup.TransformerBlockWalk
import ProvableZdr.Llama2c.Main.BuildTransformer.Prefix

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs ProvableZdr.Llama2c.Free Mallocng.ScratchDepth.Interior

private theorem BlockWalk.files {k n u v} (walk : BlockWalk k n u v) :
    v.cursor.store.openFiles=u.cursor.store.openFiles := by
  induction walk with
  | endAt => rfl
  | @more u v w n _ _ _ step _ ih =>
    exact ih.trans (by rw [thread_step_store step])

/-- An exact physical prefix through the current destructor block. The
    instruction that performs its terminal jump still belongs to this prefix. -/
structure BlockPrefix (l : Launch) (start now : List Decision) (x : State Img.image) : Prop where
  history : ∃ turns, now=start++turns ∧ OutsidePrefix l start turns
  state : atPrefix l now=x.machine
  memory : Calls.AllocatorReplies.PhysicalFacts l x.machine
  sockets : ∀ id, x.machine.external.socket? id=none
  zombies : NoExternalZombie x.machine.external
  armed : armedCount x.machine.external≤armedCount l.initial.external

theorem BlockPrefix.append {l start now x d y} (h : BlockPrefix l start now x)
    (away : publicRequest x.machine x.machine.RIP=none)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y [])
    (physical : Calls.AllocatorReplies.PhysicalFacts l y.machine)
    (sockets : ∀ id, y.machine.external.socket? id=none) (zombies : NoExternalZombie y.machine.external)
    (count : armedCount y.machine.external≤armedCount x.machine.external) : BlockPrefix l start (now++[d]) y := by
  obtain ⟨ds,eqn,hist⟩ := h.history
  have state := eqn ▸ h.state
  obtain ⟨next,at_⟩ := hist.next (state.symm ▸ (step_next go).1) (state.symm ▸ away)
  exact ⟨⟨ds++[d],by rw [eqn,List.append_assoc],next⟩,by rwa [eqn,List.append_assoc],physical,sockets,zombies,Nat.le_trans count h.armed⟩

private abbrev Active (l : Launch) (k : Owner) (from_ : List Decision) (target : Thread KernelData)
    (now : List Decision) (x : State Img.image) (n : Nat) :=
  BlockPrefix l from_ now x ∧ ∃ u m, Agrees Img.instrs.lifting x ∧ Running x l.tid u ∧ OnlyTask x.machine l.tid ∧
    TimersExpired target.cursor.store m ∧ 0<n ∧ BlockWalk k n u (target.withStore m)

private theorem activeRun {l k start target p x n} (h : Active l k start target p x n) :
    ∃ u v, Agrees Img.instrs.lifting x ∧ Running x l.tid u ∧ OnlyTask x.machine l.tid ∧
      u.fn=k.symbol ∧ u.step Img.image=.next v := by
  obtain ⟨_,u,m,ag,run,alone,_,pos,walk⟩ := h
  cases walk with
  | endAt => omega
  | more fn _ _ step _ => exact ⟨u,_,ag,run,alone,fn,step⟩

/-- Follow a certified block up to its actual transfer. The suffix receives
    the remaining timer history on the predicted terminal store, including
    expiries between a register spill and the CALL. -/
theorem blockSpan {l site outer reserve from_ k target}
    (next : ∀ {now y m}, BlockPrefix l from_ now y → Agrees Img.instrs.lifting y →
      Running y l.tid (target.withStore m) → OnlyTask y.machine l.tid → TimersExpired target.cursor.store m →
      RowSuffix l site outer reserve now y) : ReleaseSpan l site outer reserve (Active l k from_ target) where
  state := fun h => h.1.state
  sites := fun h => by
    obtain ⟨_,_,a,r,_,fn,_⟩ := activeRun h
    exact (cursorFacts k fn a r h.1.state).2.2
  facts := fun h => by
    obtain ⟨_,_,ag,run,_,_,_⟩ := activeRun h
    exact StateFacts.of_running ag run
  safe := fun h => h.1.memory.safe
  pipe := fun h => h.1.memory.pipe
  quiet := by
    rintro p x n e h ⟨_,⟨t,found,pending⟩,_⟩
    obtain ⟨_,_,_,r,_,_,_⟩ := activeRun h
    obtain ⟨u,actual,user⟩ := r.user
    cases Option.some.inj (found.symm.trans actual)
    simp [user] at pending
  advance := by
    intro p x n h
    obtain ⟨_,_,ag,run,_,_,step⟩ := activeRun h
    obtain ⟨_,go,_⟩ := Img.instrs.run_step step ag run {}
    exact advanceOfProductive (step_next go).1 rfl
  ordinary := by
    rintro p x n ⟨prefix_,u,m,ag,run,alone,timers,pos,walk⟩ d passive normal
    cases walk with
    | endAt => omega
    | @more u v w n fn keeps loc step rest =>
      have seen := cursorFacts k fn ag run prefix_.state
      rcases ag.lone_running Img.instrs run alone step d with rejected|⟨rfl,sched⟩|
          ⟨i,y,rfl,go,active,agree,only,store⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
      · exact .inl (step_reject.mp rejected)
      · have h := prefix_.append seen.2.1 sched prefix_.memory prefix_.sockets prefix_.zombies (Nat.le_refl _)
        exact .inr ⟨x,sched,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,Nat.le_refl _,.inl
          ⟨n+1,⟨h,u,m,ag,run,alone,timers,by omega,.more fn keeps loc step rest⟩,by simp [Ladder.productive]⟩⟩
      · have count : armedCount y.machine.external=armedCount x.machine.external := by
          unfold armedCount armedTimers; rw [store.openFiles]
        have backend := thread_step_store step
        rw [(running_relation ag run).store,(running_relation agree active).store] at backend
        have sockets : ∀ id, y.machine.external.socket? id=none := by
          intro id; rw [backend]; exact prefix_.sockets id
        have h := prefix_.append seen.2.1 go (afterInstruction prefix_.memory ag run agree active keeps step)
          sockets (prefix_.zombies.of_processes (by rw [backend])) (Nat.le_of_eq count)
        refine .inr ⟨y,go,seen.1 i,Nat.le_of_eq count,?_⟩
        cases rest with
        | endAt => exact .inr ⟨next h agree active only timers,by simp [Ladder.productive]⟩
        | more fn' b loc' op tail => exact .inl ⟨_,⟨h,_,m,agree,active,only,timers,by omega,.more fn' b loc' op tail⟩,by simp [Ladder.productive]⟩
      all_goals first | exact (normal trivial).elim | exact passive.elim
  environment := by
    rintro p x n d ⟨prefix_,u,m,ag,run,only,timers,pos,walk⟩ ext
    cases d with
    | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid prefix_.zombies)
    | network id ev => exact .inl (engine_network_absent id ev (prefix_.sockets id))
    | trigger file answers =>
      rcases ag.trigger_every file answers with rej|⟨timer,st,dl,tm,found,kind,armed,go,spent⟩
      · exact .inl (step_reject.mp rej)
      have fn : u.fn=k.symbol := by cases walk with | endAt => omega | more fn _ _ _ _ => exact fn
      have away := (cursorFacts k fn ag run prefix_.state).2.1
      have mem := (running_relation ag run).store
      have same : m.openFiles=x.machine.external.openFiles := walk.files.trans (congrArg KernelData.openFiles mem)
      let z := expiredState x file st dl tm
      have physical : Calls.AllocatorReplies.PhysicalFacts l z.machine :=
        ⟨BuildTokenizerSampler.safeAfterExpiry dl tm prefix_.memory.safe found kind,BuildTokenizerSampler.pipeFrameAfterExpiry dl tm prefix_.memory.pipe found kind,
         ⟨prefix_.memory.space.regions,prefix_.memory.space.ordered,⟨prefix_.memory.space.allocated.files,prefix_.memory.space.allocated.mapped⟩⟩,
         prefix_.memory.apart⟩
      have smaller : armedCount z.machine.external<armedCount x.machine.external := Nat.le_of_eq spent
      have h := prefix_.append away go physical prefix_.sockets prefix_.zombies (Nat.le_of_lt smaller)
      refine .inr ⟨file,answers,z,rfl,go,⟨h,_,_,ag.expired file st dl tm,?_,onlyTask_expiredKernel only file st dl tm,
        timers.appendExpiry tm (same ▸ found) kind armed,pos,walk.expire file st dl tm⟩,smaller⟩
      rw [mem]; exact run.expired ..
    | _ => contradiction

/-- Start the exact block replay at its physical VM entry. -/
theorem BlockWalk.prepend {l site outer reserve from_ k target u n x}
    (path : BlockWalk k n u target) (current : BlockPrefix l from_ from_ x)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u) (only : OnlyTask x.machine l.tid)
    (next : ∀ {now y m}, BlockPrefix l from_ now y → Agrees Img.instrs.lifting y →
      Running y l.tid (target.withStore m) → OnlyTask y.machine l.tid → TimersExpired target.cursor.store m →
      RowSuffix l site outer reserve now y) :
    RowSuffix l site outer (reserve+(n+armedCount l.initial.external)) from_ x := by
  have unchanged : target.withStore target.cursor.store=target := LinuxUserProofs.VM.Thread.withStore_eq_self rfl
  cases path with
  | endAt => exact (next current ag (unchanged.symm ▸ run) only (.refl _)).weaken (Nat.le_add_right ..)
  | more fn keeps local_ step rest =>
    apply (blockSpan (k:=k) next).prepend (n:=_+1)
    · refine ⟨current,_,target.cursor.store,ag,run,only,.refl _,by omega,?_⟩
      rw [unchanged]
      exact .more fn keeps local_ step rest
    · exact Nat.add_le_add_left current.armed _

theorem BlockPrefix.start {l ds x} (ex : (Ladder.trace P l.initial ds).ending=.exhausted)
    (state : atPrefix l ds=x.machine) (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (sockets : ∀ id, x.machine.external.socket? id=none) (zombies : NoExternalZombie x.machine.external)
    (armed : armedCount x.machine.external≤armedCount l.initial.external) : BlockPrefix l ds ds x :=
  ⟨⟨[],(List.append_nil ds).symm,.start ex⟩,state,phys,sockets,zombies,armed⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer

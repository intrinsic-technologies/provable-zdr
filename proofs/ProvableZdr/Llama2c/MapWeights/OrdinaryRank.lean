import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.MapWeights.ShiftedCursor

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Mallocng.ScratchDepth.Interior Img

/-- An ordinary rank, before the armed timers of the current state are charged. -/
def MapperRank (l : Launch) (stop : KernelState → Prop) (s : KernelState) (budget : Nat) : Prop :=
  ∃ (I : ExpiryInvariant l stop) (n : Nat), I.live s n ∧ n ≤ budget

theorem MapperRank.continuation {l stop s b} (rank : MapperRank l stop s b) :
    ExpiryContinuation l stop s (b + armedCount s.external) := by
  obtain ⟨I,n,live,cap⟩ := rank
  exact ⟨I,n,live,Nat.add_le_add_right cap _⟩

/-- The lifted cursor and the physical facts supplied at its exact decision prefix. -/
structure RankCursor (l : Launch) (R : List Decision → State image → Prop)
    (source : Thread KernelData) (p : List Decision) (x : State image) : Prop where
  exhausted : (Ladder.trace P l.initial p).ending = .exhausted
  state : atPrefix l p = x.machine
  held : R p x
  agrees : Agrees instrs.lifting x
  running : ∃ t, Running x l.tid t ∧ Shifted source t
  only : OnlyTask x.machine l.tid

/-- The physical frame at mapper instructions. Its environment clauses concern
    only network and reap decisions. The span itself proves the timer rank. -/
structure RankFrame (l : Launch) (R : List Decision → State image → Prop) : Prop where
  safe : ∀ {p x}, R p x → Safe l.initial x.machine l.tid l.ports
  kept : ∀ {p x t u y d}, R p x → atPrefix l p = x.machine → Agrees instrs.lifting x →
    Running x l.tid t → t.fn = "memory_map_weights" → t.step image = .next u →
    (linuxUserVM image instrs.knows).step x d = .next y [] → R (p++[d]) y
  observe : ∀ {p x t u y i}, R p x → Agrees instrs.lifting x → Running x l.tid t →
    t.fn = "memory_map_weights" → t.step image = .next u → (linuxUserVM image instrs.knows).step x (.run i) = .next y [] →
    Observed l x.machine (.run i)
  network : ∀ {p x}, R p x → ∀ id e, Engine.step P x.machine (.network id e) = .reject
  reap : ∀ {p x}, R p x → ∀ pid, Engine.step P x.machine (.reapExternal pid) = .reject

namespace RankCursor
variable {l : Launch} {R : List Decision → State image → Prop} {stop : KernelState → Prop}
  {source target : Thread KernelData} {p : List Decision} {x : State image} (frame : RankFrame l R)

include frame in
theorem advance {t t' after y d u} (point : RankCursor l R source p x)
    (run : Running x l.tid t) (name : t.fn = "memory_map_weights") (inst : t.step image = .next after)
    (go : (linuxUserVM image instrs.knows).step x d = .next y [])
    (agrees : Agrees instrs.lifting y) (running : Running y l.tid t') (shift : Shifted u t')
    (alone : OnlyTask y.machine l.tid) : RankCursor l R u (p++[d]) y := by
  have accepted := (step_next go).1
  rw [←point.state] at accepted
  obtain ⟨valid,eq⟩ := rowPrefixNext point.exhausted accepted
  exact ⟨valid,eq,frame.kept point.held point.state point.agrees run name inst go,
    agrees,⟨_,running,shift⟩,alone⟩

inductive Move (l : Launch) (R : List Decision → State image → Prop)
    (t u : Thread KernelData) (p : List Decision) (x : State image) (d : Decision) : Prop where
  | reject (rejected : Engine.step P x.machine d = .reject)
  | schedule (kind : d = .schedule l.tid) (go : (linuxUserVM image instrs.knows).step x d = .next x [])
      (point : RankCursor l R t (p++[d]) x)
  | run {i y} (kind : d = .run i) (go : (linuxUserVM image instrs.knows).step x d = .next y [])
      (obs : Observed l x.machine d) (count : armedCount y.machine.external = armedCount x.machine.external)
      (point : RankCursor l R u (p++[d]) y)
  | trigger {f a y} (kind : d = .trigger f a) (go : (linuxUserVM image instrs.knows).step x d = .next y [])
      (point : RankCursor l R t (p++[d]) y)

include frame in
theorem move (point : RankCursor l R source p x) (fn : source.fn = "memory_map_weights")
    (step : source.step image = .next target) (d : Decision) (passive : NoOutsidePipeActions d) :
    Move l R source target p x d := by
  obtain ⟨t,run,shift⟩ := point.running
  have name : t.fn = "memory_map_weights" := by obtain ⟨_,_,rfl⟩ := shift; exact fn
  have localBody := Locality.cursor (running_relation point.agrees run).boundary name
  have loc : ExpiryLocal image.code source.cursor.body := by obtain ⟨_,_,rfl⟩ := shift; exact localBody
  obtain ⟨u,inst,shift'⟩ := shift.next loc step
  rcases point.agrees.lone_running instrs run point.only inst d with reject | ⟨rfl,sched⟩ |
      ⟨i,y,rfl,go,runs,agree,alone,same⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,e,rfl,_⟩ | ⟨id,rfl,never⟩
  · exact .reject (step_reject.mp reject)
  · exact .schedule rfl sched (point.advance frame run name inst sched point.agrees run shift point.only)
  · have count : armedCount y.machine.external = armedCount x.machine.external := by
      unfold armedCount armedTimers
      rw [same.openFiles]
    exact .run rfl go (frame.observe point.held point.agrees run name inst go) count
      (point.advance frame run name inst go agree runs shift' alone)
  · rcases point.agrees.trigger_every f a with reject | ⟨op,st,dl,tm,found,timer,armed,fired,_⟩
    · exact .reject (step_reject.mp reject)
    have store := (running_relation point.agrees run).store
    have shifted := shift.afterTimer tm (by rw [store]; exact found) timer armed
    rw [store] at shifted
    exact .trigger rfl fired (point.advance frame run name inst fired (point.agrees.expired _ _ _ _)
      (run.expired _ _ _ _) shifted (onlyTask_expiredKernel point.only _ _ _ _))
  · exact .reject (frame.reap point.held pid)
  · exact .reject (frame.network point.held id e)
  · exact passive.elim

theorem productive (point : RankCursor l R source p x)
    (fn : source.fn = "memory_map_weights") (step : source.step image = .next target) :
    Advance x.machine := by
  obtain ⟨t,run,shift⟩ := point.running
  have name : t.fn = "memory_map_weights" := by obtain ⟨_,_,rfl⟩ := shift; exact fn
  have loc := Locality.cursor (running_relation point.agrees run).boundary name
  have original : ExpiryLocal image.code source.cursor.body := by obtain ⟨_,_,rfl⟩ := shift; exact loc
  obtain ⟨_,inst,_⟩ := shift.next original step
  obtain ⟨_,go,_⟩ := instrs.run_step inst point.agrees run {}
  exact advanceOfProductive (step_next go).1 rfl

private abbrev Live (l : Launch) (R : List Decision → State image → Prop) (stop : KernelState → Prop)
    (source : Thread KernelData) (b : Nat) (s : KernelState) (n : Nat) : Prop :=
  (∃ I : ExpiryInvariant l stop, I.live s n) ∨
    ∃ p x, x.machine = s ∧ n = b+1 ∧ RankCursor l R source p x

private def invariant {b} (fn : source.fn = "memory_map_weights") (step : source.step image = .next target)
    (finish : ∀ {p x}, RankCursor l R target p x → MapperRank l stop x.machine b) :
    ExpiryInvariant l stop where
  live := Live l R stop source b
  facts := by
    rintro _ _ (⟨rest,live⟩ | ⟨p,x,rfl,rfl,point⟩) before
    · exact rest.facts live before
    · obtain ⟨_,run,_⟩ := point.running
      exact StateFacts.of_running point.agrees run
  turn := by
    rintro _ _ (⟨rest,live⟩ | ⟨p,x,rfl,rfl,point⟩)
    · rcases rest.turn live with atEnd | ⟨safe,adv,next⟩
      · exact .inl atEnd
      refine .inr ⟨safe,adv,fun d plain passive => ?_⟩
      by_cases ext : RejectExternal d = true
      · simpa only [ite_eq_left ext] using next d plain passive
      have go := next d plain passive
      rw [ite_eq_right ext] at go ⊢
      exact go.extend (extra:=0) (fun _ _ h => .inl ⟨rest,h⟩)
    refine .inr ⟨frame.safe point.held,point.productive fn step,fun d plain passive => ?_⟩
    cases point.move frame fn step d passive with
    | reject rej => split <;> simp [Step,rej]
    | schedule eq go held =>
      subst d
      simp only [RejectExternal,Bool.false_eq_true,ite_false,Step,(step_next go).1,
        Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none]
      exact ⟨by simp [Composition.callAt],by simp [Composition.decodeAt],.inl trivial,b+1,
        .inr ⟨_,_,rfl,rfl,held⟩,by simp [Ladder.productive]⟩
    | run eq go obs _ held =>
      subst d
      simp only [RejectExternal,Bool.false_eq_true,ite_false,Step,(step_next go).1,
        Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none]
      obtain ⟨I,n,live,cap⟩ := finish held
      exact ⟨obs.1,obs.2,.inl trivial,n,.inl ⟨I,live⟩,by change n+1 ≤ b+1; omega⟩
    | trigger eq _ _ => exact (plain _ _ eq).elim
  count := by
    rintro _ _ d y es (⟨rest,live⟩ | ⟨p,x,rfl,rfl,point⟩) plain accepted
    · exact rest.count live plain accepted
    have passive : NoOutsidePipeActions d := by
      cases d <;> first | trivial | exact (engine_externalPipeEnd_ne_next accepted).elim
    cases point.move frame fn step d passive with
    | reject rej => rw [rej] at accepted; contradiction
    | schedule _ go _ => rw [(step_next go).1] at accepted; cases accepted; exact Nat.le_refl _
    | run _ go _ count _ => rw [(step_next go).1] at accepted; cases accepted; exact Nat.le_of_eq count
    | trigger eq _ _ => exact (plain _ _ eq).elim
  expiry := by
    rintro _ _ f a y (⟨rest,live⟩ | ⟨p,x,rfl,rfl,point⟩) accepted
    · exact .inl ⟨rest,rest.expiry live accepted⟩
    cases point.move frame fn step (.trigger f a) trivial with
    | reject rej => rw [rej] at accepted; contradiction
    | schedule eq _ _ | run eq _ _ _ _ => contradiction
    | trigger _ go held =>
      rw [(step_next go).1] at accepted
      cases accepted
      exact .inr ⟨_,_,rfl,rfl,held⟩

include frame in
/-- Prepend the actual native instructions to an already ranked endpoint.
    A run consumes one unit and a scheduler or accepted timer keeps the
    ordinary rank. The initial armed count is charged once by `continuation`. -/
theorem prependRank {b n first last} (path : MapperSteps n first last)
    (finish : ∀ {p x}, RankCursor l R last p x → MapperRank l stop x.machine b)
    (point : RankCursor l R first p x) : MapperRank l stop x.machine (b+n) := by
  obtain ⟨k,cap,steps,names⟩ := path
  suffices ranked : MapperRank l stop x.machine (b+k) by
    obtain ⟨I,j,live,room⟩ := ranked
    exact ⟨I,j,live,by omega⟩
  clear cap
  induction steps generalizing p x with
  | zero => exact finish point
  | @succ k t u v edge rest ih =>
    have fn := names (.zero _) (Nat.zero_lt_succ _)
    have next {q y} (h : RankCursor l R u q y) : MapperRank l stop y.machine (b+k) := by
      apply ih <;> first | exact finish | exact h | exact fun pre lt => names (.succ edge pre) (Nat.succ_lt_succ lt)
    exact ⟨invariant frame fn edge next,b+k+1,.inr ⟨p,x,rfl,rfl,point⟩,by omega⟩

include frame in
private theorem cover {n first last dest} (steps : StepsN image n first last)
    (names : ∀ {j u}, StepsN image j first u → j < n → u.fn = "memory_map_weights")
    (endAt : ∀ {q x}, RankCursor l R last q x → SitesFrom l dest q)
    {q x} (h : RankCursor l R first q x) : SitesFrom l dest q := by
  intro tail
  induction tail generalizing q x n first with
  | nil =>
    intro ex
    cases steps with
    | zero => exact (endAt h) [] ex
    | succ step rest =>
      obtain ⟨_,run,_,_,rfl⟩ := h.running
      have fn := names (.zero _) (Nat.zero_lt_succ _)
      have ordinary := mapperCursorOrdinary h.state h.agrees run fn
      exact .inl (by simpa using Llama2c.Main.BuildTokenizerSampler.MallocReach.ordinarySites ordinary)
  | cons d tail ih =>
    intro ex
    cases steps with
    | zero => exact (endAt h) (d::tail) ex
    | @succ t u v k step rest =>
      have nextEx : (Ladder.trace Spec.P l.initial ((q++[d])++tail)).ending = .exhausted := by
        simpa only [List.append_assoc,List.singleton_append] using ex
      have fn := names (.zero _) (Nat.zero_lt_succ _)
      have more : SiteFacts l ((q++[d])++tail) ∨
          ∃ front suffix, tail = front++suffix ∧ SiteBoundary l dest ((q++[d])++front) := by
        cases h.move frame fn step d (passive_of_exhausted P l.initial _ nextEx d (by simp)) with
        | reject rej =>
          obtain ⟨_,_,ok,_⟩ := prefixSuccessor ex
          rw [h.state,rej] at ok
          contradiction
        | schedule _ _ point => exact ih (.succ step rest) names point nextEx
        | run _ _ _ _ point => exact ih rest (fun path lt => names (.succ step path) (Nat.succ_lt_succ lt)) point nextEx
        | trigger _ _ point => exact ih (.succ step rest) names point nextEx
      rcases more with facts | ⟨front,suffix,rfl,cut⟩
      · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using facts)
      · exact .inr ⟨d::front,suffix,rfl,by simpa only [List.append_assoc,List.singleton_append] using cut⟩

include frame in
/-- At every exact decision prefix, ordinary mapper instructions precede the
    downstream coverage at the reached cursor. -/
theorem prependSites {n first last dest} (path : MapperSteps n first last)
    (finish : ∀ {q y}, RankCursor l R last q y → SitesFrom l dest q)
    (point : RankCursor l R first p x) : SitesFrom l dest p := by
  obtain ⟨_,_,steps,names⟩ := path
  exact cover frame steps names finish point

end RankCursor
end ProvableZdr.Llama2c.MapWeights

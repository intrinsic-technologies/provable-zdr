import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDecisionWalk
import ProvableZdr.Llama2c.Main.BuildTransformer.Interval

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng.ScratchDepth.Interior Img CheckpointNative

/-- One physical reader prefix, measured from the FILE pop. The history
    survives ending one lifted segment and starting its continuation. -/
structure Prefix (l : Launch) (F : CallerFrame l instrs (Here carry l .weights))
    (base : List Decision) (outer : List (Frame KernelData)) (now : List Decision) (x : State image) : Prop where
  span : base <+: now
  exhausted : (Ladder.trace P l.initial now).ending = .exhausted
  same : atPrefix l now = x.machine
  held : F.holds x
  agrees : Agrees instrs.lifting x
  only : OnlyTask x.machine l.tid
  place : Place l.tid outer x
  history : NoAllocations l base now

variable {α : Type} {l : Launch} {F : CallerFrame l instrs (Here carry l .weights)}
  {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
  {acc : List α} {outer : List (Frame KernelData)} {base now : List Decision} {x : State image}

/-- Fold only successful replies into the native log at their own decision prefixes. -/
def observations (l : Launch) (obs : KernelState → Decision → List α) (now : List Decision) (acc : List α) :
    List Decision → List α
  | [] => acc
  | d :: turns => observations l obs (now ++ [d]) (observeTurn obs acc (atPrefix l now) d) turns

theorem observations_runs (turns : List Decision) (runs : ∀ d ∈ turns, d = Decision.run {}) :
    observations l obs now acc turns = acc := by
  induction turns generalizing now with
  | nil => rfl
  | cons d ds ih =>
    obtain rfl := runs d List.mem_cons_self
    exact ih (fun d hd => runs d (List.mem_cons_of_mem _ hd))

theorem observations_replies {entry now : List Decision} {rs} (actual : NativeReplies l entry now rs)
    (turns : List Decision) : NativeReplies l entry (now ++ turns) (observations l recordReply now rs turns) := by
  induction turns generalizing now rs with
  | nil => simpa [observations] using actual
  | cons d turns ih =>
    have more := ih (actual.step d)
    have eqn : observeTurn recordReply rs (atPrefix l now) d = replyAfter rs (atPrefix l now) d := by cases d <;> rfl
    simpa only [observations,eqn,List.append_assoc,List.singleton_append] using more

theorem Prefix.start (ex : (Ladder.trace P l.initial base).ending = .exhausted) (same : atPrefix l base = x.machine)
    (held : F.holds x) (ag : Agrees instrs.lifting x) (only : OnlyTask x.machine l.tid)
    (p : Place l.tid outer x) : Prefix l F base outer base x :=
  ⟨List.prefix_refl _,ex,same,held,ag,only,p,fun _ lo _ lt => (Nat.not_lt_of_ge lo.length_le lt).elim⟩

theorem Prefix.receipts (h : Prefix l F base outer now x) {issued}
    (paid : CheckpointAllocations l base issued) (closed : Llama2c.Main.BuildTokenizerSampler.heapCallsClosed l base) :
    CheckpointAllocations l now issued ∧ ∀ H rs k, Receipts l now H rs k → H.dataPages ≤ Mallocng.Budget.need 1264 :=
  h.history.receipts h.span paid closed

theorem Prefix.advance {d y} (h : Prefix l F base outer now x) (away : ¬ AtFrontier l x)
    (go : (linuxUserVM image instrs.knows).step x d = .next y [])
    (ag : Agrees instrs.lifting y) (only : OnlyTask y.machine l.tid) (place : Place l.tid outer y) : Prefix l F base outer (now ++ [d]) y := by
  have step := (step_next go).1
  rw [←h.same] at step
  obtain ⟨ex,same⟩ := rowPrefixNext h.exhausted step
  have before : ¬ Here carry l .weights x.machine := by
    intro atCut
    obtain ⟨t,r,mapper⟩ := h.place.atWeights h.agrees atCut.1.1
    exact away ⟨t,r,by simp [frontier,mapper]⟩
  exact ⟨h.span.trans (List.prefix_append now [d]),ex,same,F.kept h.held before go,ag,only,place,
    h.history.step (fun _ site => h.place.noAllocation h.agrees h.same site)⟩

/-- For every exhausted decision list, return its prefix through the first
    endpoint or through the last supplied decision. The successor of a reply,
    RET, timer delivery or schedule remains on that very list. -/
theorem Prefix.replay (locality : RouteLocality)
    (clean : ∀ {a t}, Q a t → ¬ Marked (sizeOf outer) t.stack)
    (h : Prefix l F base outer now x) (cur : Logged l.tid obs Q acc x) (turns : List Decision)
    (live : (Ladder.trace P l.initial (now ++ turns)).ending = .exhausted) :
    ∃ used rest y, turns = used ++ rest ∧ Prefix l F base outer (now ++ used) y ∧
      Logged l.tid obs Q (observations l obs now acc used) y ∧
      (rest = [] ∨ Endpoint l Q (observations l obs now acc used) y) := by
  induction turns generalizing now x acc with
  | nil => exact ⟨[],[],x,rfl,by simpa using h,cur,.inl rfl⟩
  | cons d ds ih =>
    rcases decision locality clean F h.held cur h.place with endpoint|⟨away,motion⟩
    · exact ⟨[],d::ds,x,rfl,by simpa using h,cur,.inr endpoint⟩
    obtain ⟨_, _, accepted, _⟩ := prefixSuccessor live
    have passive : NoOutsidePipeActions d := noOutsidePipeActions_of_ne (fun id hid => by
      subst hid
      exact engine_externalPipeEnd_ne_next accepted)
    rcases motion d passive with rejected|⟨y,go,c,p⟩
    · obtain ⟨_,_,accepted,_⟩ := prefixSuccessor live
      rw [h.same,rejected] at accepted; cases accepted
    have suffix : (Ladder.trace P l.initial ((now++[d])++ds)).ending = .exhausted := by
      simpa only [List.append_assoc,List.singleton_append] using live
    have c' : Logged l.tid obs Q (observeTurn obs acc (atPrefix l now) d) y := h.same ▸ c
    obtain ⟨used,rest,z,eqn,atZ,more,done_⟩ := ih (h.advance away go c.agrees c.only p) c' suffix
    refine ⟨d::used,rest,z,by rw [eqn,List.cons_append],?_,more,done_⟩
    simpa only [List.append_assoc,List.singleton_append] using atZ

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice

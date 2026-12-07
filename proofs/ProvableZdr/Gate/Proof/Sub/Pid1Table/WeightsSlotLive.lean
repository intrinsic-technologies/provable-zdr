import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsModelLedger
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsReload
import ProvableZdr.Gate.Contracts.Boot.RecordPrefix

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census
open Sub.Kept Sub.Pid1FdSources Sub.Pid1FdSources.ModelOpen Sub.Pid1OpenSites Pid1Entries.State

private theorem model_same {L L' : Pid1FdSources.Ledger} {S : Nat → Prop} (keep : Same S L L')
    (away : ¬ S 2) (before : SlotModel L) : SlotModel L' := by
  obtain ⟨f,slot,model⟩ := before
  obtain ⟨g,hit,_,target⟩ := (keep 2 away).2 f slot
  refine ⟨g,hit,?_⟩
  exact (target.eq ⟨by rw [model]; nofun,by rw [model]; nofun,by rw [model]; nofun⟩).trans model

private theorem model_alloc {L L' : Pid1FdSources.Ledger} {P v} (alloc : Allocated P v L L')
    (before : SlotModel L) : SlotModel L' := by
  rcases alloc with ⟨_,_,keep⟩ | ⟨k,_,_,free,_,_,_,keep⟩
  · exact model_same keep not_false before
  · apply model_same keep _ before
    rintro rfl
    obtain ⟨_,hit,_⟩ := before
    rw [free] at hit
    contradiction

private theorem model_effect {L L' : Pid1FdSources.Ledger} {n raw v} (eff : Pid1FdSources.Effect n raw v L L')
    (number : n ∈ [2,3,41,293]) (before : SlotModel L) (held : (L' 2).isSome = true) : SlotModel L' := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at number
  rcases number with rfl | rfl | rfl | rfl
  · exact model_alloc (eff.opened rfl) before
  · rcases eff.closed rfl with ⟨_,_,keep⟩ | ⟨_,free,keep⟩
    · exact model_same keep not_false before
    · apply model_same keep _ before
      intro eq
      rw [eq,free] at held
      contradiction
  · exact model_alloc (eff.socketed rfl) before
  · rcases eff.piped rfl with ⟨_,keep⟩ | ⟨_,rd,wr,_,_,_,_,fr,_,fw,_,_,_,_,_,_,_,keep⟩
    · exact model_same keep not_false before
    · apply model_same keep _ before
      obtain ⟨_,hit,_⟩ := before
      rintro (rfl | rfl) <;> simp_all

private theorem model_snoc_of_agreement (agree : SourceAgreement) {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es) (before : SlotModel (pid1FdLedger h))
    (held : (pid1FdLedger (h ++ [⟨s,d,u,es⟩]) 2).isSome = true) :
    SlotModel (pid1FdLedger (h ++ [⟨s,d,u,es⟩])) := by
  cases hit : fdReply ⟨s,d,u,es⟩ with
  | none => rw [pid1FdLedger_snoc_other hit]; exact before
  | some pair =>
    obtain ⟨⟨a,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
    obtain ⟨ref,_,_,_,_,_,_,_,eff⟩ := fdReply_effect inv src.machine step hit (agree inv src)
    simp only [fdReply] at hit
    split at hit <;> try contradiction
    obtain ⟨call,_,listed⟩ := Option.bind_eq_some_iff.mp hit
    split at listed <;> try contradiction
    have eq := Task.Phase.syscall.inj ((Cleanup.phase_of_pending ref).symm.trans (Cleanup.phase_of_pending call))
    exact model_effect eff (by rw [eq]; assumption) before held

theorem model_without_close_of_agreement (agree : SourceAgreement) {base tail : List Edge} {s w}
    (inv : Invariant installed (base ++ tail) s w) (src : SourceFacts (base ++ tail) s)
    (initial : SlotModel (pid1FdLedger base)) (quiet : ∀ e ∈ tail, ¬ ClosedSlot 2 e) :
    SlotModel (pid1FdLedger (base ++ tail)) := by
  induction tail generalizing base with
  | nil => simpa using initial
  | cons x rest ih =>
    obtain ⟨_,prior⟩ := inv_at inv (pre := base) (tail := rest) rfl
    have earlier := src_at src (pre := base) (tail := rest) rfl
    have step := step_at inv (pre := base) (tail := rest) rfl
    obtain ⟨_,post,postSrc⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src (g := base) (post := rest) rfl
    obtain ⟨f,hit,_⟩ := initial
    have initialModel : SlotModel (pid1FdLedger base) := ⟨f,hit,by assumption⟩
    have held := held_without_close_of_agreement (base := base) (tail := [x]) agree post postSrc (Option.isSome_of_eq_some hit)
      (fun y mem => List.mem_singleton.mp mem ▸ quiet x List.mem_cons_self)
    have after := model_snoc_of_agreement agree prior earlier step initialModel held
    have eq : base ++ x :: rest = (base ++ [x]) ++ rest := by simp
    rw [eq] at inv src ⊢
    exact ih inv src after (fun y mem => quiet y (List.mem_cons_of_mem _ mem))

private theorem last_event {α : Type} {P : α → Prop} {xs : List α} (exists_ : ∃ x ∈ xs, P x) :
    ∃ a x b, xs = a ++ x :: b ∧ P x ∧ ∀ y ∈ b, ¬ P y := by
  induction xs with
  | nil => obtain ⟨_,mem,_⟩ := exists_; cases mem
  | cons x rest ih =>
    by_cases later : ∃ y ∈ rest, P y
    · obtain ⟨a,z,b,eq,hit,noMore⟩ := ih later
      exact ⟨x::a,z,b,by simp [eq],hit,noMore⟩
    · obtain ⟨y,mem,hit⟩ := exists_
      rcases List.mem_cons.mp mem with rfl | inside
      · exact ⟨[],y,rest,rfl,hit,fun z mem seen => later ⟨z,mem,seen⟩⟩
      · exact (later ⟨y,inside,hit⟩).elim

private def LoadState (e : Edge) : Prop := OwnRun e ∧ e.before.RIP = 0x400ff9

private theorem load_in_history (spill : SlotCalls.OutputSpill)
    (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc)) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4031cb) :
    ∃ e ∈ h, LoadState e := by
  obtain ⟨g,r,rest,_,_,split,prior,sf,_,sel,⟨ip,two⟩,_⟩ := weights_state_origin inv src on pc
  have bootPath {l t} (reach : Reached installed l t) :
      ∃ initial b, sBoot installed gateElf b = some initial ∧ DispatcherPath initial l t := by
    induction reach with
    | boot _ ok => exact ⟨_,_,ok,.nil⟩
    | snoc _ st ih =>
      obtain ⟨initial,b,ok,path⟩ := ih
      exact ⟨initial,b,ok,acceptedEdges_snoc path st⟩
  obtain ⟨initial,b,boot,walk⟩ := bootPath prior.reached
  have notTwo : Control.gateByte initial stateAddr ≠ some 2 := by rw [Boot.loaded_tag boot]; decide
  have off := before_wipe prior sf sel (by rw [ip]; decide +kernel)
  obtain ⟨e,mem,hit⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsReload
    ProvableZdr.Gate.Proof.Sub.Pid1Table.load_after_non_two) spill rep (base := []) prior sf walk notTwo two off
  exact ⟨e,split ▸ List.mem_append_left _ mem,hit⟩

/-- The latest successful LOAD stores fd 2. Its slot still points to the model when WEIGHTS
loads the descriptor, because every intervening successful close would force a later LOAD. -/
theorem slot_model_at_weights_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) (spill : SlotCalls.OutputSpill)
    (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc)) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4031cb) :
    SlotModel (pid1FdLedger h) := by
  obtain ⟨pre,x,tail,cut,⟨⟨i,dec,active⟩,ip⟩,last⟩ := last_event (load_in_history spill rep inv src on pc)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have before := model_slot_at_state_two_store_of_agreement agree prior (src_at src cut) active ip
  have after : SlotModel (pid1FdLedger (pre ++ [x])) := by
    rw [pid1FdLedger_snoc_other (e := x) (by simp [fdReply,dec])]
    exact before
  have quiet : ∀ y ∈ tail, ¬ ClosedSlot 2 y := by
    intro y mem close
    obtain ⟨a,b,eq⟩ := List.append_of_mem mem
    have near : h = (pre ++ x :: a) ++ y :: b := by simp [cut,eq]
    obtain ⟨z,mem,hit⟩ := load_after_weights_close_of_agreement agree bss spill rep inv src on pc near close
    exact last z (eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)) hit
  have eq : h = (pre ++ [x]) ++ tail := by simpa using cut
  exact eq ▸ model_without_close_of_agreement agree (eq ▸ inv) (eq ▸ src) after quiet

theorem slot_model_at_weights (frame : Pid1FdsFrame) (bss : BssFdStepSrc) (spill : SlotCalls.OutputSpill)
    (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc)) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4031cb) :
    SlotModel (pid1FdLedger h) :=
  slot_model_at_weights_of_agreement (agreesAt frame) bss spill rep inv src on pc

end ProvableZdr.Gate.Proof.Sub.Pid1Table

import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReaderGraph

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng.ScratchDepth.Interior Img CheckpointNative

/-- The kernel cursor keeps both possible normal landing blocks, including a retried syscall. -/
inductive Place (tid : Tid) (outer : List (Frame KernelData)) (x : State image) : Prop where
  | user {t} (run : Running x tid t) (inside : Inside readerRegion outer t)
  | pending {f site cont stack} (pos : x.positions tid = some (.kernel (.block f site cont stack)))
      (issue : readerRegion.block f site = true) (resume : readerRegion.block f cont = true)
      (saved : Saved readerRegion outer f stack)

theorem Place.running {tid outer x t} (h : Place tid outer x) (run : Running x tid t) :
    Inside readerRegion outer t := by
  cases h with
  | user r ins => cases r.position.symm.trans run.position; exact ins
  | pending pos _ _ _ => cases pos.symm.trans run.position

private theorem savedSize {f stack outer} (h : Saved readerRegion outer f stack) : sizeOf outer ≤ sizeOf stack := by
  induction h with
  | root => exact Nat.le_refl _
  | push _ _ _ ih => exact Nat.le_trans ih (by simp_wf)

theorem Saved.clean {f stack outer} (h : Saved readerRegion outer f stack) : ¬ Marked (sizeOf outer) stack := by
  induction h with
  | root => exact fun h => (Nat.lt_irrefl _) (markedSize h)
  | push _ _ _ ih =>
    rintro ⟨r,mem,big⟩
    exact ih ⟨r,(List.mem_cons.mp mem).resolve_left (by intro bad; cases bad),big⟩

theorem Place.trigger {tid outer x y file a} (h : Place tid outer x) (ag : Agrees instrs.lifting x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file a) = .next y []) : Place tid outer y := by
  rcases ag.trigger_every file a with reject | ⟨_,st,dl,tm,_,_,_,eqn,_⟩
  · rw [reject] at go; contradiction
  rw [eqn] at go; cases go
  cases h with
  | user run ins => exact .user (run.expired file st dl tm) ⟨ins.block,ins.saved⟩
  | @pending f site cont stack pos a b frames =>
    exact .pending (site := site) (cont := cont)
      (by simp only [expiredState,refreshAll,pos,Option.map_some,Position.refresh_kernel]) a b frames

theorem Place.reply {α tid outer x y args F f site cont stack P regs k answers u n acc}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    (p : Place tid outer x) (call : CallAt instrs.lifting tid args F f site cont stack P x regs k)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y []) (run : Running y tid u)
    (one : OnlyTask y.machine tid) (tail : Suffix tid obs Q n acc u)
    (clean : ∀ {a t}, Q a t → ¬ Marked (sizeOf outer) t.stack) : Place tid outer y := by
  cases p with
  | user r _ => cases r.position.symm.trans call.pending.position
  | pending pos a b frames =>
    cases pos.symm.trans call.pending.position
    rcases replyLanding call.pending go run with ⟨_,eqn,en⟩|signal
    · obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
      refine .user run ⟨?_,frames⟩
      rcases eqn with rfl|rfl <;> assumption
    · have clear := suffixClean tail (call.agrees.reply go) run one clean
      exact (clear (signal ▸ handlerMarked (savedSize frames))).elim

private theorem noUserAtKernel {l x r pc} (pos : x.positions l.tid = some (.kernel r))
    (ag : Agrees instrs.lifting x) (site : AtPC l x.machine pc) : False := by
  obtain ⟨t,found,user⟩ := site.user
  obtain ⟨u,hu,noContext,_⟩ := ag.tasks _ _ pos
  cases Option.some.inj (hu.symm.trans found)
  simp [userContext?,user,site.current] at noContext

private def avoidsWeights (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all (fun k => e.place.base + BitVec.ofNat 64 k != Cut.weights.pc)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem weightsImage : entries.all (fun e => e.fn.name == "memory_map_weights" || avoidsWeights e) = true := by
  decide +kernel

theorem Place.atWeights {l outer x} (p : Place l.tid outer x) (ag : Agrees instrs.lifting x)
    (site : AtPC l x.machine Cut.weights.pc) : ∃ t, Running x l.tid t ∧ t.fn = "memory_map_weights" := by
  cases p with
  | pending pos _ _ _ => exact (noUserAtKernel pos ag site).elim
  | @user t run _ =>
    obtain ⟨e,found,ip⟩ := (running_relation ag run).boundary.rip
    obtain ⟨inImage,name⟩ := Image.ofList_entry_eq_some found
    have safe := List.all_eq_true.mp weightsImage e inImage
    simp only [Bool.or_eq_true,beq_iff_eq,name] at safe
    rcases safe with mapper|outside
    · exact ⟨_,run,mapper⟩
    · have one := List.all_eq_true.mp outside _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ (e.fn.code.firsts.get t.label + t.index)))
      have no := bne_iff_ne.mp one
      exact (no (ip.symm.trans site.rip)).elim

/-- A half-open interval may span the fopen postlude, the reader and all
    nested library calls, including the FILE free. -/
def NoAllocations (l : Launch) (a b : List Decision) : Prop :=
  ∀ p, a <+: p → p <+: b → p.length < b.length → ∀ pc, AtPC l (atPrefix l p) pc →
    pc ≠ 0x40639d ∧ pc ≠ 0x406040

theorem Place.noAllocation {l outer x now} (p : Place l.tid outer x) (ag : Agrees instrs.lifting x)
    (same : atPrefix l now = x.machine) {pc} (site : AtPC l (atPrefix l now) pc) :
    pc ≠ 0x40639d ∧ pc ≠ 0x406040 := by
  cases p with
  | pending pos _ _ _ => exact (noUserAtKernel pos ag (same ▸ site)).elim
  | user run ins =>
    apply checkpointReaderPC (same ▸ running_relation ag run) _ _ site
    · intro eqn
      have bad := ins.block
      rw [eqn] at bad
      exact (Bool.noConfusion bad)
    · intro eqn
      have bad := ins.block
      rw [eqn] at bad
      exact (Bool.noConfusion bad)

theorem NoAllocations.step {l base now d} (walk : NoAllocations l base now)
    (one : ∀ pc, AtPC l (atPrefix l now) pc → pc ≠ 0x40639d ∧ pc ≠ 0x406040) :
    NoAllocations l base (now ++ [d]) := by
  intro p lo hi lt pc at_
  have size : p.length ≤ now.length := by simp only [List.length_append,List.length_singleton] at lt; omega
  have sub := List.prefix_of_prefix_length_le hi (List.prefix_append now [d]) size
  rcases Nat.lt_or_eq_of_le size with old | eqn
  · exact walk p lo sub old pc at_
  · obtain rfl := sub.eq_of_length_le (Nat.le_of_eq eqn.symm)
    exact one pc at_

theorem NoAllocations.receipts {l base now issued} (walk : NoAllocations l base now) (sub : base <+: now)
    (paid : CheckpointAllocations l base issued) (closed : Llama2c.Main.BuildTokenizerSampler.heapCallsClosed l base) :
    CheckpointAllocations l now issued ∧ ∀ H rs k, Receipts l now H rs k → H.dataPages ≤ Mallocng.Budget.need 1264 := by
  obtain ⟨tail,rfl⟩ := sub
  have result := checkpointAfterFree paid closed walk
  exact ⟨result,checkpointReceiptBound result⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice

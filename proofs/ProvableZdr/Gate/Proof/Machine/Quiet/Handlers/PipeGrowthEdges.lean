import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteGrowth
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeConnect
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeExec
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeReply
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeControl
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeGrowth
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MmapFrame
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesCatalog
import ProvableZdr.Gate.Proof.Machine.Quiet.TtySteps
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # PipeGrowth (a) on every edge but a resume

A reply edge runs one of the 30 census handlers (`gateReplyNumbers`); all but `write` and
`writev` keep the pipe bytes (`census_kept`), and those two grow only the pipe at their
descriptor (`write_growth`, `writev_growth`). Run, schedule, network, trigger and reap edges keep
the pipe bytes. A resume edge is the premise `ResumeGrowth`. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem pk_grow (k : KernelData) (id start count perm kind) :
    PipeKept k (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow
  split <;> exact PipeKept.same rfl

set_option maxHeartbeats 4000000 in
/-- The census handlers other than `write` and `writev` keep the pipe bytes. -/
theorem census_kept {number : BitVec 64} {handler : Handler} (found : catalog.lookup number = some handler)
    (mem : number.toNat ∈ gateReplyNumbers) (nw : number.toNat ≠ 1) (nv : number.toNat ≠ 20)
    (raw : RawArguments) : Walk.Act PipeKept (handler raw) := by
  simp only [gateReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain rfl : number = 0 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 0 = some _))
    exact @Walk.Act.of_from PipeKept _ _ _ fun _ => Walk.From.growing' (Walk.From.of_act (pk_readExecute _)) pk_grow
  · exact absurd h nw
  · obtain rfl : number = 2 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 2 = some _))
    exact @Walk.Act.of_from PipeKept _ _ _ fun _ => Walk.From.returning (Walk.From.growing' (Walk.From.of_act (pk_openExecute _)) pk_grow)
  · obtain rfl : number = 3 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 3 = some _))
    exact @Walk.Act.of_from PipeKept _ _ _ fun _ => Walk.From.returning (Walk.From.of_act (pk_closeExecute _))
  · obtain rfl : number = 8 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 8 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 9 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 9 = some _))
    intro _ _ _ ran
    have kept : Walk.Act (Sub.CatalogFrames.Kept (footprint 9))
        (Handler.returning (fun raw => Memory.Mmap.execute (Memory.Mmap.Arguments.decode raw)) raw) :=
      @Walk.Act.of_from (Sub.CatalogFrames.Kept (footprint 9)) _ _ _ fun _ =>
        Walk.From.returning (Walk.From.of_act (kept_mmapExecute _))
    exact PipeKept.same ((kept ran).pipes (by decide))
  · obtain rfl : number = 10 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 10 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 11 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 11 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 12 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 12 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 16 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 16 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 19 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 19 = some _))
    exact @Walk.Act.of_from PipeKept _ _ _ fun _ => Walk.From.growing' (Walk.From.of_act (pk_readvExecute _)) pk_grow
  · exact absurd h nv
  · obtain rfl : number = 33 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 33 = some _))
    exact @Walk.Act.of_from PipeKept _ _ _ fun _ => Walk.From.returning (Walk.From.of_act (pk_dup2Execute _))
  · obtain rfl : number = 34 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 34 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 41 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 41 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 42 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 42 = some _))
    exact @Walk.Act.of_from PipeKept _ _ _ fun _ => Walk.From.growing' (Walk.From.of_act (pk_connectExecute _)) pk_grow
  · obtain rfl : number = 57 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 57 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 59 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 59 = some _))
    exact @Walk.Act.of_from PipeKept _ _ _ fun _ => Walk.From.growing' (Walk.From.of_act (pk_execveExecute _)) pk_grow
  · obtain rfl : number = 61 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 61 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 62 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 62 = some _))
    exact pk_killExecute raw
  · obtain rfl : number = 117 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 117 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 119 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 119 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 158 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 158 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 218 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 218 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 228 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 228 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 230 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 230 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 231 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 231 = some _))
    exact @Walk.Act.of_from PipeKept _ _ _ fun _ => Walk.From.growing' (Walk.From.of_act (pk_exitGroupExecute _)) pk_grow
  · obtain rfl : number = 293 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 293 = some _))
    exact @Walk.Act.of_from PipeKept _ _ _ fun _ => Walk.From.returning (Walk.From.growing' (Walk.From.of_act (pk_pipeCreate _ _)) pk_grow)
  · obtain rfl : number = 302 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 302 handler found (by decide) raw ran (by decide))
  · obtain rfl : number = 318 := BitVec.eq_of_toNat_eq h
    intro _ _ _ ran
    exact PipeKept.same (Sub.CatalogFrames.catalog_pipes 318 handler found (by decide) raw ran (by decide))

/-- The call of a reply edge whose current task has a pending syscall. -/
theorem reply_call {e : Edge} {a} (d : e.decision = .reply a) {tid : Tid}
    {ref : KernelData.PendingSyscall e.before.external tid} (cur : e.before.external.current = some tid)
    (pending : e.before.external.pendingSyscall? tid = some ref) :
    ∃ c, e.call = some c ∧ c.tid = tid ∧ c.nr = (Engine.syscallNumber ref.entry.context).toNat ∧
      c.args = Engine.syscallArguments ref.entry.context := by
  obtain ⟨before, decision, after, events⟩ := e
  dsimp only at d cur pending ⊢
  subst d
  unfold Edge.call
  simp only [Option.bind_eq_bind, cur, pending, Option.bind_some, Option.pure_def]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem execute_found {k : KernelData} {number : BitVec 64} {raw answers cpu r}
    (ran : Syscalls.execute k number raw answers cpu = .ok r) : ∃ handler, catalog.lookup number = some handler := by
  unfold Syscalls.execute at ran
  split at ran
  · cases ran
  · exact ⟨_, ‹_›⟩

/-- The description at descriptor `fd` of the current task's file table is the call's file. -/
theorem callFile_of_table {e : Edge} {a} (d : e.decision = .reply a) {c : Call} {tid : Tid}
    (cur : e.before.external.current = some tid) (ctid : c.tid = tid) {table : FileTable} {entry f}
    (tab : e.before.external.currentFileTable? = some table)
    (found : table.descriptors.get? (c.args.arg1.setWidth 32).toNat = some entry)
    (opened : e.before.external.openFiles.openFiles.get? entry.openFileId = some f) :
    e.callFile c = some f := by
  simp only [KernelData.currentFileTable?, KernelData.currentTask?, cur, Option.bind_some,
    Option.bind_eq_some_iff] at tab
  obtain ⟨task, ht, hft⟩ := tab
  unfold Edge.callFile
  rw [d]
  simp only [descriptorFile?, Option.bind_eq_bind, ctid, ht, hft, found, opened, Option.bind_some]

/-- The conclusion of `PipeGrowthA` for edge `e`, pipe `id` and byte `byte`. -/
def GrowthAt (e : Edge) (id : PipeId) : Prop :=
  ∃ c f, e.call = some c ∧ (c.nr = 1 ∨ c.nr = 20) ∧ e.callFile c = some f ∧
    f.target = .pipe id ∧ (c.nr = 1 → c.args.arg3 = 1 → ReturnedOne e c)

set_option maxHeartbeats 2000000 in
/-- **Reply edges.** -/
theorem reply_growth (e : Edge) {answers} (d : e.decision = .reply answers)
    (census : ∀ c, e.call = some c → c.nr ∈ gateReplyNumbers)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (id : PipeId) (byte : UInt8) (notIn : byte ∉ pbytes e.before.external id)
    (isIn : byte ∈ pbytes e.after.external id) : GrowthAt e id := by
  rw [d] at step
  rcases reply_pipes step with kept | ⟨tid, call, r, cur, pending, ran, kept⟩
  · exact absurd (kept id byte isIn) notIn
  obtain ⟨c, hc, ctid, cnr, cargs⟩ := reply_call d cur pending
  have yes : byte ∈ pbytes r.kernel id := kept id byte isIn
  have mem := census c hc
  rw [cnr] at mem
  by_cases n1 : (Engine.syscallNumber call.entry.context).toNat = 1
  · have e1 : Engine.syscallNumber call.entry.context = 1 := BitVec.eq_of_toNat_eq n1
    rw [e1] at ran
    obtain ⟨table, entry, f, tab, found, opened, target, one⟩ := write_growth ran id byte notIn yes
    rw [← cargs] at found one
    refine ⟨c, f, hc, .inl (cnr.trans n1), callFile_of_table d cur ctid tab found opened, target,
      fun _ a3 => ?_⟩
    unfold ReturnedOne
    rw [d]
    refine ⟨r, ?_, one (by rw [a3])⟩
    rw [cnr, n1, cargs]
    exact ran
  by_cases n20 : (Engine.syscallNumber call.entry.context).toNat = 20
  · have e20 : Engine.syscallNumber call.entry.context = 20 := BitVec.eq_of_toNat_eq n20
    rw [e20] at ran
    obtain ⟨table, entry, f, tab, found, opened, target, _⟩ := writev_growth ran id byte notIn yes
    rw [← cargs] at found
    refine ⟨c, f, hc, .inr (cnr.trans n20), callFile_of_table d cur ctid tab found opened, target,
      fun h1 => ?_⟩
    rw [cnr, n20] at h1
    cases h1
  obtain ⟨handler, route⟩ := execute_found ran
  have act := @census_kept _ _ route mem n1 n20 (Engine.syscallArguments call.entry.context)
  exact absurd ((execute_pipeKept route act ran) id byte yes) notIn

end ProvableZdr.Gate.Proof.Quiet.Handlers

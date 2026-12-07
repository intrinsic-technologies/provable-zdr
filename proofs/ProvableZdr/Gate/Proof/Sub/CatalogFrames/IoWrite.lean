import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoWriteFile

/-! # Tty frames of write, writev and pwrite64 (rows 1, 20, 18)

All three rows have the empty footprint: only the tty half of `HandlerEffect`.

`write` and `writev` on a tty append to its output (`Tty.writeOutput`), so their tty half has the
premise `RawNoTtyWrite`: the descriptor's description at the start of the attempt is not a tty.
The descriptor lookup at the start of the handler (`Transfers.run_getFileTable`,
`Transfers.run_descriptorContext`) finds that description (`rawFile?`), so the dispatch on its
target (`FileOperations.write`, `FileOperations.writev`) never takes the tty branch. Stack growth
keeps the description (`rawFile_grow`), so a retried attempt keeps the premise
(`tty_growing_pre`). `pwrite64` refuses a tty (`FileOperations.pwrite`'s gap), so it needs no
premise. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

/-! ## The targets -/

set_option maxHeartbeats 4000000 in
theorem tk_pipeWrite (file opened id buffer count) :
    Walk.Act TtyKept (LinuxUser.Syscalls.Pipe.write file opened id buffer count) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_pipeWrite)

set_option maxHeartbeats 4000000 in
theorem tk_pipeVector (file opened id vector count writing) :
    Walk.Act TtyKept (LinuxUser.Syscalls.Pipe.vector file opened id vector count writing) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_pipeVector)

set_option maxHeartbeats 4000000 in
theorem tk_eventfdWrite (file opened state buffer count) :
    Walk.Act TtyKept (LinuxUser.Syscalls.Eventfd.write file opened state buffer count) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_eventfdWrite)

-- `write`'s dispatch on a description that is not a tty.
set_option maxHeartbeats 4000000 in
theorem tk_fopsWrite {k kernel : KernelData} {table : FileTable} (hk : TtyKept k kernel)
    (d : Files.DescriptorContext kernel table) (space : AddressSpace) (buffer count : BitVec 64)
    (access : Files.WriteBuffer d buffer.toNat count.toNat) (notTty : ∀ t, d.openFile.target ≠ .tty t) :
    From TtyKept k (Files.FileOperations.write d space buffer count access) := by
  unfold Files.FileOperations.write
  split
  all_goals first
    | exact (notTty _ (by assumption)).elim
    | (repeat' hwalk)

-- `writev`'s dispatch on a description that is not a tty.
set_option maxHeartbeats 4000000 in
theorem tk_fopsWritev {k kernel : KernelData} {table : FileTable} (hk : TtyKept k kernel)
    (d : Files.DescriptorContext kernel table) (space : AddressSpace) (vector : BitVec 64)
    (count : BitVec 32) (access : Files.WriteAccess d) (notTty : ∀ t, d.openFile.target ≠ .tty t) :
    From TtyKept k (Files.FileOperations.writev d space vector count access) := by
  unfold Files.FileOperations.writev
  split
  all_goals first
    | exact (notTty _ (by assumption)).elim
    | (repeat' hwalk)

/-! ## The premise across the descriptor lookup and stack growth -/

theorem rawFile_grow (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (args : RawArguments) :
    rawFile? (StackGrowth.grow k id start count perm kind) args = rawFile? k args := by
  unfold StackGrowth.grow
  split <;> rfl

/-- The description `rawFile?` finds is the one the handler's descriptor lookup finds. -/
theorem rawFile_of_lookup {k : KernelData} {table : FileTable} {raw : RawArguments}
    (found : k.currentFileTable? = some table) (d : Files.DescriptorContext k table)
    (number : d.descriptor = (raw.arg1.setWidth 32).toNat) : rawFile? k raw = some d.openFile := by
  have present := d.descriptorPresent
  rw [number] at present
  simp only [rawFile?, found, present, d.openFilePresent, Option.bind_eq_bind, Option.bind_some]

/-- Stack growth with a premise on the attempt's start that every growth keeps. -/
theorem tty_growing_pre {P : KernelData → Prop} {α : Type} {body : SysM α}
    (keep : ∀ k' id start count perm kind, P k' → P (StackGrowth.grow k' id start count perm kind))
    (hb : ∀ {ctx last : Context} {v : α}, P ctx.kernel → body.run ctx = .ok (v, last) →
      TtyKept ctx.kernel last.kernel)
    {ctx last : Context} {v : α} (p : P ctx.kernel) (ran : (growingStacks body).run ctx = .ok (v, last)) :
    TtyKept ctx.kernel last.kernel := by
  have key : ∀ k0, TtyKept k0 ctx.kernel → TtyKept k0 last.kernel := by
    intro k0 prior
    unfold growingStacks at ran
    dsimp only [StateT.run] at ran
    generalize fuelEq : ctx.answers.length + 1 = fuel at ran
    generalize stateEq : ctx.kernel = state at ran prior p
    generalize answersEq : ctx.answers = answers at ran
    clear fuelEq stateEq answersEq
    revert prior p
    induction fuel generalizing state answers with
    | zero => intro _ _; contradiction
    | succ fuel ih =>
      intro prior p
      conv at ran => lhs; whnf
      split at ran
      · dsimp only at ran
        split at ran
        · exact ih _ _ ran (TtyKept.trans prior (TtyKept.grow _ _ _ _ _ _)) (keep _ _ _ _ _ _ p)
        · contradiction
      · rename_i val mid ok
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
        exact TtyKept.trans prior (hb (last := mid) p ok)
      · contradiction
  exact key _ (TtyKept.refl _)

/-- A row with the empty footprint whose tty frame uses `RawNoTtyWrite`. -/
theorem handlerFrame_of_ttyPre {nr : Nat} {handler : Handler} (row : footprint nr = {})
    (walk : ∀ raw {ctx last : Context} {v}, RawNoTtyWrite nr raw ctx.kernel →
      (handler raw).run ctx = .ok (v, last) → TtyKept ctx.kernel last.kernel) :
    HandlerFrame nr handler := by
  intro raw _ _ _ ran
  refine ⟨fun nt => walk raw nt ran, fun _ _ _ => ?_⟩
  rw [row]
  exact ⟨fun f => absurd f (by decide), fun p => absurd p (by decide),
    fun o => absurd o (by decide), fun ne => absurd rfl ne⟩

theorem rawNoTtyWrite_grow {nr : Nat} {raw : RawArguments} (k' : KernelData) (id start count perm kind)
    (p : RawNoTtyWrite nr raw k') : RawNoTtyWrite nr raw (StackGrowth.grow k' id start count perm kind) := by
  intro which f found
  rw [rawFile_grow] at found
  exact p which f found

/-! ## The rows -/

theorem tk_write_body (raw : RawArguments) {ctx last : Context} {v : Outcome}
    (nt : RawNoTtyWrite 1 raw ctx.kernel)
    (ran : (Files.Write.execute (Files.Write.Arguments.decode raw)).run ctx = .ok (v, last)) :
    TtyKept ctx.kernel last.kernel := by
  unfold Files.Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, c1, tableRan, ran⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := Transfers.run_getFileTable tableRan
  obtain ⟨space, c2, spaceRan, ran⟩ := run_bind_ok ran
  have s2 : c2.kernel = c1.kernel := ProvableZdr.Gate.Proof.Walk.Reads.space spaceRan
  obtain ⟨d, c3, dRan, ran⟩ := run_bind_ok ran
  have s3 : c3.kernel = c2.kernel := ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ dRan
  cases d with
  | none => cases ran; rw [s3, s2]; exact TtyKept.refl _
  | some d =>
    have notTty : ∀ t, d.openFile.target ≠ .tty t :=
      nt (.inl rfl) d.openFile (rawFile_of_lookup found d (Transfers.run_descriptorContext dRan))
    dsimp only at ran
    obtain ⟨checked, c4, check, ran⟩ := run_bind_ok ran
    have s4 : c4.kernel = c3.kernel := Transfers.checkedWrite _ _ _ _ check
    cases checked <;> dsimp only at ran
    · cases ran; rw [s4, s3, s2]; exact TtyKept.refl _
    · exact tk_fopsWrite (TtyKept.refl _) d space _ _ _ notTty
        (by rw [s4, s3, s2]; exact TtyKept.refl _) ran

theorem frame_1 : HandlerFrame 1 (fun raw => growingStacks (Files.Write.execute (Files.Write.Arguments.decode raw))) :=
  handlerFrame_of_ttyPre rfl fun raw _ _ _ nt ran =>
    tty_growing_pre (P := RawNoTtyWrite 1 raw) rawNoTtyWrite_grow (tk_write_body raw) nt ran

theorem tk_writev_body (raw : RawArguments) {ctx last : Context} {v : Outcome}
    (nt : RawNoTtyWrite 20 raw ctx.kernel)
    (ran : (Files.Writev.execute (Files.Writev.Arguments.decode raw)).run ctx = .ok (v, last)) :
    TtyKept ctx.kernel last.kernel := by
  unfold Files.Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, c1, tableRan, ran⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := Transfers.run_getFileTable tableRan
  obtain ⟨space, c2, spaceRan, ran⟩ := run_bind_ok ran
  have s2 : c2.kernel = c1.kernel := ProvableZdr.Gate.Proof.Walk.Reads.space spaceRan
  obtain ⟨d, c3, dRan, ran⟩ := run_bind_ok ran
  have s3 : c3.kernel = c2.kernel := ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ dRan
  cases d with
  | none => cases ran; rw [s3, s2]; exact TtyKept.refl _
  | some d =>
    have notTty : ∀ t, d.openFile.target ≠ .tty t :=
      nt (.inr rfl) d.openFile (rawFile_of_lookup found d (Transfers.run_descriptorContext dRan))
    dsimp only at ran
    obtain ⟨checked, c4, check, ran⟩ := run_bind_ok ran
    have s4 : c4.kernel = c3.kernel := Transfers.checkedWriteVector _ _ check
    cases checked <;> dsimp only at ran
    · cases ran; rw [s4, s3, s2]; exact TtyKept.refl _
    · exact tk_fopsWritev (TtyKept.refl _) d space _ _ _ notTty
        (by rw [s4, s3, s2]; exact TtyKept.refl _) ran

theorem frame_20 : HandlerFrame 20 (fun raw => growingStacks (Files.Writev.execute (Files.Writev.Arguments.decode raw))) :=
  handlerFrame_of_ttyPre rfl fun raw _ _ _ nt ran =>
    tty_growing_pre (P := RawNoTtyWrite 20 raw) rawNoTtyWrite_grow (tk_writev_body raw) nt ran

end ProvableZdr.Gate.Proof.Sub.CatalogFrames

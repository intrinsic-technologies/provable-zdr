import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesRowsA
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesRowsB
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesRowsC
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesPrlimit
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesIoctl

/-! # The pipe table across the catalog rows whose footprint keeps it

`HandlerTables.pipes` asks a row whose footprint keeps the pipes (`(footprint nr).pipes = false`)
for `u.pipes = k.pipes` on every successful run. These rows are 8 (`lseek`), 9 (`mmap`), 10, 11,
12 (`mprotect`, `munmap`, `brk`), 16 (`ioctl`), 34 (`pause`), 41 (`socket`), 57 (`fork`),
61 (`wait4`), 62 (`kill`), 117, 119 (`setresuid`, `setresgid`), 158 (`arch_prctl`),
218 (`set_tid_address`), 228 (`clock_gettime`), 230 (`clock_nanosleep`), 302 (`prlimit64`) and
318 (`getrandom`) (`pipes_rows`).

`pipes_N` is the walk of row `N`'s catalog handler; `catalog_pipesEq` collects them, with no
premise, for every row but these:

- 9 (`mmap`) comes from its `HandlerFrame` row;
- 62 (`kill`): a caller that kills its own thread group runs `Exit.fatal`, which runs the exit
  stages at once when the group holds every task; they release the group's descriptions, so the
  pipe table can change. That needs init's survival afterwards, the premise `HandlerEffect.tables`
  gives, and comes with row 62's `HandlerFrame`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

/-- The rows whose footprint keeps the pipes. -/
theorem pipes_rows {n : Nat} (keeps : (footprint n).pipes = false) :
    n ∈ [8, 9, 10, 11, 12, 16, 34, 41, 57, 61, 62, 117, 119, 158, 218, 228, 230, 302, 318] := by
  unfold footprint at keeps
  split at keeps <;> first | decide | exact absurd keeps (by decide)

/-! ## The rows -/

theorem pipes_8 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => Files.Lseek.execute (Files.Lseek.Arguments.decode raw)) raw) :=
  act_returning (pe_lseek _)

theorem pipes_10 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => Memory.Mprotect.execute (Memory.Mprotect.Arguments.decode raw)) raw) :=
  act_returning (pe_mprotect _)

theorem pipes_11 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => Memory.Munmap.execute (Memory.Munmap.Arguments.decode raw)) raw) :=
  act_returning (pe_munmap _)

theorem pipes_12 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => Memory.Brk.execute (Memory.Brk.Arguments.decode raw)) raw) :=
  act_returning (pe_brk _)

theorem pipes_16 (raw : RawArguments) : Walk.Act PipesEq ((fun raw => growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw))) raw) :=
  pipes_growing (pe_ioctl _)

theorem pipes_34 (raw : RawArguments) : Walk.Act PipesEq ((fun _ => Pause.execute) raw) :=
  pe_pause

theorem pipes_41 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => Socket.Create.execute (Socket.Create.Arguments.decode raw)) raw) :=
  act_returning (pe_socket _)

theorem pipes_57 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun _ => Fork.execute) raw) :=
  act_returning pe_fork

theorem pipes_61 (raw : RawArguments) : Walk.Act PipesEq ((fun raw => growingStacks (Wait4.execute raw)) raw) :=
  pipes_growing (pe_wait4 _)


theorem pipes_117 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => Setresid.execute .user raw) raw) :=
  act_returning (pe_setresid _ _)

theorem pipes_119 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => Setresid.execute .group raw) raw) :=
  act_returning (pe_setresid _ _)

theorem pipes_158 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => growingStacks (ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2)) raw) :=
  act_returning (pipes_growing (pe_archPrctl _ _))

theorem pipes_218 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => SetTidAddress.execute raw.arg1) raw) :=
  act_returning (pe_setTidAddress _)

theorem pipes_228 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => growingStacks (Time.ClockGettime.execute (Time.ClockGettime.Arguments.decode raw))) raw) :=
  act_returning (pipes_growing (pe_clockGettime _))

theorem pipes_230 (raw : RawArguments) : Walk.Act PipesEq ((fun raw => growingStacks (Time.Nanosleep.execute (Time.Nanosleep.Arguments.decode raw))) raw) :=
  pipes_growing (pe_nanosleep _)

theorem pipes_302 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw))) raw) :=
  act_returning (pipes_growing (pe_prlimit64 _))

theorem pipes_318 (raw : RawArguments) : Walk.Act PipesEq ((Handler.returning fun raw => growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw))) raw) :=
  act_returning (pipes_growing (pe_getrandom _))

/-! ## The catalog -/

/-- The rows `catalog_pipesEq` leaves out. -/
def pipesPending : List Nat := [9, 62]

/-- Every successful run of a catalog handler whose footprint keeps the pipes, other than the rows
`pipesPending`, keeps the pipe table. -/
theorem catalog_pipesEq (number : BitVec 64) (handler : Handler)
    (found : catalog.lookup number = some handler) (keeps : (footprint number.toNat).pipes = false)
    (rest : number.toNat ∉ pipesPending) (raw : RawArguments) : Walk.Act PipesEq (handler raw) := by
  have mem := pipes_rows keeps
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain rfl : number = 8 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 8 = some _))
    with_reducible exact pipes_8 raw
  · with_reducible exact absurd (by rw [h]; decide) rest
  · obtain rfl : number = 10 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 10 = some _))
    with_reducible exact pipes_10 raw
  · obtain rfl : number = 11 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 11 = some _))
    with_reducible exact pipes_11 raw
  · obtain rfl : number = 12 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 12 = some _))
    with_reducible exact pipes_12 raw
  · obtain rfl : number = 16 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 16 = some _))
    with_reducible exact pipes_16 raw
  · obtain rfl : number = 34 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 34 = some _))
    with_reducible exact pipes_34 raw
  · obtain rfl : number = 41 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 41 = some _))
    with_reducible exact pipes_41 raw
  · obtain rfl : number = 57 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 57 = some _))
    with_reducible exact pipes_57 raw
  · obtain rfl : number = 61 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 61 = some _))
    with_reducible exact pipes_61 raw
  · with_reducible exact absurd (by rw [h]; decide) rest
  · obtain rfl : number = 117 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 117 = some _))
    with_reducible exact pipes_117 raw
  · obtain rfl : number = 119 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 119 = some _))
    with_reducible exact pipes_119 raw
  · obtain rfl : number = 158 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 158 = some _))
    with_reducible exact pipes_158 raw
  · obtain rfl : number = 218 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 218 = some _))
    with_reducible exact pipes_218 raw
  · obtain rfl : number = 228 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 228 = some _))
    with_reducible exact pipes_228 raw
  · obtain rfl : number = 230 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 230 = some _))
    with_reducible exact pipes_230 raw
  · obtain rfl : number = 302 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 302 = some _))
    with_reducible exact pipes_302 raw
  · obtain rfl : number = 318 := BitVec.eq_of_toNat_eq h
    obtain rfl := Option.some.inj (found.symm.trans (rfl : catalog.lookup 318 = some _))
    with_reducible exact pipes_318 raw

/-- `catalog_pipesEq` in the form of `HandlerTables.pipes`. -/
theorem catalog_pipes (number : BitVec 64) (handler : Handler)
    (found : catalog.lookup number = some handler) (rest : number.toNat ∉ pipesPending)
    (raw : RawArguments) {ctx last : Context} {out} (ran : (handler raw).run ctx = .ok (out, last)) :
    (footprint number.toNat).pipes = false → last.kernel.pipes = ctx.kernel.pipes :=
  fun keeps => catalog_pipesEq number handler found keeps rest raw ran

end ProvableZdr.Gate.Proof.Sub.CatalogFrames

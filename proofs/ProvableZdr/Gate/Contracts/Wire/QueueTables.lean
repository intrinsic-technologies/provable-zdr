import ProvableZdr.Gate.Contracts.Wire.Queue
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Socket LinuxUser.Syscalls LinuxUser.Syscalls.Socket
open Attempt

/-- A scalar read keeps both the descriptor tables and the open descriptions
they reference. A later fput can therefore find the descriptor after copyout. -/
structure ReadTables (k u : KernelData) : Prop extends SameTables k u where
  descriptors : u.fileTables = k.fileTables

theorem ReadTables.refl (k : KernelData) : ReadTables k k := ⟨.refl _,rfl⟩

theorem ReadTables.trans {k v u : KernelData} (a : ReadTables k v) (b : ReadTables v u) :
    ReadTables k u := ⟨a.toSameTables.trans b.toSameTables,b.descriptors.trans a.descriptors⟩

private theorem cowDescriptors {k u : KernelData} {id page} (copy : k.copyFilePage id page = some u) :
    u.fileTables = k.fileTables := by
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
  rfl

theorem copyToUser_readTables {k u : KernelData} {a bytes} (copy : k.copyToUser a bytes = some u) :
    ReadTables k u := by
  refine ⟨(copyToUser_frame copy).1,?_⟩
  unfold KernelData.copyToUser at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨t,_,space,_,stored,_,rfl⟩ := copy
  have go (k : KernelData) (page count) :
      (KernelData.copyFilePages.go t.space k page count).fileTables = k.fileTables := by
    induction count generalizing k page with
    | zero => rfl
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | split
      rw [ih]
      cases cow : k.copyFilePage t.space page with
      | none => rfl
      | some u => exact cowDescriptors cow
  change (k.copyFilePages t.space a bytes.length).fileTables = _
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply go

private abbrev Tables (k : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, ReadTables k ctx.kernel → op.run ctx = .ok (v,last) → ReadTables k last.kernel

private theorem seq {k α β} {op : SysM α} {f : α → SysM β} (first : Tables k op)
    (tail : ∀ v, Tables k (f v)) : Tables k (op >>= f) := by
  intro ctx last v before run
  obtain ⟨x,mid,one,two⟩ := run_bind_ok run
  exact tail x (first before one) two

private theorem ret {k α} (x : α) : Tables k (pure x) := by rintro _ _ _ before ⟨⟩; exact before

private theorem tables_of_read {k : KernelData} {α} {op : SysM α} (reads : KeepsKernel op) : Tables k op := by
  intro ctx last value before run
  rwa [reads ctx value last run]

private theorem inspect {k : KernelData} {α} {f : Context → SysM α}
    (next : ∀ ctx, ReadTables k ctx.kernel → Tables k (f ctx)) : Tables k (get >>= f) := by
  intro ctx last v before run
  exact next ctx before before run

local macro "table_step" : tactic => `(tactic|
  (try dsimp only) <;> first
  | with_reducible exact tables_of_read KeepsKernel.readAnswer
  | with_reducible apply ret
  | (solve | rintro _ _ _ before ⟨⟩ <;> exact before)
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

private theorem end_tables (k : KernelData) (addr bytes n full) : Tables k (writeUserBytesEnd addr bytes n full) := by
  have access (kind a count) : Tables k (checkUserAccess kind a count) := tables_of_read (checkUserAccess_keeps kind a count)
  have space : Tables k getAddressSpace := by unfold getAddressSpace; repeat' table_step
  have short (count reachable) : Tables k (checkShortCopyFault count reachable) := by
    unfold checkShortCopyFault; repeat' table_step
  have store {old new : KernelData} {a bs} (copy : old.copyToUser a bs = some new) (before : ReadTables k old) :
      Tables k (setKernel new) := by
    rintro _ _ _ _ ⟨⟩
    exact before.trans (copyToUser_readTables copy)
  unfold writeUserBytesEnd
  dsimp only
  split <;> (try (apply seq (access _ _ _); intro _))
  all_goals
    apply inspect; intro ctx before
    apply seq space; intro sp
    try dsimp only
    split
    · split <;> first | apply ret | (rintro _ _ _ _ ⟨⟩)
    · split
      · rintro _ _ _ _ ⟨⟩
      · split
        · rename_i copied how
          apply seq (short _ _); intro _
          exact seq (store how before) (fun _ => ret _)
        · rintro _ _ _ _ ⟨⟩

/-- One `scatterWithCount` keeps the tables a read needs, however its copy ends. -/
private theorem scatter_tables {ctx last buffers bytes count ended}
    (run : (Files.scatterWithCount buffers bytes count).run ctx = .ok (ended,last)) :
    ReadTables ctx.kernel last.kernel := by
  have loop {α β} (k : KernelData) (xs : List α) (b : β) (f : α → β → SysM (ForInStep β))
      (body : ∀ x acc, Tables k (f x acc)) : Tables k (forIn xs b f) := by
    induction xs generalizing b with
    | nil => exact ret _
    | cons x xs ih =>
      rw [List.forIn_cons]
      refine seq (body _ _) (fun next => ?_)
      cases next with
      | done => exact ret _
      | yield => apply ih
  suffices holds : Tables ctx.kernel (Files.scatterWithCount buffers bytes count) from holds (.refl _) run
  unfold Files.scatterWithCount
  repeat' first
    | with_reducible apply end_tables
    | with_reducible refine loop _ _ _ _ (fun _ _ => ?_)
    | table_step

theorem scatterWithCount_readTables {ctx last buffers bytes count ended}
    (run : (Files.scatterWithCount buffers bytes count).run ctx = .ok (ended,last)) :
    ReadTables ctx.kernel last.kernel :=
  scatter_tables run

private theorem queue_tables (k id peer q rest) : ReadTables k (queuedState k id peer q rest) :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem QueueCopied.readTables {id peer q msg it ctx last rest after}
    (h : QueueCopied id peer q msg it ctx last rest after) : ReadTables ctx.kernel after.kernel := by
  cases h with
  | copy short count copy => exact (scatter_tables copy).trans (queue_tables ..)

theorem QueueFault.readTables {id peer q msg it ctx copied last rest after}
    (h : QueueFault id peer q msg it ctx copied last rest after) : ReadTables ctx.kernel after.kernel := by
  cases h with
  | fault short zero failed =>
    have tables := scatter_tables failed
    exact tables

theorem QueueCopied.tables {id peer q msg it ctx last rest after}
    (h : QueueCopied id peer q msg it ctx last rest after) : SameTables ctx.kernel after.kernel :=
  h.readTables.toSameTables

theorem QueueFault.tables {id peer q msg it ctx copied last rest after}
    (h : QueueFault id peer q msg it ctx copied last rest after) : SameTables ctx.kernel after.kernel :=
  h.readTables.toSameTables

end ProvableZdr.Gate.Contracts.Wire

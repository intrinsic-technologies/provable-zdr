import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeReadDrain

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields Sub.CatalogFrames

/-- The descriptor selected by the read, including its original open description. -/
structure Descriptor (k : KernelData) (fd : Nat) (id : PipeId) : Prop where
  lookup : ∃ table entry opened, k.currentFileTable? = some table ∧ table.descriptors.get? fd = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some opened ∧ opened.target = .pipe id

def ReadRow (fd : Nat) (k u : KernelData) (out : Outcome) : Prop :=
  ∀ id, Changed id k u → Descriptor k fd id ∧ Taken k u out

private theorem same {fd} {k u : KernelData} {out} (eq : PipesEq k u) : ReadRow fd k u out :=
  fun id changed => (changed (pbytes_congr eq id)).elim

private theorem select {α : Type} {ctx last : Context} {out : α} {fd : Nat}
    {f : (t : FileTable) → AddressSpace → Option (Files.DescriptorContext ctx.kernel t) → SysM α}
    (ran : (do
      let table ← getFileTable
      let space ← getAddressSpace
      let d ← Files.descriptorContext? ctx.kernel table fd
      f table space d).run ctx = .ok (out,last)) :
    ∃ table space d mid, ctx.kernel.currentFileTable? = some table ∧
      (∀ actual, d = some actual → actual.descriptor = fd) ∧ mid.kernel = ctx.kernel ∧
      (f table space d).run mid = .ok (out,last) := by
  obtain ⟨table, c1, tab, ran⟩ := Walk.run_bind_ok ran
  obtain ⟨space, c2, sp, ran⟩ := Walk.run_bind_ok ran
  obtain ⟨d, mid, get, run⟩ := Walk.run_bind_ok ran
  obtain ⟨equal, tableRow⟩ := Transfers.run_getFileTable tab
  refine ⟨_, _, _, _, tableRow, ?_, (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ get).trans
    ((ProvableZdr.Gate.Proof.Walk.Reads.space sp).trans (congrArg Context.kernel equal)), run⟩
  rintro actual rfl
  exact Transfers.run_descriptorContext get

private theorem selected {k u : KernelData} {fd table out} (d : Files.DescriptorContext k table)
    {id : PipeId} (atTable : k.currentFileTable? = some table) (slot : d.descriptor = fd)
    (target : d.openFile.target = .pipe id)
    (body : ∀ j, Changed j k u → id = j ∧ Taken k u out) : ReadRow fd k u out := by
  intro j change_
  obtain ⟨rfl, took⟩ := body j change_
  exact ⟨⟨_, _, _, atTable, slot ▸ d.descriptorPresent, d.openFilePresent, target⟩, took⟩

set_option maxHeartbeats 2000000 in
theorem read (args : Files.Read.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Files.Read.execute args).run ctx = .ok (out,last)) :
    ReadRow args.descriptor.toNat ctx.kernel last.kernel out := by
  obtain ⟨table, space, d, c3, tab, fd, k3, tail⟩ := select (Transfers.run_get_bind ran)
  cases d with
  | none => cases tail; exact same (congrArg KernelData.pipes k3)
  | some d =>
    obtain ⟨choice, c4, check, run⟩ := Walk.run_bind_ok tail
    have k4 := (Transfers.checkedRead _ _ _ _ check).trans k3
    have before : PipesEq ctx.kernel c4.kernel := congrArg KernelData.pipes k4
    cases choice with
    | error _ => cases run; exact same before
    | ok access =>
      change (Files.FileOperations.read d space args.buffer args.count access).run c4 = _ at run
      unfold Files.FileOperations.read at run
      split at run <;> first
        | exact same (SinkRWArms.readFile _ _ _ _ before run)
        | exact same (SinkRWArms.readTty _ _ _ _ _ _ _ before run)
        | exact same ((SinkRWArms.eventfdRead _ _ _ _ _ run).trans before)
        | exact same ((SinkRWArms.timerfdRead _ _ _ _ _ run).trans before)
        | (apply selected d tab (fd d rfl) (by assumption)
           rw [← k4]
           exact fun _ changed => scalar _ _ _ _ _ run changed)
        | (cases run; done)
        | skip
      all_goals first
        | (split at run
           · cases run; exact same before
           · exact same ((SinkRWArms.socketReceive_pipes _ _ (k4 ▸ sockets) run).trans before))
        | exact same ((SinkRead.from_run (R := PipesEq) (by repeat' hwalk) run).trans before)

set_option maxHeartbeats 2000000 in
theorem readv (args : Files.Readv.Arguments) {ctx last : Context} {out : Outcome}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Files.Readv.execute args).run ctx = .ok (out,last)) :
    ReadRow args.descriptor.toNat ctx.kernel last.kernel out := by
  obtain ⟨table, space, d, c3, tab, fd, k3, tail⟩ := select (Transfers.run_get_bind ran)
  cases d with
  | none => cases tail; exact same (congrArg KernelData.pipes k3)
  | some d =>
    obtain ⟨choice, c4, check, run⟩ := Walk.run_bind_ok tail
    have k4 := (Transfers.checkedReadVector _ _ check).trans k3
    have before : PipesEq ctx.kernel c4.kernel := congrArg KernelData.pipes k4
    cases choice with
    | error _ => cases run; exact same before
    | ok access =>
      change (Files.FileOperations.readv d space args.vector args.count).run c4 = _ at run
      unfold Files.FileOperations.readv at run
      split at run <;> first
        | exact same (Walk.From.map _ ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferVector
            ProvableZdr.Gate.Proof.ReadTail.PreservesBuffers.regularReadv) d _ _ _) before run)
        | (apply selected d tab (fd d rfl) (by assumption)
           rw [← k4]
           exact fun _ changed => vector _ _ _ _ _ run changed)
        | exact same (((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferVector
            ProvableZdr.Gate.Proof.ReadTail.PreservesBuffers.socketVector) _ _ _ _ false
            (k4 ▸ sockets) (k4 ▸ ready) run).trans before)
        | (cases run; done)
        | exact same ((SinkRead.from_run (R := PipesEq) (by repeat' hwalk) run).trans before)

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain

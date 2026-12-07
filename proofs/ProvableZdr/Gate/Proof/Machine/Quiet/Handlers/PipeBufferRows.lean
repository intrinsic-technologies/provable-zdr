import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferReply
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeBufferTransfer
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MmapFrame
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesCatalog
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows

namespace ProvableZdr.Gate.Proof.ReadTail
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.CatalogFrames Sub.KfFields

namespace PreservesBuffers
theorem grow (k : KernelData) (id start count perm kind) :
    PreservesBuffers k (StackGrowth.grow k id start count perm kind) :=
  of_pipes (PipesEq.grow ..)

theorem create (addr : BitVec 64) (flags : BitVec 32) : Walk.Act PreservesBuffers (Pipe.create addr flags) := by
  intro ctx last out ran valid
  apply Procs.pipe_body_preserves (S := PipeBuffersValid) (owns := fun _ => True) addr flags
    (fun _ _ => trivial) ?_ ?_ ?_ valid ran
  · intro ptr bytes full c l v ok write
    exact ok.congr (SinkRead.from_run (R := PipesEq) (by repeat' hwalk) write)
  · rintro _ _ _ _ _ _ _ _ _ ok ⟨⟩
    exact ok
  · rintro id _ _ _ ok ⟨⟩
    exact ok.insert (p := {}) (by intro b h; cases h)

theorem dup2 (args : Files.Dup2.Arguments) : Walk.Act PreservesBuffers (Files.Dup2.execute args) := by
  intro ctx last _ ran valid
  rcases Installs.dup2_run args ran with same | ⟨_, _, _, _, _, _, same | ⟨_, _, rel⟩⟩
  · exact same ▸ valid
  · rw [same]; exact valid
  · exact PipeBuffersValid.of_sub (PipesSub.releaseOpenFileChecked rel) valid

end PreservesBuffers

namespace PipeBuffersValid

theorem dispatch {nr : BitVec 64} {handler : Handler} (found : catalog.lookup nr = some handler)
    (row : ∀ {s : KernelState} (_mi : MachineInv s) (raw : RawArguments) {answers cpu last out},
      (handler raw).run {kernel := s.external, answers, cpu} = .ok (out, last) →
      PreservesBuffers s.external last.kernel) : ReplyRow nr := by
  intro s raw answers cpu result mi ran valid
  exact (SinkDispatch.dispatch (R := PipeBuffersValid) (post := fun _ => True) found
    (fun body => ⟨row mi raw body valid, trivial⟩) (fun ok eq _ => ok.congr eq) ran).1

private theorem from_act {nr : BitVec 64} {handler : Handler} (found : catalog.lookup nr = some handler)
    (row : ∀ raw, Walk.Act PreservesBuffers (handler raw)) : ReplyRow nr :=
  by
    apply dispatch found
    intro s mi raw answers cpu last out ran
    exact row raw ran

theorem fixed {nr : BitVec 64} {handler : Handler} (found : catalog.lookup nr = some handler)
    (fixed : (Quiet.footprint nr.toNat).pipes = false) (done_ : nr.toNat ∉ pipesPending) : ReplyRow nr :=
  from_act found fun _ _ _ _ ran => PreservesBuffers.of_pipes (catalog_pipesEq _ _ found fixed done_ _ ran)

theorem openFile : ReplyRow 2 := from_act rfl fun _ =>
  act_returning (R := PreservesBuffers) (act_mono (R := PipesEq) (S := PreservesBuffers) (fun _ _ eq => PreservesBuffers.of_pipes eq) (pipes_growing (SinkMiscRows.open_act _)))

theorem closeFile : ReplyRow 3 := from_act rfl fun _ => act_returning (R := PreservesBuffers) (fun {_ _ _} ran ok =>
  PipeBuffersValid.of_sub (SinkWalk.close_sub _ ran) ok)

theorem mmap : ReplyRow 9 := from_act rfl fun _ => act_returning (R := PreservesBuffers) (fun {_ _ _} ran =>
  PreservesBuffers.of_pipes ((kept_mmapExecute _ ran).pipes (by decide)))

theorem dup2 : ReplyRow 33 := from_act rfl fun _ => act_returning (R := PreservesBuffers) (PreservesBuffers.dup2 _)

theorem exitGroup : ReplyRow 231 := from_act rfl fun _ =>
  act_growing (R := PreservesBuffers) PreservesBuffers.grow (fun {c _ _} ran ok =>
    of_sub (PipeExit.Rows.group c.kernel _ (PipesSub.refl _) ran) ok)

theorem pipe2 : ReplyRow 293 := from_act rfl fun _ =>
  act_returning (R := PreservesBuffers) (act_growing (R := PreservesBuffers) PreservesBuffers.grow (PreservesBuffers.create _ _))

set_option quotPrecheck false in
theorem connect : ReplyRow 42 := by
  apply dispatch (rfl : catalog.lookup 42 = some _)
  intro s mi raw answers cpu last out ran
  apply PreservesBuffers.of_pipes
  exact (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
    ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows.growing)
    ((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
      ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows.connect_body) _) mi.sockets ran

theorem kill : ReplyRow 62 := by
  apply dispatch (rfl : catalog.lookup 62 = some _)
  intro s mi raw answers cpu last out ran
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  apply PreservesBuffers.of_pipes
  exact ((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
    ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows.KillRow.raw_keeps)
    (k0 := s.external) raw ⟨rfl, ready⟩ ran).1

/-- Stack-growth retries preserve the pipe table and the source conditions of an I/O transfer. -/
theorem transfer {s : KernelState} {op : SysM Outcome} {answers cpu last out}
    (mi : MachineInv s)
    (body : ∀ {c l : Context} {v}, OnlyVsockSockets c.kernel → Files.DeliveryReady c.kernel →
      op.run c = .ok (v, l) → PreservesBuffers c.kernel l.kernel)
    (ran : (growingStacks op).run {kernel := s.external, answers, cpu} = .ok (out, last)) :
    PreservesBuffers s.external last.kernel := by
  intro valid
  let I (k : KernelData) := SinkRWRows.Grown s.external k ∧ Files.DeliveryReady k
  apply ProvableZdr.Gate.Proof.Walk.retry_exit (P := I) (Q := fun _ k => PipeBuffersValid k) _ _ _ ran
  · intro _ _ _ _ _ _ h
    exact ⟨h.1.grow _ _ _ _ _, SinkRWRows.ready_grow h.2 _ _ _ _ _⟩
  · intro c l value h run
    exact body h.1.sockets h.2 run (valid.congr h.1.pipes)
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, mi.sockets⟩,
      Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩

theorem read : ReplyRow 0 := by
  apply dispatch (rfl : catalog.lookup 0 = some _)
  intro s mi raw answers cpu last out ran
  exact transfer mi (fun sockets _ body => PreservesBuffers.readExecute _ sockets body) ran

theorem write : ReplyRow 1 := by
  apply dispatch (rfl : catalog.lookup 1 = some _)
  intro s mi raw answers cpu last out ran
  exact transfer mi (fun sockets ready body => PreservesBuffers.writeExecute _ sockets ready body) ran

end PipeBuffersValid
end ProvableZdr.Gate.Proof.ReadTail

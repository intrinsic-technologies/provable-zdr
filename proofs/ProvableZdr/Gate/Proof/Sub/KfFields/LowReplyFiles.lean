import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyCalls

namespace ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open KCur Cut.LowResume

theorem fork {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 57 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := Handler.returning fun _ => Fork.execute) rfl _ ran
  intro out last body
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  obtain ⟨kept, same⟩ := AvoidRel.fork_execute (Q := NoBytes) (fun all => (all 0).elim) inner
  exact of_layout pk (kept.prefixData pk) floor (.of_sameSpace0 same)

theorem mmap {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (site : k.current ≠ some pid1 ∨ Memory.Mmap.Arguments.decode raw =
      ⟨0x800000000000, 0x1000, 0, 0x100022, 0xffffffffffffffff, 0⟩)
    (ran : Syscalls.execute k 9 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := Handler.returning fun a => Memory.Mmap.execute (Memory.Mmap.Arguments.decode a)) rfl _ ran
  intro out last body
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  rcases site with peer | gate
  · have action := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
      ProvableZdr.Gate.Proof.PrefixSyscalls.mmapBody_peer) NoBytes k.current peer (Memory.Mmap.Arguments.decode raw)
    exact yields (Yields.of_action action) pk rfl floor inner
  · rw [gate] at inner
    rw [gate_mmap_body inner]
    exact of_layout pk pk floor (.refl _)

theorem openFile {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k) (clean : NoKvmDevice k)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := Handler.returning fun a => growingStacks (Files.Open.execute (Files.Open.Arguments.decode a))) rfl _ ran
  intro out last accepted
  obtain ⟨_, inner, _⟩ := Walk.returning_run accepted
  refine growing (I := NoKvmDevice) (fun _ _ _ _ _ _ valid _ _ => NoKvmDevice.grow valid)
    (fun data _ retry => PrefixSyscalls.openBody_grew (P := NoBytes) data retry) ?_ pk clean floor inner
  intro c last value data ordinary lower body
  obtain ⟨_, choice, _, kernel, _⟩ := Files.open_run_effect body
  rw [kernel]
  obtain ⟨_, kept, layout, _⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
    ProvableZdr.Gate.Proof.PrefixSyscalls.openEffect_avoid) (P := NoBytes) ordinary choice
  exact of_layout data (kept.prefixData data) lower layout

private theorem release_file {k u : KernelData} {id es} (pk : PrefixData k) (floor : Floor0 k)
    (released : k.releaseOpenFileCheckedE id = .ok (u, es)) : BodyResult u := by
  have spaces := (releaseOpenFile_family pk.noKvm (fun id sock h => pk.sockets id sock h) released).1
  have kept := AvoidRel.releaseOpenFileChecked (Q := NoBytes) released
  exact of_layout pk (kept.prefixData pk) floor
    (.of_sameSpace0 (by simp only [KernelData.space?, spaces]))

private theorem modified_table {k : KernelData} (pk : PrefixData k) (floor : Floor0 k)
    (id : FileTableId) (f : FileTable → FileTable) :
    PrefixData (k.modifyFileTable id f) ∧ Floor0 (k.modifyFileTable id f) :=
  ⟨(show AvoidRel NoBytes k (k.modifyFileTable id f) from .of_same).prefixData pk, floor⟩

theorem close {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := Handler.returning fun a => Files.Close.execute (Files.Close.Arguments.decode a)) rfl _ ran
  intro out last body
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  rcases Files.close_run_release _ inner with same | ⟨table, fd, file, events, released⟩
  · rw [same]; exact of_layout pk pk floor (.refl _)
  · obtain ⟨data, lower⟩ := modified_table pk floor table (·.erase fd)
    exact release_file data lower released

theorem dup2 {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 33 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := Handler.returning fun a => Files.Dup2.execute (Files.Dup2.Arguments.decode a)) rfl _ ran
  intro out last body
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  rcases Installs.dup2_run _ inner with same | ⟨table, caller, d, _, _, _, replace⟩
  · rw [same]; exact of_layout pk pk floor (.refl _)
  · obtain ⟨data, lower⟩ := modified_table pk floor caller.fileTable
      (fun x => x.insert (Files.Dup2.Arguments.decode raw).newDescriptor.toNat
        { openFileId := d.entry.openFileId, closeOnExec := false })
    rcases replace with same | ⟨released, es, release⟩
    · rw [same]; exact of_layout data data lower (.refl _)
    · exact release_file data lower release

theorem wait4 {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ran : Syscalls.execute k 61 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := fun a => growingStacks (Wait4.execute a)) rfl _ ran
  intro out last body
  refine growing_ends (P := NoBytes) (fun origin => ?_) pk rfl floor body
  unfold Wait4.execute
  repeat' first
    | with_reducible exact PrefixSyscalls.doWait_cur NoBytes k.current origin _ _ _ _ (.inr (.inr (fun _ _ => id))) (.inr (.inr (fun _ _ => id)))
    | kcur_ends_step
    | kcur_from_step

theorem socket {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (family : (Socket.Create.Arguments.decode raw).family = LinuxUser.Socket.AF_VSOCK)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := Handler.returning fun a => Socket.Create.execute (Socket.Create.Arguments.decode a)) rfl _ ran
  intro out last accepted
  obtain ⟨_, inner, _⟩ := Walk.returning_run accepted
  refine yields (P := NoBytes) (cur := k.current) (post := fun _ => True) ?_ pk rfl floor inner
  -- lean-x86: the entry point is `Socket.Create.execute` (PrefixSyscallsA's `socket` walk).
  unfold Socket.Create.execute
  refine Yields.branch _ _ _ (Yields.ret _ trivial) ?_
  refine Yields.bind_post ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
    ProvableZdr.Gate.Proof.PrefixSyscalls.sockCreate_vsock) NoBytes k.current _ family) (fun res _ => ?_)
  refine Yields.of_action ?_
  apply From.action; intro origin
  repeat' first
    | (refine (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
        ProvableZdr.Gate.Proof.PrefixSyscalls.socketInstall_set) (by assumption) (by assumption)
        (by assumption) (by assumption) _ _ _ _ _ (fun _ => by nofun))
    | with_reducible apply From.of_action (Action.limit ..)
    | with_reducible apply From.of_action (Action.reservation ..)
    | with_reducible apply From.of_action (Action.discarded (Action.orGap ..))
    | with_reducible refine From.seq (From.of_action (Action.discarded (Action.orGap ..))) (fun _ => ?_)
    | kcur_from_step

end ProvableZdr.Gate.Proof.Sub.KfFields.LowReply

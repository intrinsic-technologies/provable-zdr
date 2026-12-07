import ProvableZdr.Llama2c.Game.Cuts
import ProvableZdr.Llama2c.Musl.Stdio.OpenKernel

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Composition Musl.Stdio

/-- The release image resolves the tokenizer pathname to its read-only tmpfs inode. -/
private theorem tokenizerOpenFacts {l : Launch} {k : KernelData}
    (fs : k.fileSystem = l.initial.external.fileSystem)
    (mapped : k.hostFacts.fileIdentitiesMapped = .known true)
    (r : Open.Resources) (ptr createMode : BitVec 64)
    (path : OpenLookup.PathWord r.space k.backing ptr true) :
    Nonempty (OpenLookup.Facts k r (OpenLookup.readOnlyRequest ptr createMode) l.ports.tokenizer) := by
  obtain ⟨root, dir, rm, _, _, hr, hd, _, _, named, hm, kind, mode, _, _, tmpfs, _,
    encrypted, _, _, acl, _⟩ := l.ok.files.root
  obtain ⟨m, _, fm, reg, fileType, fileMode, _, _, _, plain, verity, dax, noAcl, mount, _⟩ :=
    l.ok.files.regular _ _ (.inr ⟨rfl, rfl⟩)
  have walk := OpenLookup.resolveReleasePath hr hd hm kind tmpfs (.inr mode) encrypted acl
    fm reg mount true named r.fsContext.currentDirectory r.credentials
  have look := OpenLookup.existingOfResolved r ptr true createMode mapped (fs ▸ fm)
    reg fileType fileMode noAcl plain verity dax (fs ▸ walk)
  refine ⟨⟨_, m, OpenLookup.prepared path createMode, look, ?_, rfl, ?_⟩⟩
  · simp only [Open.openTarget, reg]; split <;> rfl
  · intro device
    change (OpenLookup.readOnlyRequest 0).truncates device = false
    cases device <;> decide +kernel

/-- Lookup and dispatch facts at the open syscall inside tokenizer fopen. -/
theorem tokenizerFopenLookup {l : Launch} {k c v} (req : OpenEntry.Request c v)
    (room : OpenEntry.KernelRoom k (word c.args 7) true)
    (fs : k.fileSystem = l.initial.external.fileSystem) :
    OpenLookup.Ready k (callArguments v) ∧ OpenLookup.Release k (callArguments v) l.ports.tokenizer := by
  let a := callArguments v
  have path : OpenLookup.PathWord room.space k.backing a.arg1 true := by
    change OpenLookup.PathWord _ _ (callArguments v).arg1 true
    rw [req.path]
    exact room.path
  have decoded : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, show a.arg2 = _ from req.flags,
      OpenLookup.readOnlyRequest]
  have release : OpenLookup.Release k a l.ports.tokenizer := by
    intro task proc limit space table ctx _ _ _ selected _ _
    cases room.selected.symm.trans selected
    rw [decoded]
    exact tokenizerOpenFacts fs room.mapped _ _ _ path
  obtain ⟨facts⟩ := release _ _ _ _ _ _ room.current room.process room.descriptorLimit
    room.selected room.descriptors room.cwd
  -- The read-only open modifies nothing, so it reaches no ELF-interpreter gap.
  have readOnly : (Open.Arguments.decode a).toRequest.modifies = false := by
    rw [decoded]; change (OpenLookup.readOnlyRequest 0).modifies = false; decide +kernel
  refine ⟨⟨_, _, _, _, _, _, room.current, room.process, room.descriptorLimit, room.selected,
    room.descriptors, room.cwd, ?_, ?_, ?_, ?_, OpenTruncateTargets.of_no_truncate facts.noTruncate,
    OpenInterpreterNoGap.of_readOnly readOnly⟩, release⟩
  · rw [decoded]; exact OpenLookup.pathAccess room.selected path
  · intro reason; rw [facts.prepared]; intro h; cases h
  · intro p ok reason; cases facts.prepared.symm.trans ok; rw [facts.lookup]; intro h; cases h
  · intro p ok file m target reason; cases facts.prepared.symm.trans ok
    cases facts.lookup.symm.trans target; rw [facts.opened]; intro h; cases h

/-- Every accepted packet reports a modeled error or installs the tokenizer at fd 4.
    The syscall has at least one accepted packet. -/
theorem tokenizerOpenReplies {l : Launch} {k c v} (req : OpenEntry.Request c v)
    (room : OpenEntry.KernelRoom k (word c.args 7) true)
    (fs : k.fileSystem = l.initial.external.fileSystem) (cpu : CpuInfo) :
    (∀ answers, (∃ err, Syscalls.execute k (callNumber v) (callArguments v) answers cpu = .error (.input err)) ∨
      ∃ raw dst, OpenEntry.Returned k true l.ports.model l.ports.tokenizer raw dst ∧
        Syscalls.execute k (callNumber v) (callArguments v) answers cpu = .ok ⟨.returns raw, dst, []⟩) ∧
    ∃ answers raw dst, OpenEntry.Returned k true l.ports.model l.ports.tokenizer raw dst ∧
      Syscalls.execute k (callNumber v) (callArguments v) answers cpu = .ok ⟨.returns raw, dst, []⟩ := by
  obtain ⟨ready, release⟩ := tokenizerFopenLookup req room fs
  rw [req.number]
  constructor
  · intro answers
    rcases OpenLookup.every ready release room.noKvm answers cpu with rejected | ⟨raw, dst, reply, ran⟩
    · exact .inl rejected
    · exact .inr ⟨raw, dst, OpenLookup.descriptors (fd := 4) reply room.available, ran⟩
  · obtain ⟨answers, raw, dst, reply, ran⟩ := OpenLookup.someReply ready release room.noKvm cpu
    exact ⟨answers, raw, dst, OpenLookup.descriptors (fd := 4) reply room.available, ran⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine

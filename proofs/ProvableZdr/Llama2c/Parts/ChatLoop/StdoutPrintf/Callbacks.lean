import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Calls

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat.NativePrompt

/-- Translate the physical separation at a native cursor into the range
    certificate used by the two stdout callbacks. -/
theorem privateOfWritable {m ranges} (apart : Basic.Space.FilesApart m)
    (access : ∀ r ∈ ranges, Writable Img.code m r.1 r.2) :
    PrivateRanges m ranges := by
  intro r hr addr lo hi page off loc
  obtain ⟨mp, found, perm⟩ := (access r hr).2.1 (addr - r.1.toNat) (by omega)
  rw [show r.1.toNat + (addr - r.1.toNat) = addr by omega] at found
  change mp.pagePermissions.write = true at perm
  obtain ⟨pg, backed⟩ := Memory.backed_of_page_permissions (access := .write) perm
  simp only [Memory.location, AddressSpace.resolve, found, Option.bind_some, backed,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at loc
  have allowed : mp.permissions.write = true := by
    cases h : mp.kind <;> cases h' : mp.fileState <;>
      simp [AddressSpace.Mapping.pagePermissions, backed, h, h'] at perm ⊢ <;> assumption
  exact loc.1 ▸ apart addr mp pg found allowed backed

/-- All spill, errno, and FILE writes of the installed callback have
    writable mappings at entry, including the error return path. -/
theorem writerPrivate {l : Launch} {c sp} (h : PipeWrite.WriterEntry ⟨c, 1, l.ports.sink, sp, l.tid⟩)
    (apart : Basic.Space.FilesApart c.mem) : PrivateRanges c.mem (WriteRequest.footprint c) := by
  apply privateOfWritable apart
  intro r member
  rcases List.mem_append.mp member with earlier | file
  · rcases List.mem_append.mp earlier with spills | errno
    · obtain ⟨⟨i, val⟩, mem, rfl⟩ := List.mem_map.mp spills
      apply h.input.room.write i
      rintro rfl
      simp [WriteRequest.spills, WriteRequest.saved, WriteRequest.vectors] at mem
    · let regs := c.args.set 4 (⟨64, WriteRequest.linkSlot c⟩ : Value)
      have spEq : word regs 4 = WriteRequest.linkSlot c := by unfold word regs; rw [Vector.getElem_set_self]; rfl
      have fsEq : word regs 53 = word c.args 53 := by simp [regs, word]
      have norm := h.scratch.normal regs spEq fsEq
      have original {p n} (w : Writable Img.code (WriteRequest.prepared c) p n) :
          Writable Img.code c.mem p n := by
        have view := (WriteRequest.frame c).space.symm
        exact ⟨w.1, Accessible.of_space' view w.2.1, fun a ha => Apart.of_space' view (w.2.2 a ha)⟩
      simp only [WriteRequest.errnoRanges, List.mem_cons, List.not_mem_nil, or_false] at errno
      rcases errno with rfl | rfl | rfl | rfl
      · have eq : WriteRequest.linkSlot c = StackWords.slot c (14 : WriteRequest.Slot) := by
          change c.rsp - 104 - 8 = c.rsp - 112
          bv_omega
        exact eq ▸ h.input.room.write 14 (by decide)
      · exact spEq ▸ original norm.saved.1
      · exact spEq ▸ original norm.link.1
      · exact fsEq ▸ original norm.slot
  · obtain rfl := List.mem_singleton.mp file
    exact h.input.access.write

/-- The stdout buffer is already included in the incoming charge. Installing
    the iovecs changes neither the sink queue nor the stderr window. -/
theorem writerCredit {l : Launch} {c : Call}
    (target : WriteRequest.file c = stdout)
    (rep : FileRep c.mem (WriteRequest.file c) .stdout)
    (cur : c.mem.current = some l.tid)
    (stderrAway : ∀ off ∈ [40, 56], ∀ w ∈ StackWords.ranges c (WriteRequest.spills c),
      Apart c.mem (stderr + BitVec.ofNat 64 off) 8 w.1 w.2)
    (paid : Loop.pipeSpent l c.mem + (WriteRequest.count c).toNat ≤ Spec.Llama2c.outMax)
    {prior k} (elapsed : TimersExpired (WriteRequest.prepared c) prior)
    (phase : PhaseChanged prior k l.tid) :
    (Spec.Llama2c.pipeBytes {l.initial with external := k} l.ports.sink).length +
      stderrPending {l.initial with external := k} + WriteRequest.byteCount c ≤ Spec.Llama2c.outMax := by
  have fr := WriteRequest.frame c
  obtain ⟨backing, stored⟩ := fr.eq
  have timed (m n : KernelData) (t : TimersExpired m n) :
      n.current = m.current ∧ n.pipes = m.pipes := by
    induction t with
    | refl => exact ⟨rfl, rfl⟩
    | expire _ _ _ _ _ ih => exact ih
  obtain ⟨current, pipes⟩ := timed _ _ elapsed
  have mem := phase.memory (current.trans (stored ▸ cur))
  have selected := mem.1.trans elapsed.memory.1
  have back := mem.2.trans elapsed.memory.2.1
  have kPipes : k.pipes = c.mem.pipes := by
    obtain ⟨_, _, _, _, _, rfl⟩ := phase
    exact pipes.trans (by rw [stored])
  have sink : Spec.Llama2c.pipeBytes {l.initial with external := k} l.ports.sink =
      Spec.Llama2c.pipeBytes {l.initial with external := c.mem} l.ports.sink := by
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, kPipes]
  have cell (off : Nat) (h : off ∈ [40, 56]) :
      field k stderr off 64 = field c.mem stderr off 64 := by
    unfold field
    rw [Musl.memLoad_of_memory selected back]
    apply fr.load _ (stderrAway off h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  have err : stderrPending {l.initial with external := k} = Musl.Stdio.pending c.mem stderr := by
    change Musl.Stdio.pending k stderr = _
    unfold Musl.Stdio.pending
    rw [cell 40 (by decide), cell 56 (by decide)]
  rw [sink, err, WriteRequest.byteCount, WriteRequest.bufferedCount rep, target]
  change (Spec.Llama2c.pipeBytes {l.initial with external := c.mem} l.ports.sink).length +
    Musl.Stdio.pending c.mem stdout + Musl.Stdio.pending c.mem stderr + _ ≤ _ at paid
  omega

/-- The probe's four ranges include the winsize scratch window even though
    the pipe descriptor returns ENOTTY. -/
theorem probePrivate {a : Output.FirstProbe.Context} (h : Output.FirstProbe.Room a)
    (apart : Basic.Space.FilesApart a.caller.mem)
    (window : Writable Img.code a.caller.mem (a.caller.rsp - 16) 8) :
    PrivateRanges a.caller.mem (StdoutWrite.writes a.caller) := by
  apply privateOfWritable apart
  intro r hr
  simp only [StdoutWrite.writes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact h.access.writeAt 72 8 (by decide) (by decide)
  · exact window
  · exact h.access.writeAt 144 4 (by decide) (by decide)
  · exact h.spill

/-- The first-use ioctl changes the task phase and expiry state. Its child's
    physical-page exclusion follows from the same mapping and filesystem. -/
theorem probeChildPrivate {l : Launch} {c sp epoch before m child}
    (room : Output.FirstProbe.Room ⟨c, l, sp, epoch⟩)
    (apart : Basic.Space.FilesApart c.mem)
    (probed : Output.FirstProbe.Probed ⟨c, l, sp, epoch⟩ before m)
    (ch : StdoutWrite.Child c Syscalls.Errno.ENOTTY.result m child) :
    PrivateRanges child.mem (WriteRequest.footprint child) := by
  have view := (probed.prefix ch).space
  obtain ⟨prior, time, entered⟩ := probed.entered
  have eqF {a b : KernelData} (h : TimersExpired a b) : b.fileSystem = a.fileSystem := by
    induction h with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  have eqP : m.fileSystem = prior.fileSystem := by
    have changePhase := entered.trans probed.resumed
    obtain ⟨_, _, _, _, _, rfl⟩ := changePhase
    rfl
  obtain ⟨_, install⟩ := (StdoutWrite.installedFrame c).eq
  obtain ⟨_, store⟩ := (StdoutWrite.childFrame c Syscalls.Errno.ENOTTY.result m).eq
  have fs : child.mem.fileSystem = c.mem.fileSystem := by
    rw [ch.memory, store]
    exact eqP.trans ((eqF time).trans (by rw [install]))
  apply writerPrivate (l := l) (room.child before m probed child ch).1
  intro addr mp pg found wr bk
  rw [view] at found
  rw [fs]
  exact apart addr mp pg found wr bk

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

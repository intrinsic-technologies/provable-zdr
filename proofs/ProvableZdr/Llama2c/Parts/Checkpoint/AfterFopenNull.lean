import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenFrame

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenFrame

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem afterFopenNull {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFopenNullType l := by
  intro ds0 H0 a v ds ds' x y t outer o rs frame pre context regs _entry post null ret ex atY outside store physical kernel
  obtain ⟨pd, _z, _u, _i, _rsLog, _inside, _log, _runZ, _retZ, _go, hds'⟩ := ret
  obtain ⟨_k0, _hexp0, haEq⟩ := context
  have hE : a.E = heapEnv l := by rw [haEq]; rfl
  have hH : a.H = H0 := by rw [haEq]; rfl
  have hTp : a.tp = 0x418078 := by rw [haEq]; rfl
  have hOld : Mallocng.HeapWF a.E a.H := by rw [hE, hH]; exact frame.files.1.inv.1
  have hrsp : a.caller.rsp = readerSp l ds0 - 96 :=
    (congrArg (fun r => Llama2c.word r 4) pre.1.1.symm).trans regs.rsp
  have hfs : Llama2c.word a.caller.args 53 = 0x418078 :=
    (congrArg (fun r => Llama2c.word r 53) pre.1.1.symm).trans regs.fs
  have htls : memLoad a.caller.mem 0x418078 64 = 0x418078 := by
    rw [← pre.1.2]; exact frame.statics.tls.2
  have hinj : AllInjective a.caller.mem := by
    rw [← pre.1.2]; exact frame.statics.rodata.inj
  have hopenOf {fd p st} (h : descriptorFile? x.machine l.tid fd = some (pipeFile p st)) :
      ∃ id f, a.caller.mem.openFiles.openFiles.get? id = some f ∧ f.target = .pipe p := by
    simp only [descriptorFile?, Bind.bind, Option.bind] at h
    cases ht : x.machine.external.task? l.tid with
    | none => rw [ht] at h; cases h
    | some tk =>
      rw [ht] at h; dsimp only at h
      cases hft : x.machine.external.fileTable? tk.fileTable with
      | none => rw [hft] at h; cases h
      | some tbl =>
        rw [hft] at h; dsimp only at h
        cases hs : tbl.descriptors.get? fd with
        | none => rw [hs] at h; cases h
        | some e =>
          rw [hs] at h; dsimp only at h
          exact ⟨e.openFileId, pipeFile p st, by rw [← pre.1.2]; exact h, rfl⟩
  have hSrcOpen := hopenOf frame.physical.2.stdin
  have hSnkOpen := hopenOf frame.physical.2.stdout
  have fr0 := FopenRegionFrame.ofFopenNull frame.cut0 frame.statics.top hE hOld hTp hrsp hfs htls hinj hSrcOpen hSnkOpen post.2.2 null
  have fr : FopenRegionFrame l (readerSp l ds0) true x.machine.external y.machine.external := by
    rw [pre.1.2, ← store]; exact fr0
  have hpre : ds0 <+: ds' :=
    frame.prefix_.trans (by rw [hds']; exact (List.prefix_append ds pd).trans (List.prefix_append _ _))
  exact
    { ex0 := frame.ex0
      cut0 := frame.cut0
      here0 := frame.here0
      prefix_ := hpre
      ex := ex
      at_ := atY
      outside := outside
      kept := FopenRegionFrame.readerKept_of_frame frame.cut0 frame.kept fr
      files := FopenRegionFrame.exitFileTable_nil_of_frame frame.cut0 frame.files.2.1 frame.files.2.2.1 fr
      statics := FopenRegionFrame.readerStatics_of_frame frame.cut0 frame.statics fr
      kernel := kernel
      physical := physical
      allocations := True.intro }

end ProvableZdr.Llama2c.Parts.Checkpoint

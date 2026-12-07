import ProvableZdr.Gate.Proof.Machine.Quiet.ExitEffects
import ProvableZdr.Gate.Proof.Machine.Quiet.StreamWait
import ProvableZdr.Gate.Proof.Machine.Quiet.WaitFootprint
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedBoot

namespace ProvableZdr.Gate.Proof.Quiet.Retry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

/-- The source facts needed by a later user copy or unheld-driver sweep. -/
def FileEffect (k u : KernelData) : Prop :=
  FilePagesSealed k → VM.NoKvm k → Files.InodeFrame k u ∧ FilePagesSealed u ∧ VM.NoKvm u

theorem FileEffect.refl (k) : FileEffect k k := fun sealedPages free => ⟨.refl _,sealedPages,free⟩

theorem FileEffect.trans {k m u} (a : FileEffect k m) (b : FileEffect m u) : FileEffect k u := by
  intro sealedPages free
  obtain ⟨one,sealedPages,free⟩ := a sealedPages free
  obtain ⟨two,sealedPages,free⟩ := b sealedPages free
  exact ⟨one.trans two,sealedPages,free⟩

theorem FileEffect.of_release {k u} (h : OpenRelease k u) : FileEffect k u :=
  fun sealedPages free => ⟨h.inodes,h.sealed sealedPages,h.noKvm free⟩

theorem FileEffect.of_tables {k u : KernelData}
    (eq : ExitNotify.resources u = ExitNotify.resources k) : FileEffect k u := by
  apply FileEffect.of_release
  simp only [ExitNotify.resources,Prod.mk.injEq] at eq
  obtain ⟨ttys,fs,back,spaces,_,opened,vm⟩ := eq
  exact ⟨spaces,back,fs,ttys,fun old => ⟨by simpa only [opened] using old.files,
    by change u.drivers.kvm.vms.toList = []; rw [vm]; exact old.vms⟩⟩

/-- The kernel copy primitives preserve the tree and file bytes and leave the pages sealed. -/
def SealedStores : Prop := ∀ {k u}, StoreEdits k u → FilePagesSealed k → Files.InodeFrame k u ∧ FilePagesSealed u

/-- Stack growth keeps the tree, the file bytes, the seal and the absence of KVM objects when the
seal shows that the growth's kind maps no file shared. -/
def SealedGrowth : Prop := ∀ (k : KernelData) id start count perm kind,
  (FilePagesSealed k → ∀ page w, kind ≠ .sharedFile page w) → FileEffect k (StackGrowth.grow k id start count perm kind)

theorem FileEffect.store {k u} (stores : SealedStores) (h : StoreEdits k u) : FileEffect k u := by
  intro sealedPages free
  obtain ⟨frame,sealedPages⟩ := stores h sealedPages
  have mem := Procs.MemoryFrame.of_stores h
  cases mem
  exact ⟨frame,sealedPages,⟨free.files,free.vms⟩⟩

theorem fileEffect_exit {k u} (stores : SealedStores) (edits : ExitEffects.Edit k u) : FileEffect k u := by
  induction edits with
  | tables eq => exact FileEffect.of_tables eq
  | stores h => exact FileEffect.store stores h
  | release ran => exact fun sealedPages free => released_task_files sealedPages free ran
  | install layout exe input choice file sid fs back spaces opened kvm _ =>
    intro sealedPages free
    refine ⟨⟨fs, fun p used off bound => ?_⟩,
      sealed_installImage sealedPages layout exe input choice file.1 file.2 sid fs back spaces, ⟨?_, ?_⟩⟩
    · rw [back]; exact image_reads_below layout exe input choice _ file.1 file.2 (sealedPages.allocated p used) bound
    · simpa only [opened] using free.files
    · rw [kvm]; exact free.vms
  | trans _ _ a b => exact a.trans b

theorem fileEffect_stream {k u} (stores : SealedStores) (edits : Streams.Edit k u) : FileEffect k u := by
  induction edits with
  | fields h _ => exact FileEffect.of_release h
  | stores h => exact FileEffect.store stores h
  | @fatal c last pid status out ran =>
    exact fileEffect_exit stores (ExitEffects.fatal c.kernel pid status (ctx := c) (.tables rfl) ran)
  | trans _ _ a b => exact a.trans b

private theorem fileEffect_wait {k u} (stores : SealedStores) (edits : WaitEdit k u) : FileEffect k u := by
  induction edits with
  | tables eq => exact FileEffect.of_tables eq
  | stores h => exact FileEffect.store stores h
  | trans _ _ a b => exact a.trans b

private theorem heldFrames (tid t e w) {s u : KernelState} {answers es}
    (found : s.external.task? tid = some t) (ph : t.phase = .blocked e w)
    (row : (edgeFootprint ⟨s,.resume tid answers,u,es⟩).files = false)
    (stores : SealedStores) : WaitFrames FileEffect tid t e w := by
  simp only [edgeFootprint,found,Option.bind_some,Task.heldWait,ph] at row
  cases w <;> first
    | exact (pauseFrames ..).map (fileEffect_wait stores)
    | exact (sleepFrames ..).map (fileEffect_wait stores)
    | exact (childFrames ..).map (fileEffect_wait stores)
    | exact (Streams.pipeReadFrames ..).map (fileEffect_stream stores)
    | exact (Streams.pipeWriteFrames ..).map (fileEffect_stream stores)
    | exact (Streams.pipeReadvFrames ..).map (fileEffect_stream stores)
    | exact (Streams.pipeWritevFrames ..).map (fileEffect_stream stores)
    | contradiction
    | skip
  case socket sock =>
    cases sock <;> first | exact (Streams.vsockFrames ..).map (fileEffect_stream stores) | contradiction

private theorem Trace.files {k u tid t e w} (trace : Trace k u tid t e w)
    (ops : WaitFrames FileEffect tid t e w) : FileEffect k u := by
  cases trace with
  | inPlace eq before ran after =>
    have h := ops.retry
    rw [eq] at h
    rw [← before, ← after]
    exact h ran
  | selected choice before ran batch recorded released =>
    have body := ops.chosen choice ran
    have next := ops.batch _ batch
    have entered : ExitNotify.resources (Resume.started k tid t e) = ExitNotify.resources k := rfl
    have prior := FileEffect.of_tables ((congrArg ExitNotify.resources before).trans entered)
    have last := FileEffect.of_release (OpenRelease.releaseOpenFilesChecked released)
    apply ((prior.trans body).trans next).trans
    apply FileEffect.trans _ last
    cases recorded <;> exact FileEffect.of_tables rfl

/-- The frames of every wait the gate's tasks may hold keep the files (`GateWaits`). -/
theorem gateFrames (tid t e w) (stores : SealedStores) (gate : GateWait w) : WaitFrames FileEffect tid t e w := by
  cases w <;> first
    | exact (pauseFrames ..).map (fileEffect_wait stores)
    | exact (sleepFrames ..).map (fileEffect_wait stores)
    | exact (childFrames ..).map (fileEffect_wait stores)
    | exact (Streams.pipeReadFrames ..).map (fileEffect_stream stores)
    | exact (Streams.pipeWriteFrames ..).map (fileEffect_stream stores)
    | exact (Streams.pipeReadvFrames ..).map (fileEffect_stream stores)
    | exact (Streams.pipeWritevFrames ..).map (fileEffect_stream stores)
    | exact (gate : False).elim
    | skip
  case socket sock =>
    cases sock <;> first | exact (Streams.vsockFrames ..).map (fileEffect_stream stores) | exact (gate : False).elim

/-- A resume whose held wait has file-keeping frames keeps the inodes and the seal. Stack
growth and ordinary user copies are the two memory primitives. -/
theorem resumeEffect {s u : KernelState} {tid answers es}
    (growth : SealedGrowth)
    (accepted : Engine.step P s (.resume tid answers) = .next u es)
    (ops : ∀ {t e w}, s.external.task? tid = some t → t.phase = .blocked e w → WaitFrames FileEffect tid t e w)
    (sealedPages : FilePagesSealed s.external) (free : VM.NoKvm s.external) :
    Files.InodeFrame s.external u.external ∧ FilePagesSealed u.external := by
  obtain ⟨t,e,w,g,m,found,phase,grew,trace,sweep⟩ := edge accepted
  have first : FileEffect s.external g := by
    apply grew.induct_state (A := FileEffect s.external) (.refl _)
    intro k id start count region hit held
    exact held.trans (growth k id start count region.permissions region.kind
      (fun sealed => sealed.mapping_unshared hit))
  have last := first.trans (trace.files (ops found phase))
  obtain ⟨frame,sealed,nk⟩ := last sealedPages free
  rw [sweep.of_noKvm nk]
  exact ⟨frame,sealed⟩

/-- The inode projection for every resume row, including broken pipes and the final
description release. -/
theorem keptInodes {s u : KernelState} {tid answers es}
    (stores : SealedStores)
    (growth : SealedGrowth)
    (accepted : Engine.step P s (.resume tid answers) = .next u es)
    (sealedPages : FilePagesSealed s.external) (free : VM.NoKvm s.external)
    (row : (edgeFootprint ⟨s,.resume tid answers,u,es⟩).files = false) : Files.InodeFrame s.external u.external :=
  (resumeEffect growth accepted (fun found phase => heldFrames tid _ _ _ found phase row stores)
    sealedPages free).1

/-- A resume at a state whose blocked tasks hold gate waits keeps the seal. -/
theorem gateSealed {s u : KernelState} {tid answers es}
    (stores : SealedStores)
    (growth : SealedGrowth)
    (waits : GateWaits s.external)
    (accepted : Engine.step P s (.resume tid answers) = .next u es)
    (sealedPages : FilePagesSealed s.external) (free : VM.NoKvm s.external) : FilePagesSealed u.external :=
  (resumeEffect growth accepted (fun found phase => gateFrames tid _ _ _ stores (waits tid _ _ _ found phase))
    sealedPages free).2

end ProvableZdr.Gate.Proof.Quiet.Retry

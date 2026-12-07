import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.RetryHandler
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadMemory
import ProvableZdr.Gate.Proof.Files.WeightsPrivateHandler
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteKernel
import LinuxUserProofs.VM.WriteFileChoice

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files
open ProvableZdr.Gate.Contracts.Wire (ok_bind)

/-- An intermediate syscall operation reads answers or checks memory before
the operation that supplies the final outcome. -/
def WriteMethod (k : KernelData) (op : SysM Outcome) :=
  ∀ c, c.kernel = k → c.failedGrowths ≠ none → AttemptResult c (op.run c)

private theorem before {k α} {a : SysM α} {f : α → SysM Outcome} (read : ReadStep k a)
    (tail : ∀ v, WriteMethod k (f v)) : WriteMethod k (a >>= f) := by
  intro c same active
  rw [StateT.run_bind]
  have h := read c same active
  cases act : a.run c with
  | error why =>
    rw [act] at h
    exact ⟨same ▸ h.toCopyStop,h.packet⟩
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [act] at h
    rw [ok_bind]
    have t := tail v mid h.kernel h.activeGrowth
    cases r : (f v).run mid with
    | ok pair => rw [r] at t; exact t
    | error why =>
      rw [r] at t
      have stop : ReadStop mid.kernel mid why := t
      refine ⟨(same.trans h.kernel.symm) ▸ stop.toCopyStop,?_⟩
      intro sid start count rest eq
      exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (stop.packet _ _ _ _ eq)) h.length)

private theorem ret {k t} (row : k.currentTask? = some t) (safe : VM.NoKvm k) (v : BitVec 64) :
    WriteMethod k (pure (.returns v)) := fun _ same _ => ⟨t,same ▸ row,same ▸ safe⟩

private theorem effectClean {k : KernelData} {tab} (f : Write.FileTarget.Context k tab)
    (ch : Write.FileTarget.Choice k f) (safe : VM.NoKvm k) :
    VM.NoKvm (Write.effect k (.file f) ch).kernel := by
  have kept (pos count) : VM.NoKvm ((k.writeFile f.file pos (writeTransferBytes k f.toTransfer count)).removeFilePrivileges f.file f.credentials) := by
    have ok := (privconst% ProvableZdr.Gate.Proof.Files.WeightsPrivateHandler
      ProvableZdr.Gate.Proof.Files.write_no_kvm) safe f.file pos (writeTransferBytes k f.toTransfer count)
    exact ⟨ok.files,ok.vms⟩
  cases ch with
  | failedBeforeTransfer e =>
    simp only [Write.effect,ProvableZdr.Gate.Proof.Files.file_write_eq]
    split <;> exact ⟨safe.files,safe.vms⟩
  | transferred x =>
    simp only [Write.effect,ProvableZdr.Gate.Proof.Files.file_write_eq]
    split
    · exact safe
    · apply VM.noKvm_setOpenFileOffset (kept _ _)
      intro obj; rw [f.targetIsFile]; exact nofun
  | stoppedDuringTransfer x =>
    simp only [Write.effect,ProvableZdr.Gate.Proof.Files.file_write_eq]
    split
    · exact kept _ _
    · apply VM.noKvm_setOpenFileOffset (kept _ _)
      intro obj; rw [f.targetIsFile]; exact nofun

private theorem regularFinish {k t tab} (file : Write.FileTarget.Context k tab)
    (reg : WriteRegularContext k file.toTransfer)
    (mapped : k.hostFacts.fileIdentitiesMapped = .known true) (row : k.currentTask? = some t) (clean : VM.NoKvm k) :
    WriteMethod k (do
      let choice ← writeTransferChoice "write" .current k file.toTransfer file.metadata (some reg)
      Outcome.returns <$> applyEffect (Write.effect k (.file file) choice)) := by
  intro c _ _
  rw [StateT.run_bind]
  rcases VM.writeFileChoice_every reg file.metadata mapped c with ⟨err,kind,bad⟩ | ⟨choice,rest,got⟩
  · rw [bad]
    rcases kind with rfl | rfl <;> exact ⟨⟨.input _,fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
  · rw [got,ok_bind]
    have eq := ProvableZdr.Gate.Proof.Files.weights_effect_signal_view file choice
    have taskEq := congrArg Prod.fst eq
    have whoEq := congrArg (fun v => v.2.2.1) eq
    have cur : (Write.effect k (.file file) choice).kernel.currentTask? = some t := by
      change ((Write.effect k (.file file) choice).kernel.current.bind _) = _
      change (Write.effect k (.file file) choice).kernel.current = k.current at whoEq
      change (Write.effect k (.file file) choice).kernel.tasks = k.tasks at taskEq
      have tasks : (Write.effect k (.file file) choice).kernel.task? = k.task? := by funext i; simp only [KernelData.task?,taskEq]
      rw [whoEq,tasks]; exact row
    exact ⟨t,cur,effectClean file choice clean⟩

private theorem errorAnswer (k : KernelData) (e : Errno) : ReadStep k (WriteError.read e) := by
  unfold WriteError.read
  have next := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer) k
  repeat' (try dsimp only) <;> first
    | with_reducible apply ReadStep.of_pure
    | with_reducible apply ReadStep.of_invalid
    | with_reducible refine ReadStep.of_bind (ReadStep.of_invalid _) (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind next (fun _ => ?_)
    | split

private theorem ceilingStep (k : KernelData) (md : FileMetadata) : ReadStep k (WriteError.readBeforeSizeCeiling md) := by
  have next := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer) k
  have state : ReadStep k (get : SysM Context) := fun _ same active => ⟨same,active,Nat.le_refl _⟩
  -- lean-x86: the size-ceiling reply is read through `peekAnswer?`.
  have peek : ReadStep k (peekAnswer? : SysM (Option Answer)) := by
    unfold peekAnswer?; exact ReadStep.of_bind state (fun _ => ReadStep.of_pure _ _)
  unfold WriteError.readBeforeSizeCeiling
  repeat' (try dsimp only) <;> first
    | with_reducible apply ReadStep.of_pure
    | with_reducible apply ReadStep.of_invalid
    | with_reducible refine ReadStep.of_bind (ReadStep.of_invalid _) (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind state (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind peek (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind next (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind (errorAnswer k _) (fun _ => ?_)
    | split

private theorem limitStep (k : KernelData) (md : FileMetadata) (signal : ∀ c : Context, c.kernel = k →
    SendSignal.sendFileSizeSignal.run c = .ok ((),c)) : ReadStep k (WriteError.readAtFileSizeLimit md) := by
  have send : ReadStep k SendSignal.sendFileSizeSignal := by
    intro c same active; rw [signal _ same]; exact ⟨same,active,Nat.le_refl _⟩
  have state : ReadStep k (get : SysM Context) := fun _ same active => ⟨same,active,Nat.le_refl _⟩
  -- lean-x86: the file-size-limit reply is read through `peekError?`.
  have peek : ReadStep k (peekAnswer? : SysM (Option Answer)) := by
    unfold peekAnswer?; exact ReadStep.of_bind state (fun _ => ReadStep.of_pure _ _)
  have peekErr : ReadStep k (peekError? : SysM (Option Errno)) := by
    unfold peekError?
    refine ReadStep.of_bind peek (fun x => ?_)
    split <;> exact ReadStep.of_pure _ _
  unfold WriteError.readAtFileSizeLimit failAtFileSizeLimit
  repeat' (try dsimp only) <;> first
    | with_reducible apply ReadStep.of_pure
    | with_reducible apply ReadStep.of_invalid
    | with_reducible refine ReadStep.of_bind (ReadStep.of_invalid _) (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind state (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind peek (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind peekErr (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind send (fun _ => ?_)
    | with_reducible refine ReadStep.of_bind (ceilingStep k _) (fun _ => ?_)
    | split

private theorem disjoint {k : KernelData} {sp : AddressSpace} (regions : ParentRegions k)
    (found : k.space? ⟨0⟩ = some sp) (file size pos changed src n) : sourceFollowsFile sp file size pos changed src n = false := by
  unfold sourceFollowsFile
  apply Bool.and_eq_false_iff.mpr
  right
  apply List.any_eq_false.mpr
  rintro ⟨page,m⟩ member
  have mapped : sp.mapping? page = some m := by
    rw [← LinuxUserProofs.Memory.getElem?_mappings]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  have nofile := ParentBssValid.mapping_noFile (fun key rg hit => by
    rcases (regions _ found key rg hit).1 with eq | eq <;> rw [eq] <;> rfl) mapped
  cases kind : m.kind <;> simp_all [AddressSpace.BackingKind.filePage?] <;>
    cases state : m.fileState <;> simp [kind,state,AddressSpace.BackingKind.filePage?] at nofile ⊢

theorem regularWritePass {k t tab} (file : Write.FileTarget.Context k tab)
    (known : WriteKnownContext k file.toTransfer)
    (mapped : k.hostFacts.fileIdentitiesMapped = .known true)
    (seals : ∀ sz pos n, sealRefuses file.metadata.seals sz pos n = false) (regions : ParentRegions k)
    (found : k.space? ⟨0⟩ = some file.space) (row : k.currentTask? = some t)
    (parent : t.space = ⟨0⟩) (clean : VM.NoKvm k)
    (signal : ∀ c : Context, c.kernel = k → SendSignal.sendFileSizeSignal.run c = .ok ((),c)) :
    WriteMethod k (do
      if let some result ← known.refusal? "write" file.metadata file.credentials then
        return .returns result
      let regular := writeRegularContext? k file.toTransfer known
      let ch ← writeTransferChoice "write" .current k file.toTransfer file.metadata regular
      Outcome.returns <$> applyEffect (Write.effect k (.file file) ch)) := by
  have unsealed : sealRefuses file.metadata.seals known.size known.effectivePosition
      (truncatedCount file.openFile file.metadata.maxBytes.toOption file.limit known.effectivePosition file.request) = false := seals _ _ _
  have separate : known.sourceFollowsTarget = false := disjoint regions found _ _ _ _ _ _
  have access (n : Nat) := ReadStep.access (k := k) .read file.buffer n (fun t' atTask => by
    cases Option.some.inj (atTask.symm.trans row)
    rw [parent]
    exact regions.noPast _ _ _)
  unfold WriteKnownContext.refusal? writeRefusal? limitRefusal?
  by_cases past : FileSizeExceeded file.toTransfer.limit known.effectivePosition file.toTransfer.request
  · simp only [ite_eq_left past,bind_assoc,pure_bind]
    exact before (limitStep _ _ signal) (fun _ => ret row clean _)
  by_cases ceiling : (0 < file.toTransfer.request && writeMaximum file.toTransfer.openFile file.metadata.maxBytes.toOption ≤ known.effectivePosition) = true
  · simp only [past,ceiling,↓reduceIte,bind_assoc,pure_bind]
    exact before (ceilingStep _ _) (fun _ => ret row clean _)
  obtain ⟨reg,atReg⟩ : ∃ reg, writeRegularContext? k file.toTransfer known = some reg := by
    simp [writeRegularContext?,past]
  simp only [past,ceiling,↓reduceIte,pure_bind,separate,Bool.false_eq_true,atReg]
  change WriteMethod k _
  simp only [Write.FileTarget.Context.toTransfer] at unsealed ⊢
  simp only [unsealed,Bool.false_eq_true,↓reduceIte,bind_assoc,pure_bind]
  exact before (access _) (fun _ => regularFinish file reg mapped row clean)

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases

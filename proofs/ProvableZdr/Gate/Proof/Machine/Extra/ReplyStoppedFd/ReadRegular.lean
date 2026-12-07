import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadMemory
import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.LinuxLemmas.Read

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files

/-- Run the regular-file choice and copy after the destination check.
A completed copy preserves the current task and the absence of KVM objects. -/
private theorem regularTail {k : KernelData} {table : FileTable}
    (file : Read.FileTarget.Context k table) (regular : ReadRegularContext k file.toTransfer)
    (answers : List Answer) (growths cpu) (safe : VM.NoKvm k)
    (space : k.currentSpace? = some file.space) (noFile : VM.NoFilePages file.space file.buffer file.request)
    (allocated : VM.WritablePrefixAllocated k file.buffer file.request) :
    let tail : SysM Outcome := do
      let choice ← readTransferChoice "read" .current k file.toTransfer (some regular)
      Outcome.returns <$> Read.effect k (.file file) choice
    let initial : Context := ⟨k,answers,[],growths,cpu⟩
    match tail.run initial with
    | .error why => ReadStop k initial why
    | .ok (_,last) => VM.NoKvm last.kernel ∧ last.kernel.currentTask? = k.currentTask? := by
  dsimp only
  rw [StateT.run_bind]
  rcases (privconst% LinuxUserProofs.VM.ReadFile LinuxUserProofs.VM.read_choice_every)
      (growths := growths) (cpu := cpu) k file regular answers with ⟨err,noGrowth,bad⟩ | ⟨choice,rest,got⟩
  · rw [bad]
    exact ⟨⟨.input _,fun a b n r h => False.elim (noGrowth a b n r (Stop.input.inj h))⟩,
      fun a b n r h => False.elim (noGrowth a b n r (Stop.input.inj h))⟩
  · rw [got]
    dsimp only [Bind.bind,Except.bind]
    rcases (privconst% LinuxUserProofs.VM.ReadFile LinuxUserProofs.VM.read_effect_every)
        (growths := growths) (cpu := cpu) k file choice rest safe space noFile allocated with
        refused | ⟨v,k',safe',cur,ran⟩
    · simp only [StateT.run_map,refused]
      exact ⟨⟨.input _,fun a b n r h => by cases h⟩,fun a b n r h => by cases h⟩
    · simp only [StateT.run_map,ran]
      exact ⟨safe',cur⟩


/-- Classify the regular-file branch for any destination in PID 1's address
space. Stack growth is handled at the actual destination check. -/
theorem scalarFileRead {c : Context} {t : Task} {table : FileTable} {sp : AddressSpace}
    (f : FileContext c.kernel table) (b n : BitVec 64) {size pages}
    (kind : f.metadata.kind = .regular)
    (known : c.kernel.fileSystem.contents.get? f.file = some (.known size pages))
    (device : reachesDevtmpfsFile f.metadata = false)
    (tmpfs : f.metadata.fileSystemType = some .tmpfs)
    (row : c.kernel.currentTask? = some t) (parent : t.space = ⟨0⟩)
    (space : c.kernel.currentSpace? = some sp) (regions : ParentRegions c.kernel)
    (allocated : VM.WritablePrefixAllocated c.kernel b.toNat n.toNat)
    (safe : VM.NoKvm c.kernel) (events : c.events = []) (growth : c.failedGrowths ≠ none) :
    match (Read.executeFile f.toDescriptorContext sp b n).run c with
    | .error why => ReadStop c.kernel c why
    | .ok (_,last) => VM.NoKvm last.kernel ∧ last.kernel.currentTask? = c.kernel.currentTask? := by
  have found := VM.fileContext_selected f
  have notDevice : f.metadata.kind.specialDevice?.isSome = false := by rw [kind]; rfl
  have present : c.kernel.space? ⟨0⟩ = some sp := by
    simpa only [KernelData.currentSpace?,row,Option.bind_some,parent] using space
  unfold Read.executeFile
  simp only [found,gapOnDeviceNodeOrDevtmpfsFile,notDevice,device,Bool.false_eq_true,↓reduceIte,pure_bind]
  cases readable : f.openFile.readable? with
  | none => exact ⟨safe,rfl⟩
  | some canRead =>
    cases usable : transferRange? f.openFile.offset n.toNat with
    | none => exact ⟨safe,rfl⟩
    | some range =>
      let file : Read.FileTarget.Context c.kernel table :=
        {f with space := sp, buffer := b.toNat, request := n.toNat, readable := canRead.down, rangeValid := range.down}
      let reg : ReadRegularContext c.kernel file.toTransfer := ⟨size,pages,kind,known,_,rfl⟩
      have choose := (privconst% LinuxUserProofs.VM.ReadFile LinuxUserProofs.VM.selected_regular) reg
      have separate := regions.noSharedRead present reg
      dsimp only
      -- lean-x86: a tmpfs file passes the `O_DIRECT` guard (`LinuxLemmas.Read`).
      simp only [LinuxLemmas.gapOnDirectTransfer_pass "read" f (LinuxLemmas.directGuard_of_tmpfs _ tmpfs),pure_bind]
      simp only [kind,reduceBEq,Bool.false_eq_true,↓reduceIte]
      dsimp only [file] at choose
      simp only [choose,Option.any_some,separate,Bool.false_eq_true,↓reduceIte]
      rw [StateT.run_bind]
      let len := transferBound file.toTransfer.request (reg.size - file.toTransfer.position) file.toTransfer.request
      have checked := ReadStep.access .write b.toNat len (k := c.kernel) (fun v h => by
        rw [row] at h; cases h; rw [parent]; exact regions.noPast _ _ _) c rfl growth
      cases access : reg.checkDestination.run c with
      | error why =>
        change (checkUserAccess .write b.toNat len).run c = _ at access
        rwa [access] at checked
      | ok pair =>
        obtain ⟨_,mid⟩ := pair
        change (checkUserAccess .write b.toNat len).run c = _ at access
        rw [access] at checked
        have quiet := (Contracts.Reply.HandlerEvents.keepAccess _ _ _ access).trans events
        have midEq : mid = ⟨c.kernel,mid.answers,[],mid.failedGrowths,mid.cpu⟩ := by
          have hk := checked.kernel
          cases mid
          simp only at hk quiet ⊢
          rw [hk,quiet]
        have tail := regularTail file reg mid.answers mid.failedGrowths mid.cpu safe space
          (regions.noFilePages present _ _) allocated
        rw [← midEq] at tail
        let op : SysM Outcome := do
          let choice ← readTransferChoice "read" .current c.kernel file.toTransfer (some reg)
          Outcome.returns <$> Read.effect c.kernel (.file file) choice
        change match op.run mid with
          | .error why => ReadStop c.kernel c why
          | .ok (_,last) => VM.NoKvm last.kernel ∧ last.kernel.currentTask? = c.kernel.currentTask?
        change match op.run mid with
          | .error why => ReadStop c.kernel mid why
          | .ok (_,last) => VM.NoKvm last.kernel ∧ last.kernel.currentTask? = c.kernel.currentTask? at tail
        cases result : op.run mid with
        | error why =>
          rw [result] at tail
          refine ⟨tail.toCopyStop,fun a i count rest h => ?_⟩
          exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le
            (List.length_pos_iff.mpr (tail.packet a i count rest h)) checked.length)
        | ok pair => rwa [result] at tail

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases

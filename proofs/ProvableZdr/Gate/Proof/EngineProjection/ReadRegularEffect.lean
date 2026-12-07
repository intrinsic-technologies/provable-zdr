import ProvableZdr.Gate.Proof.EngineProjection.TransferPacket
import ProvableZdr.Gate.Proof.EngineProjection.ReadPrefixCopy
import LinuxUserProofs.VM.ReadFile

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.ReadFile
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files VM Extra.KernelStop

def Attempt {α : Type} (k : KernelData) (Q : α → KernelData → Prop) (a : SysM α) : Prop :=
  ∀ c, c.kernel = k → c.failedGrowths ≠ none →
    match a.run c with
    | .error why => ReadStop k c why
    | .ok (out,last) => Q out last.kernel

theorem afterRead {α β} {k : KernelData} {Q : β → KernelData → Prop} {a : SysM α} {f : α → SysM β}
    (read : ReadStep k a) (rest : ∀ x, Attempt k Q (f x)) : Attempt k Q (a >>= f) := by
  intro c kernel scope
  have h := read c kernel scope
  rw [StateT.run_bind]
  cases step : a.run c with
  | error why => simpa only [step,Bind.bind,Except.bind] using h
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [step] at h
    have tail := rest x mid h.kernel h.activeGrowth
    simp only [Bind.bind,Except.bind]
    cases ran : (f x).run mid with
    | error err =>
      rw [ran] at tail
      refine ⟨tail.toCopyStop,?_⟩
      intro id start n rem eq
      exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (tail.packet _ _ _ _ eq)) h.length)
    | ok pair =>
      obtain ⟨out,endCtx⟩ := pair
      rw [ran] at tail
      exact tail

private theorem parse {k : KernelData} {c : ReadTransferContext} (r : ReadRegularContext k c) :
    ReadStep k (readTransferChoice "read" .current k c (some r)) := by
  unfold readTransferChoice
  repeat' first
    | with_reducible exact ReadStep.of_pure _ _
    | with_reducible exact ReadStep.of_invalid _
    | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy
        ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer) _
    | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
    | (try dsimp +zetaHave only); split

open Lean.Parser.Tactic in
local macro "unfold_file_effect" : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Files.Read.Targets
    `LinuxUser.Syscalls.Files.Read.FileTarget.effect)))

/-- A known regular-file read copies only the chosen writable prefix. Its offset update
preserves the caller and every returned count fits below the restart-code range. -/
theorem effect {k : KernelData} {table tid t e} (c : Read.FileTarget.Context k table)
    (choice : Read.FileTarget.Choice k c) (addr : BitVec 64) (buf : c.buffer = addr.toNat)
    (cur : k.current = some tid) (row : k.currentTask? = some t) (vm : k.currentSpace? = some c.space)
    (regions : ReadDestination.FileRegions c.space) (allocated : MappedPagesAllocated c.space k.backing)
    (user : AddressSpace.isUserRange c.buffer c.request = true) (no : NoKvm k) :
    Attempt k (ReadResult tid t e) (Outcome.returns <$> Read.effect k (.file c) choice) := by
  intro ctx initial _
  have sid : k.space? t.space = some c.space := by simpa only [KernelData.currentSpace?,row,Option.bind_some] using vm
  have copy {reg : ReadRegularContext k c.toTransfer} {n : Nat} (hn : n ≤ reg.bound) :
      ∃ backing, k.copyToUser c.buffer (readTransferBytes k reg n) = some {k with backing} := by
    obtain ⟨lim,inside⟩ := readTransferBytes_length_le k reg hn
    have ok := ReadDestination.writes addr c.request regions vm allocated (buf ▸ user)
      (readTransferBytes k reg n) lim (buf ▸ inside)
    rw [← buf] at ok
    obtain ⟨backing,wrote⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨backing,by rw [regions.privateReadOnly.copyToUser row sid,wrote]; rfl⟩
  have normal {reg : ReadRegularContext k c.toTransfer} {n : Nat} (hn : n ≤ reg.bound) :
      Errno.restartCode? (BitVec.ofNat 64 n) = none := by
    apply restartCode?_ofNat
    have size := reg.bound_eq
    unfold transferBound at size
    omega
  have setNo (b : BackingStore) (v : Nat) :
      NoKvm (({k with backing := b} : KernelData).setOpenFileOffset c.entry.openFileId c.openFile v) :=
    VM.noKvm_setOpenFileOffset (k := {k with backing := b}) ⟨no.files,no.vms⟩ _ _ _ (by intro o; rw [c.targetIsFile]; exact nofun)
  cases choice with
  | failedBeforeTransfer err =>
    change ReadResult tid t e (.returns err.toErrno.result) ctx.kernel
    rw [initial]
    exact ⟨cur,no,row,by cases err <;> rfl⟩
  | transferred success =>
    obtain ⟨b,wrote⟩ := copy success.count.bounded
    unfold Read.effect
    unfold_file_effect
    dsimp +zetaHave only
    rw [wrote]
    exact ⟨cur,setNo b _,row,normal success.count.bounded⟩
  | stoppedDuringTransfer stopped =>
    obtain ⟨b,wrote⟩ := copy stopped.copied.property
    unfold Read.effect
    unfold_file_effect
    dsimp +zetaHave only
    rw [wrote]
    by_cases zero : stopped.copied.val = 0
    · simp only [zero,↓reduceIte]
      exact ⟨cur,⟨no.files,no.vms⟩,row,rfl⟩
    · simp only [zero,↓reduceIte]
      exact ⟨cur,setNo b _,row,normal stopped.copied.property⟩

theorem regularTail {k : KernelData} {table tid t e} (c : Read.FileTarget.Context k table)
    (reg : ReadRegularContext k c.toTransfer) (addr : BitVec 64) (buf : c.buffer = addr.toNat)
    (cur : k.current = some tid) (row : k.currentTask? = some t) (vm : k.currentSpace? = some c.space)
    (regions : ReadDestination.FileRegions c.space) (allocated : MappedPagesAllocated c.space k.backing)
    (user : AddressSpace.isUserRange c.buffer c.request = true) (no : NoKvm k) :
    Attempt k (ReadResult tid t e) (do
      reg.checkDestination
      let choice ← readTransferChoice "read" .current k c.toTransfer (some reg)
      Outcome.returns <$> Read.effect k (.file c) choice) := by
  apply afterRead
  · apply ReadStep.access
    intro task found
    cases Option.some.inj (found.symm.trans row)
    exact ReadDestination.write_pastEnd (by simpa only [KernelData.currentSpace?,row,Option.bind_some] using vm) regions _ _
  · intro _
    exact afterRead (parse reg) (fun choice => effect c choice addr buf cur row vm regions allocated user no)

end ProvableZdr.Gate.Proof.EngineProjectionCases.ReadFile

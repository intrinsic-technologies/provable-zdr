import ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
import LinuxUserProofs.Musl.Open

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
open X86 LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c

/-- A readable pathname word, including the terminating byte at offset two. -/
structure PathWord (space : AddressSpace) (backing : BackingStore) (ptr : BitVec 64) (token : Bool) : Prop where
  low : ptr.toNat + 8 ≤ AddressSpace.userAddressLimit
  slash : space.readByte? backing .read ptr.toNat = some 47
  name : space.readByte? backing .read (ptr.toNat+1) = some (if token then 116 else 109)
  nul : space.readByte? backing .read (ptr.toNat+2) = some 0
  word : space.accessiblePrefix backing .read ptr.toNat 8 = 8

private theorem valid {space backing ptr token} (h : PathWord space backing ptr token) (i : Nat) (lt : i < 8) :
    AddressSpace.isUserAddress (ptr.toNat+i) = true := by
  have low := h.low
  apply decide_eq_true
  omega

abbrev readOnlyRequest (ptr : BitVec 64) (createMode : BitVec 64 := 0) := Open.Request.build At.AT_FDCWD ptr openFlagsRO createMode

theorem prepared {k : KernelData} {r : Open.Resources} {ptr token} (h : PathWord r.space k.backing ptr token) (createMode : BitVec 64 := 0) :
    Open.prepare k r (readOnlyRequest ptr createMode) = .ready (if token then "/t" else "/m").toUTF8.toList := by
  have validFlags : (readOnlyRequest ptr createMode).flagsValid = true := by change (readOnlyRequest 0).flagsValid = true; decide +kernel
  have flags : (readOnlyRequest ptr createMode).hasUnmodeledFlags = false := by change (readOnlyRequest 0).hasUnmodeledFlags = false; decide +kernel
  have copy : copyString r.space k.backing ptr.toNat pathMax = .copied [47, if token then 116 else 109] := by
    unfold copyString pathMax
    have zero := valid h 0 (by decide)
    have one := valid h 1 (by decide)
    have two := valid h 2 (by decide)
    simp only [Nat.add_zero] at zero
    run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Files.PathCopy `LinuxUser.Syscalls.Files.copyStringLoop)
    simp only [Nat.add_zero, zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h.slash]
    run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Files.PathCopy `LinuxUser.Syscalls.Files.copyStringLoop)
    simp only [one, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h.name]
    have nonzero : (if token then 116 else 109 : UInt8) ≠ 0 := by cases token <;> decide
    simp only [nonzero, ↓reduceIte]
    run_tac Lean.Elab.Tactic.unfoldTarget (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Files.PathCopy `LinuxUser.Syscalls.Files.copyStringLoop)
    simp only [two, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h.nul]
    rfl
  have path : (readOnlyRequest ptr createMode).pathAddress = ptr.toNat := rfl
  simp only [Open.prepare, validFlags, flags, Bool.not_true, Bool.false_eq_true, ↓reduceIte, path, copyPath, copy]
  congr 1
  cases token <;> decide +kernel

theorem pathAccess {k : KernelData} {space ptr token} (sel : k.currentSpace? = some space)
    (h : PathWord space k.backing ptr token) : Musl.OpenPathAccess k space (readOnlyRequest ptr) := by
  apply Musl.OpenPathAccess.of_full_word (n := 2) sel _ h.word
  change (space.readPrefix k.backing .read ptr.toNat 4096).bytes.idxOf? 0 = some 2
  have zero := valid h 0 (by decide)
  simp only [Nat.add_zero] at zero
  rw [AddressSpace.readPrefix, ite_eq_right (by simp [zero]),h.slash]
  rw [AddressSpace.readPrefix, ite_eq_right (by simp [valid h 1 (by decide)]),h.name]
  have plusTwo : AddressSpace.isUserAddress (ptr.toNat+1+1) = true := valid h 2 (by decide)
  rw [AddressSpace.readPrefix]
  simp only [plusTwo,Bool.not_true,Bool.false_eq_true,↓reduceIte,h.nul,List.idxOf?_cons]
  cases token <;> rfl

/-- The read-only release open has a selected resource tuple, readable path,
and a modeled outcome on every lookup. -/
def Ready (k : KernelData) (a : RawArguments) : Prop :=
  ∃ task proc limit space table ctx, k.currentTask?=some task ∧ k.currentProcess?=some proc ∧
    (Open.nofileLimit proc).toOption=some limit ∧ k.currentSpace?=some space ∧ k.currentFileTable?=some table ∧
    k.currentFsContext?=some ctx ∧
    let r : Open.Resources := ⟨space,table,ctx,task.credentials,task.fileTable,limit,k.descriptorCeilingNat⟩
    let q := (Open.Arguments.decode a).toRequest
    Musl.OpenPathAccess k space q ∧ Musl.OpenNoGap k r q

theorem Ready.ofRegistry {k a} (h : Musl.OpenReady k a) : Ready k a := by
  obtain ⟨t,p,l,s,tab,fs,ht,hp,hl,hs,htab,hf,_,acc,_,gap,_,_⟩ := h
  exact ⟨t,p,l,s,tab,fs,ht,hp,hl,hs,htab,hf,acc,gap⟩

theorem readyForMode {s : KernelState} {tid body ckpt tok} (files : FilesAre s tid body ckpt tok)
    (k : KernelData) (fs : k.fileSystem = s.external.fileSystem)
    (mapped : k.hostFacts.fileIdentitiesMapped = .known true) {task proc limit space table ctx}
    (current : k.currentTask? = some task) (process : k.currentProcess? = some proc)
    (lim : (Open.nofileLimit proc).toOption = some limit) (sel : k.currentSpace? = some space)
    (tab : k.currentFileTable? = some table) (cwd : k.currentFsContext? = some ctx)
    (a : RawArguments) (flags : a.arg2 = openFlagsRO)
    (token : Bool) (word : PathWord space k.backing a.arg1 token) : Ready k a := by
  let r : Open.Resources := ⟨space,table,ctx,task.credentials,task.fileTable,limit,k.descriptorCeilingNat⟩
  let q := readOnlyRequest a.arg1 a.arg3
  let f := if token then tok else ckpt
  have copied := prepared (r := r) word a.arg3
  obtain ⟨md,found,lookup⟩ := existing files k fs mapped r a.arg1 token a.arg3
  have fi : FileIs s f (if token then tokBytes.toList else ckptBytes body) := by
    cases token
    · exact files.ckptFile
    · exact files.tokFile
  obtain ⟨_,_,known,kind,_⟩ := fi
  rw [fs] at found
  have regular : md.kind = .regular := (Option.some.inj (found.symm.trans known)) ▸ kind
  have opened : Open.openTarget k q f md = .ok (.file f,k) := by
    simp only [Open.openTarget, regular]; split <;> rfl
  have noTruncate (device : Bool) : q.truncates device = false := by
    change (readOnlyRequest 0).truncates device = false
    cases device <;> decide +kernel
  have readOnly : q.modifies = false := by
    change (readOnlyRequest 0).modifies = false
    decide +kernel
  have decoded : (Open.Arguments.decode a).toRequest = q := by
    simp only [Open.Arguments.decode,Open.Arguments.toRequest,flags,q,readOnlyRequest]
  refine ⟨task,proc,limit,space,table,ctx,current,process,lim,sel,tab,cwd,?_⟩
  change Musl.OpenPathAccess k space _ ∧ Musl.OpenNoGap k r _
  rw [decoded]
  -- The read-only open modifies nothing, so it reaches no ELF-interpreter gap.
  refine ⟨pathAccess sel word,?_,?_,?_,OpenTruncateTargets.of_no_truncate noTruncate,
    OpenInterpreterNoGap.of_readOnly readOnly⟩
  · intro reason
    rw [copied]; intro e; cases e
  · intro path ok reason
    cases copied.symm.trans ok
    rw [lookup]; intro e; cases e
  · intro path ok file m target reason
    cases copied.symm.trans ok
    cases lookup.symm.trans target
    rw [opened]; intro e; cases e

theorem ready {s : KernelState} {tid body ckpt tok} (files : FilesAre s tid body ckpt tok)
    (k : KernelData) (fs : k.fileSystem = s.external.fileSystem)
    (mapped : k.hostFacts.fileIdentitiesMapped = .known true) {task proc limit space table ctx}
    (current : k.currentTask? = some task) (process : k.currentProcess? = some proc)
    (lim : (Open.nofileLimit proc).toOption = some limit) (sel : k.currentSpace? = some space)
    (tab : k.currentFileTable? = some table) (cwd : k.currentFsContext? = some ctx)
    (a : RawArguments) (flags : a.arg2 = openFlagsRO) (mode : a.arg3 = 0)
    (token : Bool) (word : PathWord space k.backing a.arg1 token) : Ready k a := by
  have _ := mode
  exact readyForMode files k fs mapped current process lim sel tab cwd a flags token word

end ProvableZdr.Llama2c.Musl.Stdio.OpenLookup

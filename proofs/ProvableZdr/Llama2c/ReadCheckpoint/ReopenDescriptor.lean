import ProvableZdr.Llama2c.ReadCheckpoint.OpenRoom
import ProvableZdr.Llama2c.Musl.Stdio.OpenEvery
import LinuxUserProofs.Musl.Open.Proof

/-!
# The `open` bridge: from `openSpec` to the reopened checkpoint descriptor

x86proofs' `openSpec.post` describes the kernel data at the `open` syscall only as the entry's
with the task's phase changed and another backing store (`CallsKeptApart`). Its precondition
gives `OpenReady` at every backing that keeps the bytes apart from the wrapper frame
(`ReadyKeptApart`). This module carries that readiness to the syscall's kernel data and decodes
its reply with B's open lemmas (`OpenLookup.every`, `OpenLookup.descriptors`):

* `openReady_setTask`: x86proofs' `openReady_phase` for a raw `setTask` (it never uses the
  `heldWait` conditions of `PhaseChanged`, which `CallsKeptApart` does not give);
* `PathBytes`: the path bytes `"/m\0"` without the accessible-word clause of `PathWord`
  (`OpenPathAccess` only gives a disjunctive `AccessOk` at the new backing), and `release`
  over it;
* `openReturned`: every `openSpec` return from a quiet entry whose path word lies apart from the
  wrapper frame is one reply `OpenEntry.Returned` (an error with the kernel unchanged, or fd 3
  naming the checkpoint) followed by `WrapperReturned`.
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Img ProvableZdr.Llama2c.Musl.Stdio

/-- `openReady_phase` (x86proofs) for a raw phase change of the current task. -/
theorem openReady_setTask {k : KernelData} {t : Tid} {task : Task} {a : RawArguments}
    (hc : k.current = some t) (ht : k.task? t = some task) (phase : Task.Phase)
    (h : Musl.OpenReady k a) : Musl.OpenReady (k.setTask t {task with phase}) a := by
  have ct : k.currentTask? = some task := by simp [KernelData.currentTask?,hc,ht]
  let u := k.setTask t {task with phase}
  have ct' : u.currentTask? = some {task with phase} := by
    simp [u,KernelData.currentTask?,hc,task?_setTask]
  obtain ⟨task₀,proc,lim,space,table,fs,ht₀,hp,hl,hs,htab,hfs,bnd,path,alloc,gap,frame,nokvm⟩ := h
  obtain rfl := Option.some.inj (ht₀.symm.trans ct)
  have pr : u.currentProcess? = k.currentProcess? := by simp only [KernelData.currentProcess?,ct,ct']; rfl
  have sp : u.currentSpace? = k.currentSpace? := by simp only [KernelData.currentSpace?,ct,ct']; rfl
  have tb : u.currentFileTable? = k.currentFileTable? := by simp only [KernelData.currentFileTable?,ct,ct']; rfl
  have fsc : u.currentFsContext? = k.currentFsContext? := by simp only [KernelData.currentFsContext?,ct,ct']; rfl
  refine ⟨_,proc,lim,space,table,fs,ct',pr.trans hp,hl,sp.trans hs,tb.trans htab,fsc.trans hfs,bnd,?_,alloc,?_,frame,?_⟩
  · intro v m
    specialize path v m
    dsimp only at path ⊢
    split at path <;> rename_i he <;> rw [show u.backing = k.backing from rfl] <;>
      simp only [he]
    · exact path.setPhase hc ht phase
    · exact fun word => (path word).setPhase hc ht phase
  · refine ⟨gap.1,gap.2.1,?_,gap.2.2.2⟩
    intro p prep id md lookup reason
    rw [Musl.openTarget_setTask]
    have ok := gap.2.2.1 p prep id md lookup
    cases ho : Open.openTarget k (Open.Arguments.decode a).toRequest id md with
    | ok => simp [Except.map]
    | error e => exact (ok e ho).elim
  · intro p prep id md lookup target k' opened o
    rw [Musl.openTarget_setTask] at opened
    cases ho : Open.openTarget k (Open.Arguments.decode a).toRequest id md with
    | error => simp [ho, Except.map] at opened
    | ok pair =>
      obtain ⟨target₀, k₀⟩ := pair
      simp only [ho, Except.map, Except.ok.injEq, Prod.mk.injEq] at opened
      exact opened.1 ▸ nokvm p prep id md lookup target₀ k₀ ho o

/-- The pathname bytes `"/m\0"` (or `"/t\0"`), as `OpenLookup.PathWord` without its
accessible-word clause. -/
structure PathBytes (space : AddressSpace) (backing : BackingStore) (ptr : BitVec 64) (token : Bool) : Prop where
  low : ptr.toNat + 8 ≤ AddressSpace.userAddressLimit
  slash : space.readByte? backing .read ptr.toNat = some 47
  name : space.readByte? backing .read (ptr.toNat+1) = some (if token then 116 else 109)
  nul : space.readByte? backing .read (ptr.toNat+2) = some 0

theorem PathBytes.ofWord {space backing ptr token} (h : OpenLookup.PathWord space backing ptr token) :
    PathBytes space backing ptr token := ⟨h.low, h.slash, h.name, h.nul⟩

private theorem PathBytes.valid {space backing ptr token} (h : PathBytes space backing ptr token) (i : Nat)
    (lt : i < 8) : AddressSpace.isUserAddress (ptr.toNat+i) = true := by
  have low := h.low
  apply decide_eq_true
  omega

theorem PathBytes.prepared {k : KernelData} {r : Open.Resources} {ptr token} (h : PathBytes r.space k.backing ptr token)
    (createMode : BitVec 64 := 0) :
    Open.prepare k r (OpenLookup.readOnlyRequest ptr createMode) =
      .ready (if token then "/t" else "/m").toUTF8.toList := by
  have validFlags : (OpenLookup.readOnlyRequest ptr createMode).flagsValid = true := by
    change (OpenLookup.readOnlyRequest 0).flagsValid = true; decide +kernel
  have flags : (OpenLookup.readOnlyRequest ptr createMode).hasUnmodeledFlags = false := by
    change (OpenLookup.readOnlyRequest 0).hasUnmodeledFlags = false; decide +kernel
  have copy : copyString r.space k.backing ptr.toNat pathMax = .copied [47, if token then 116 else 109] := by
    unfold copyString pathMax
    have zero := h.valid 0 (by decide)
    have one := h.valid 1 (by decide)
    have two := h.valid 2 (by decide)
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
  have path : (OpenLookup.readOnlyRequest ptr createMode).pathAddress = ptr.toNat := rfl
  simp only [Open.prepare, validFlags, flags, Bool.not_true, Bool.false_eq_true, ↓reduceIte, path, copyPath, copy]
  congr 1
  cases token <;> decide +kernel

theorem PathBytes.facts {s : KernelState} {tid body ckpt tok} (files : Spec.Llama2c.FilesAre s tid body ckpt tok)
    (k : KernelData) (fs : k.fileSystem=s.external.fileSystem) (mapped : k.hostFacts.fileIdentitiesMapped=.known true)
    (r : Open.Resources) (ptr createMode : BitVec 64) (token : Bool) (bytes : PathBytes r.space k.backing ptr token) :
    Nonempty (OpenLookup.Facts k r (OpenLookup.readOnlyRequest ptr createMode) (if token then tok else ckpt)) := by
  obtain ⟨md,found,look⟩ := OpenLookup.existing files k fs mapped r ptr token createMode
  have fi : Spec.Llama2c.FileIs s (if token then tok else ckpt)
      (if token then Spec.Llama2c.tokBytes.toList else Spec.Llama2c.ckptBytes body) := by
    cases token <;> first | exact files.ckptFile | exact files.tokFile
  obtain ⟨_,_,known,kind,_⟩ := fi
  rw [fs] at found
  have reg : md.kind=.regular := (Option.some.inj (found.symm.trans known)) ▸ kind
  refine ⟨⟨_,md,bytes.prepared createMode,look,?_,rfl,?_⟩⟩
  · simp only [Open.openTarget,reg]; split <;> rfl
  · intro d; change (OpenLookup.readOnlyRequest 0).truncates d=false; cases d <;> decide +kernel

theorem PathBytes.release {s : KernelState} {tid body ckpt tok} (files : Spec.Llama2c.FilesAre s tid body ckpt tok)
    (k : KernelData) (fs : k.fileSystem=s.external.fileSystem) (mapped : k.hostFacts.fileIdentitiesMapped=.known true)
    (a : RawArguments) (flags : a.arg2=Spec.Llama2c.openFlagsRO) (token : Bool)
    (word : ∀ sp, k.currentSpace?=some sp → PathBytes sp k.backing a.arg1 token) :
    OpenLookup.Release k a (if token then tok else ckpt) := by
  intro task proc limit space table ctx _ _ _ sel _ _
  have q : (Open.Arguments.decode a).toRequest=OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode,Open.Arguments.toRequest,flags,OpenLookup.readOnlyRequest]
  rw [q]; exact PathBytes.facts files k fs mapped _ _ _ token (word _ sel)

/-- A byte readable at one backing is readable, with the same value, at a backing that gives it
the same machine byte. -/
theorem readByte?_transfer {sp : AddressSpace} {b₁ b₂ : BackingStore} {x : Nat} {v : UInt8}
    (h : sp.readByte? b₁ .read x = some v) (eq : Memory.byte sp b₂ x = Memory.byte sp b₁ x) :
    sp.readByte? b₂ .read x = some v := by
  unfold AddressSpace.readByte? at h ⊢
  unfold Memory.byte Memory.location at eq
  cases hr : sp.resolve x with
  | none => simp [hr] at h
  | some cell =>
    obtain ⟨mp, page, off⟩ := cell
    simp only [hr, Option.map_some] at h eq ⊢
    change (if mp.permissions.allows .read = true then some (b₁.read page off) else none) = some v at h
    change (if mp.permissions.allows .read = true then some (b₂.read page off) else none) = some v
    rw [eq]; exact h

/-- The syscall's kernel data in `openSpec.post` at a quiet entry: the entry's, with the current
task's phase changed and another backing. -/
theorem keptQuiet {m₀ m : KernelData} {t : Tid} {W : List Musl.Range} (h : Musl.CallsKeptApart m₀ m t id W)
    (quiet : NoArmedTimer m₀) :
    ∃ task phase, m₀.task? t = some task ∧ m = {m₀.setTask t {task with phase} with backing := m.backing} := by
  obtain ⟨⟨task, phase, k, found, times, back⟩, -⟩ := h
  have e := Musl.Stdio.CallReturn.expiry_eq (k := m₀.setTask t {task with phase}) quiet times
  exact ⟨task, phase, found, e ▸ back⟩

private theorem byteAt {k₀ k : KernelData} {ptr : BitVec 64} (low : ptr.toNat + 8 ≤ AddressSpace.userAddressLimit)
    (load : memLoad k ptr 64 = memLoad k₀ ptr 64) (i : Nat) (hi : i < 8) :
    Memory.byte (Memory.space k) k.backing (ptr.toNat + i) = Memory.byte (Memory.space k₀) k₀.backing (ptr.toNat + i) := by
  have e := memByte_of_memLoad_eq load i (by omega)
  have lim : AddressSpace.userAddressLimit < Memory.userLimit := by decide
  have nat : (ptr + BitVec.ofNat 64 i).toNat = ptr.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ptr.toNat + i < 2 ^ 64 := by unfold AddressSpace.userAddressLimit at low; omega
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt this]
  rw [memByte_kernel _ _ (by rw [nat]; omega), memByte_kernel _ _ (by rw [nat]; omega), nat] at e
  exact e

/-- A preserved machine word carries all three bytes of the release pathname to the new backing. -/
theorem PathBytes.ofLoad {k₀ k : KernelData} {sp ptr token} (h : PathBytes sp k₀.backing ptr token)
    (src : Memory.space k₀ = sp) (dst : Memory.space k = sp)
    (load : memLoad k ptr 64 = memLoad k₀ ptr 64) : PathBytes sp k.backing ptr token := by
  have tr (i : Nat) (hi : i < 8) := byteAt h.low load i hi
  rw [src, dst] at tr
  exact ⟨h.low, readByte?_transfer h.slash (by simpa using tr 0 (by decide)),
    readByte?_transfer h.name (tr 1 (by decide)), readByte?_transfer h.nul (tr 2 (by decide))⟩

/-- **Every `openSpec` return of the checkpoint reopen.** At a quiet entry with the open room
(`KernelRoom`, path `"/m"`), flags `O_RDONLY` and the path word apart from the wrapper frame, the
return has one reply: `OpenEntry.Returned` (an error with the kernel unchanged, or fd 3 naming the
checkpoint) at the syscall's kernel data, then `WrapperReturned`. -/
theorem openReturned {s₀ : KernelState} {tid body ckpt tok} (files : Spec.Llama2c.FilesAre s₀ tid body ckpt tok)
    {c : CFG.Values Value Reg.count × KernelData} {v : Regs} {m : KernelData} {o : CFG.Output Value KernelData Reg.count} {rs : List (KernelState × Decision)}
    (pre : (Musl.openSpec image.code).pre c v m) (post : (Musl.openSpec image.code).post c o rs)
    (room : OpenEntry.KernelRoom c.2 (word c.1 7) false) (fs : c.2.fileSystem = s₀.external.fileSystem)
    (quiet : NoArmedTimer c.2) (flags : word c.1 6 = 0)
    (apart : ∀ w ∈ [Musl.wrapperFrame c.1 Musl.openDepth], Apart c.2 (word c.1 7) 8 w.1 w.2) :
    ∃ (t : Tid) (task : Task) (phase : Task.Phase) (s : KernelState) (d : Decision) (value : BitVec 64) (k' : KernelData), c.2.current = some t ∧ c.2.task? t = some task ∧ rs = [(s, d)] ∧
      s.external = {c.2.setTask t {task with phase} with backing := s.external.backing} ∧
      Musl.CallsKeptApart c.2 s.external t id [Musl.wrapperFrame c.1 Musl.openDepth] ∧
      OpenEntry.Returned s.external false ckpt tok value k' ∧
      Musl.WrapperReturned c.1 c.2 Musl.openDepth (Musl.openResult value) k' t o := by
  obtain ⟨rfl, rfl, -, -, readyKept⟩ := pre
  obtain ⟨t, s, d, value, k', cur, before, call, rest⟩ := post.1
  obtain ⟨task, phase, found, hs⟩ := keptQuiet before quiet
  have loads := before.2
  let b := s.external.backing
  let k₀ : KernelData := {c.2 with backing := b}
  have sp₀ : (c.2.setTask t {task with phase}).currentSpace? = c.2.currentSpace? :=
    currentSpace_setTask_of_found _ t task _ found rfl
  have spS : s.external.currentSpace? = c.2.currentSpace? := by rw [hs]; exact sp₀
  have kept : Musl.KeptApart c.2 k₀ [Musl.wrapperFrame c.1 Musl.openDepth] := by
    refine ⟨⟨b, rfl⟩, fun a low ap => ?_⟩
    rw [Musl.memLoad_of_memory (b := k₀) (a := s.external) spS.symm rfl]
    exact loads a low ap
  have ready₀ := readyKept k₀ kept
  have ready : Musl.OpenReady s.external (Musl.openArguments c.1) := by
    have h := openReady_setTask (k := k₀) cur found phase ready₀
    rw [hs]; exact h
  -- The path bytes at the syscall's backing.
  have path := room.path
  have low := path.low
  have load : memLoad s.external (word c.1 7) 64 = memLoad c.2 (word c.1 7) 64 :=
    loads _ (by unfold AddressSpace.userAddressLimit at low; unfold Memory.userLimit; omega) apart
  have spaceS : Memory.space s.external = room.space := by simp only [Memory.space, spS, room.selected, Option.getD_some]
  have spaceC : Memory.space c.2 = room.space := by simp only [Memory.space, room.selected, Option.getD_some]
  have bytes := (PathBytes.ofWord path).ofLoad spaceC spaceS load
  have flagsRO : (Musl.openArguments c.1).arg2 = Spec.Llama2c.openFlagsRO := by
    change BitVec.signExtend 64 ((c.1[6].get 64).setWidth 32 ||| OpenFlags.O_LARGEFILE) = _
    have f : c.1[6].get 64 = 0 := flags
    rw [f]; decide
  have rel := PathBytes.release files s.external (by rw [hs]; exact fs) (by rw [hs]; exact room.mapped)
    (Musl.openArguments c.1) flagsRO false (fun sp sel => by
      obtain rfl := Option.some.inj (sel.symm.trans (spS.trans room.selected)); exact bytes)
  have nk : NoKvm s.external := by rw [hs]; exact ⟨room.noKvm.files, room.noKvm.vms⟩
  obtain ⟨a, rfl, -, answers, -, ran⟩ := call
  rcases OpenLookup.every (OpenLookup.Ready.ofRegistry ready) rel nk answers profileCpu with ⟨e, bad⟩ | ⟨value', dst, reply, ran'⟩
  · rw [ran] at bad; cases bad
  rw [ran] at ran'
  cases ran'
  have ct : c.2.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
  have ct' : (c.2.setTask t {task with phase}).currentTask? = some {task with phase} := by
    simp [KernelData.currentTask?, cur, task?_setTask]
  have tbl : (c.2.setTask t {task with phase}).currentFileTable? = c.2.currentFileTable? := by
    simp only [KernelData.currentFileTable?, ct, ct']; rfl
  have avail : OpenLookup.Available s.external 3 := by
    rw [hs]; exact fun tab found' => room.available tab (tbl.symm.trans found')
  have ret := OpenLookup.descriptors reply avail
  rcases rest with ⟨cl, -⟩ | ⟨-, hrs, wr⟩
  · have f : c.1[6].get 64 = 0 := flags
    have := cl.1
    simp only [Musl.openFlags, f] at this
    exact absurd this (by decide)
  exact ⟨t, task, phase, s, d, value, k', cur, found, hrs, hs, before, ret, wr⟩

end ProvableZdr.Llama2c.ReadCheckpoint

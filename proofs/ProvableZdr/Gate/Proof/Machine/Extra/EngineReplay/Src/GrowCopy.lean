import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.GrowRetry
import LinuxUserProofs.Process.ReadonlyFilePair
import LinuxUserProofs.Process.KernelAccessPair
import LinuxUserProofs.VM.Poll

/-! # Paired copies to user memory, through the stack growth check

`read` and `readv` copy to user memory. Each copy runs the access check for writing, then
`copyToUser`. `writeUser_step` pairs one copy on two machines whose address spaces are related
page for page: the check by `WriteCopy.checkUserAccess_at` (a growth restarts the call on both),
the store by `ChildSpace.copyToUser`. `scatter_step` pairs the copy loop of a `readv`.

No access fact of either machine is an input. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM
open WriteCopy (Step failures)

/-- Kernels that some copies reach from `j` and `s`: renamed backing stores, both allocation
cursors where they started. -/
def CopyPair (rho : PageRenaming) (a b : AddressSpace) (j s kj ks : KernelData) : Prop :=
  ∃ jb sb, kj = {j with backing := jb} ∧ ks = {s with backing := sb} ∧ ChildSpace rho a b jb sb ∧
    jb.nextPage = j.backing.nextPage ∧ sb.nextPage = s.backing.nextPage

theorem CopyPair.start {rho a b} {j s : KernelData} (pages : ChildSpace rho a b j.backing s.backing) :
    CopyPair rho a b j s j s :=
  ⟨j.backing,s.backing,rfl,rfl,pages,rfl,rfl⟩

/-- The fixed lookups of the copies: tasks, spaces, the standalone file regions and the limits
the growth check reads. -/
structure CopyFrame (rho : PageRenaming) (a b : AddressSpace) (j s : KernelData) (jt st : Task) : Prop where
  ja : MappedPagesAllocated a j.backing
  sa : MappedPagesAllocated b s.backing
  jtask : j.currentTask? = some jt
  stask : s.currentTask? = some st
  jspace : j.space? jt.space = some a
  sspace : s.space? st.space = some b
  files : PrivateFilesReadOnly b
  limits : (j.limits? jt).getD {} = (s.limits? st).getD {}
  minimum : j.mmapMinAddrAtLeast = s.mmapMinAddrAtLeast
  gap : j.stackGuardGap = s.stackGuardGap

private theorem bindOk {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private theorem allocKept {sp : AddressSpace} {old new : BackingStore} (ok : MappedPagesAllocated sp old)
    (cursor : new.nextPage = old.nextPage) : MappedPagesAllocated sp new := by
  intro v m id mapped backed
  simpa only [BackingStore.allocated,cursor] using ok v m id mapped backed

/-- The copy after its access check. -/
private def copyTail (address : BitVec 64) (bytes : List UInt8) (count : Nat) (checkFullRange : Bool) :
    SysM CopyEnd := do
  let kernel := (← get).kernel
  let space ← getAddressSpace
  if address.toNat > Memory.Range.taskSize ||
      (checkFullRange && !AddressSpace.isUserRange address.toNat bytes.length) then
    if count != 0 then throw (.input .invalid)
    return .memoryFault
  let bounded := min bytes.length (Memory.Range.taskSize - address.toNat)
  if count > bounded then
    throw (.input .invalid)
  let some copied := kernel.copyToUser address.toNat (bytes.take count)
    | throw (.input .invalid)
  let reachable := space.accessiblePrefix kernel.backing .write address.toNat bounded
  checkShortCopyFault count reachable
  setKernel copied
  return if count == bytes.length then .completed
    else if count < reachable then .environmentFault else .memoryFault

-- lean-x86: the copy is `writeUserBytesEnd`, which says how it ended (`CopyEnd`);
-- `writeUserBytesWithCount` compares that end with `.completed`.
private theorem writeEnd_eq (address : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    writeUserBytesEnd address bytes count full =
      if address.toNat ≤ Memory.Range.taskSize &&
          (!full || AddressSpace.isUserRange address.toNat bytes.length) then
        checkUserAccess .write address.toNat (min bytes.length (Memory.Range.taskSize - address.toNat)) >>=
          fun _ => copyTail address bytes count full
      else copyTail address bytes count full := by
  unfold writeUserBytesEnd copyTail
  split <;> rfl

/-- Normal form of the copy after its check. -/
private theorem copyTail_run {k : KernelData} {space : AddressSpace} (selected : k.currentSpace? = some space)
    (address : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool)
    (answers : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (copyTail address bytes count full).run ⟨k,answers,[],g,cpu⟩ =
      if address.toNat > Memory.Range.taskSize ||
          (full && !AddressSpace.isUserRange address.toNat bytes.length) then
        if count != 0 then .error (.input .invalid) else .ok (.memoryFault,⟨k,answers,[],g,cpu⟩)
      else if count > min bytes.length (Memory.Range.taskSize - address.toNat) then .error (.input .invalid)
      else match k.copyToUser address.toNat (bytes.take count) with
        | none => .error (.input .invalid)
        | some written =>
          match shortFault count (space.accessiblePrefix k.backing .write address.toNat
              (min bytes.length (Memory.Range.taskSize - address.toNat))) answers with
          | .error err => .error (.input err)
          | .ok rest => .ok (if count == bytes.length then .completed
              else if count < space.accessiblePrefix k.backing .write address.toNat
                (min bytes.length (Memory.Range.taskSize - address.toNat)) then .environmentFault
              else .memoryFault,⟨written,rest,[],g,cpu⟩) := by
  let ctx : Context := ⟨k,answers,[],g,cpu⟩
  have spaceRun : getAddressSpace.run ctx = .ok (space,ctx) := by
    simp [getAddressSpace,ctx,StateT.run_bind,selected]; rfl
  change (copyTail address bytes count full).run ctx = _
  by_cases out : (decide (address.toNat > Memory.Range.taskSize) ||
      (full && !AddressSpace.isUserRange address.toNat bytes.length)) = true
  · rw [ite_eq_left out]
    by_cases zero : count = 0
    · subst zero
      simp only [copyTail,out,ite_true,StateT.run_bind,StateT.run_get,pure_bind,spaceRun,bindOk,
        bne_self_eq_false,Bool.false_eq_true,ite_false]
      rfl
    · simp only [copyTail,out,ite_true,StateT.run_bind,StateT.run_get,pure_bind,spaceRun,bindOk,zero,
        bne_iff_ne,ne_eq,not_false_eq_true]
      rfl
  · rw [ite_eq_right out]
    by_cases over : count > min bytes.length (Memory.Range.taskSize - address.toNat)
    · rw [ite_eq_left over]
      simp only [copyTail,out,over,ite_true,StateT.run_bind,StateT.run_get,pure_bind,spaceRun,bindOk,
        Bool.false_eq_true,ite_false]
      rfl
    · rw [ite_eq_right over]
      simp only [copyTail,out,over,StateT.run_bind,StateT.run_get,pure_bind,spaceRun,bindOk,
        show ctx.kernel = k from rfl,Bool.false_eq_true,ite_false]
      cases store : k.copyToUser address.toNat (bytes.take count) with
      | none => rfl
      | some written =>
        change ((checkShortCopyFault count (space.accessiblePrefix k.backing .write address.toNat
          (min bytes.length (Memory.Range.taskSize - address.toNat))) >>= _).run ctx) = _
        rw [StateT.run_bind]
        simp only [StateT.run,ctx,checkShortCopyFault_run]
        cases fault : shortFault count (space.accessiblePrefix k.backing .write address.toNat
          (min bytes.length (Memory.Range.taskSize - address.toNat))) answers <;> rfl

private theorem shortFault_quiet {count reachable : Nat} {answers : List Answer} {err : ReplyError}
    (fault : shortFault count reachable answers = .error err) (a b c d) : err ≠ .grewStack a b c d := by
  rintro rfl
  unfold shortFault at fault
  split at fault
  · split at fault
    · cases fault
    · split at fault <;> cases fault
    · cases fault
  · cases fault

/-- **One copy to user memory, paired, with how it ended.** The access check is paired by the page
relation, and a growth restarts the call on both machines. The store writes the same bytes through
renamed pages and takes the same short-copy answer, so both copies end the same way. -/
theorem writeEnd_step {rho a b} {j s kj ks : KernelData} {jt st : Task} {cpu : CpuInfo}
    (frame : CopyFrame rho a b j s jt st) (rel : CopyPair rho a b j s kj ks)
    (address : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool)
    (answers : List Answer) («ends» : List Nat) :
    Step jt.space st.space cpu (fun x y kj' ks' => x = y ∧ CopyPair rho a b j s kj' ks')
      ((writeUserBytesEnd address bytes count full).run ⟨kj,answers,[],failures jt.space «ends»,cpu⟩)
      ((writeUserBytesEnd address bytes count full).run ⟨ks,answers,[],failures st.space «ends»,cpu⟩) := by
  obtain ⟨jb,sb,rfl,rfl,pages,jc,sc⟩ := rel
  let kj : KernelData := {j with backing := jb}
  let ks : KernelData := {s with backing := sb}
  have jtask : kj.currentTask? = some jt := frame.jtask
  have stask : ks.currentTask? = some st := frame.stask
  have jspace : kj.space? jt.space = some a := frame.jspace
  have sspace : ks.space? st.space = some b := frame.sspace
  have jsel : kj.currentSpace? = some a := by simp only [KernelData.currentSpace?,jtask,Option.bind_some,jspace]
  have ssel : ks.currentSpace? = some b := by simp only [KernelData.currentSpace?,stask,Option.bind_some,sspace]
  have ja : MappedPagesAllocated a kj.backing := allocKept frame.ja jc
  have sa : MappedPagesAllocated b ks.backing := allocKept frame.sa sc
  have pages' : ChildSpace rho a b kj.backing ks.backing := pages
  have tail (rest : List Answer) (now : List Nat) :
      Step jt.space st.space cpu (fun x y kj' ks' => x = y ∧ CopyPair rho a b j s kj' ks')
        ((copyTail address bytes count full).run ⟨kj,rest,[],failures jt.space now,cpu⟩)
        ((copyTail address bytes count full).run ⟨ks,rest,[],failures st.space now,cpu⟩) := by
    rw [copyTail_run jsel,copyTail_run ssel]
    by_cases out : (decide (address.toNat > Memory.Range.taskSize) ||
        (full && !AddressSpace.isUserRange address.toNat bytes.length)) = true
    · simp only [out,↓reduceIte]
      by_cases zero : (count != 0) = true
      · simp only [zero]
        exact .refused _ _ (fun _ _ _ _ => nofun)
      · simp only [zero,↓reduceIte]
        exact .both _ _ _ _ now _ ⟨rfl,jb,sb,rfl,rfl,pages,jc,sc⟩
    · simp only [out,↓reduceIte]
      by_cases over : count > min bytes.length (Memory.Range.taskSize - address.toNat)
      · simp only [over,↓reduceIte]
        exact .refused _ _ (fun _ _ _ _ => nofun)
      · simp only [over,↓reduceIte]
        have paired := pages'.copyToUser frame.files ja sa jtask stask jspace sspace address.toNat
          (bytes.take count)
        rw [← pages'.accessiblePrefix ja sa .write address.toNat
          (min bytes.length (Memory.Range.taskSize - address.toNat))]
        cases jcopy : kj.copyToUser address.toNat (bytes.take count) with
        | none => exact .refused _ _ (fun _ _ _ _ => nofun)
        | some jw =>
          cases scopy : ks.copyToUser address.toNat (bytes.take count) with
          | none => rw [jcopy,scopy] at paired; cases paired
          | some sw =>
            rw [jcopy,scopy] at paired
            obtain ⟨jshape,sshape,related⟩ := Option.rel_some_some.mp paired
            have cursor {k : KernelData} {t sp} (task : k.currentTask? = some t)
                (space : k.space? t.space = some sp) (readOnly : PrivateFilesReadOnly sp) {u}
                (copy : k.copyToUser address.toNat (bytes.take count) = some u) :
                u.backing.nextPage = k.backing.nextPage := by
              rw [readOnly.copyToUser task space] at copy
              obtain ⟨_,stored,rfl⟩ := Option.map_eq_some_iff.mp copy
              exact writeBytes_nextPage stored
            have cj := cursor jtask jspace (by simpa only [PrivateFilesReadOnly,pages.regions] using frame.files) jcopy
            have cs := cursor stask sspace frame.files scopy
            dsimp only
            cases fault : shortFault count (a.accessiblePrefix kj.backing .write address.toNat
                (min bytes.length (Memory.Range.taskSize - address.toNat))) rest with
            | error err => exact .refused _ _ (fun x y z w eq => shortFault_quiet fault x y z w (Stop.input.inj eq))
            | ok left =>
              exact .both _ _ _ _ now left ⟨rfl,jw.backing,sw.backing,jshape,sshape,related,cj.trans jc,cs.trans sc⟩
  rw [writeEnd_eq]
  by_cases checked : (decide (address.toNat ≤ Memory.Range.taskSize) &&
      (!full || AddressSpace.isUserRange address.toNat bytes.length)) = true
  · simp only [checked,↓reduceIte]
    apply Step.bind (WriteCopy.checkUserAccess_at pages' jspace sspace jtask stask ja sa frame.limits
      frame.minimum frame.gap .write _ _ answers «ends» cpu)
    rintro ⟨⟩ ⟨⟩ _ _ now rest ⟨rfl,rfl⟩
    exact tail rest now
  · simp only [checked,↓reduceIte]
    exact tail answers «ends»

/-- A loop whose body is paired at every pair of kernels of an invariant. -/
theorem stepForIn {α β : Type} {ji si cpu} (inv : KernelData → KernelData → Prop)
    (f : α → β → SysM (ForInStep β))
    (step : ∀ x a kj ks «ends» rest, inv kj ks → Step ji si cpu (fun l r kj' ks' => l = r ∧ inv kj' ks')
      ((f x a).run ⟨kj,rest,[],failures ji «ends»,cpu⟩) ((f x a).run ⟨ks,rest,[],failures si «ends»,cpu⟩))
    (xs : List α) (a : β) (kj ks : KernelData) («ends» : List Nat) (answers : List Answer) (init : inv kj ks) :
    Step ji si cpu (fun x y kj' ks' => x = y ∧ inv kj' ks')
      ((ForIn.forIn xs a f).run ⟨kj,answers,[],failures ji «ends»,cpu⟩)
      ((ForIn.forIn xs a f).run ⟨ks,answers,[],failures si «ends»,cpu⟩) := by
  induction xs generalizing a kj ks «ends» answers with
  | nil => exact .both _ _ _ _ «ends» _ ⟨rfl,init⟩
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Step.bind (step x a kj ks «ends» answers init)
    rintro l _ kj' ks' now rest ⟨rfl,kept⟩
    cases l
    · exact .both _ _ _ _ now _ ⟨rfl,kept⟩
    · exact ih _ _ _ _ _ kept

/-- **The copy loop of `readv`, paired.** Both machines copy the same first `count` bytes into the
same windows and end the same way; a growth in any window restarts the call on both.

lean-x86: `scatterWithCount` takes the count (the caller reads it) and returns how the
copy ended (`CopyEnd`). -/
theorem scatter_step {rho a b} {j s kj ks : KernelData} {jt st : Task} {cpu : CpuInfo}
    (frame : CopyFrame rho a b j s jt st) (rel : CopyPair rho a b j s kj ks)
    (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) (answers : List Answer)
    («ends» : List Nat) :
    Step jt.space st.space cpu (fun x y kj' ks' => x = y ∧ CopyPair rho a b j s kj' ks')
      ((scatterWithCount buffers bytes count).run ⟨kj,answers,[],failures jt.space «ends»,cpu⟩)
      ((scatterWithCount buffers bytes count).run ⟨ks,answers,[],failures st.space «ends»,cpu⟩) := by
  unfold scatterWithCount
  dsimp only
  refine Step.bind (stepForIn (CopyPair rho a b j s) _ ?body buffers _ kj ks «ends» answers rel) ?after
  case after =>
    rintro ⟨o,rem,left⟩ _ kj' ks' now rest ⟨rfl,kept⟩
    cases o with
    | some v => exact .both _ _ _ _ now _ ⟨rfl,kept⟩
    | none =>
      cases rem with
      | nil => exact .both _ _ _ _ now _ ⟨rfl,kept⟩
      | cons c cs => exact .refused _ _ (fun _ _ _ _ => nofun)
  case body =>
    intro buffer state kj ks now rest inv
    obtain ⟨o,rem,left⟩ := state
    dsimp only
    by_cases e1 : rem.isEmpty = true
    · first | rw [if_pos e1] | simp only [e1,↓reduceIte]
      exact .both _ _ _ _ now _ ⟨rfl,inv⟩
    first | rw [if_neg e1] | simp only [e1,Bool.false_eq_true,↓reduceIte]
    by_cases e2 : (min buffer.length rem.length == 0) = true
    · first | rw [if_pos e2] | simp only [e2,↓reduceIte]
      exact .both _ _ _ _ now _ ⟨rfl,inv⟩
    first | rw [if_neg e2] | simp only [e2,Bool.false_eq_true,↓reduceIte]
    apply Step.bind (writeEnd_step frame inv _ _ _ true rest now)
    rintro ended _ kj' ks' now' rest' ⟨rfl,kept⟩
    cases ended <;> exact .both _ _ _ _ now' _ ⟨rfl,kept⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

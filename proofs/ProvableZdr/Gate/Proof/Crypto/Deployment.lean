import ProvableZdr.Gate.Proof.Crypto.Deployment.CallSite
import ProvableZdr.Gate.CryptoBridge.Interleaving
import ProvableZdr.Gate.Proof.Crypto.Operation

namespace ProvableZdr.Gate.Proof.Crypto

open Spec Spec.Gate CryptoBridge X86 X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Bridge

/-- Deployment at the actual after-state of a measured external CALL. All ranges
are looked up in PID 1's selected address space. -/
structure Deployment (e : Edge) : Prop where
  ready : ReadyToStepAt 0 false e.after
  user : ∃ ref : KernelData.UserExecution e.after.external pid1,
    e.after.external.userExecution? pid1 = some ref ∧ ref.task.space = ⟨0⟩
  solo : Solo pid1 e.after
  tables : KernelTables e.before e.after
  separate : SeparateBacking (LinuxUserProofs.Memory.space e.after.external)
  text : ∀ w : Wrapper, ExecutableText (LinuxUserProofs.Memory.space e.after.external) e.after.external.backing w.text
  gateData : WritableData (LinuxUserProofs.Memory.space e.after.external) e.after.external.backing (0x408000,0x14c728)
  arena : ∀ w : Wrapper, WritableData (LinuxUserProofs.Memory.space e.after.external) e.after.external.backing w.arena
  stack : ∀ w : Wrapper, WritableData (LinuxUserProofs.Memory.space e.after.external) e.after.external.backing
    ((stackPtr e.after).toNat - w.stackBudget, w.stackBudget + 8)

private theorem WritableData.afterCall {e range} (frame : CallFrame e)
    (prior : WritableData (LinuxUserProofs.Memory.space e.before.external) e.before.external.backing range) :
    WritableData (LinuxUserProofs.Memory.space e.after.external) e.after.external.backing range := by
  have same : LinuxUserProofs.Memory.space e.after.external = LinuxUserProofs.Memory.space e.before.external := by
    rw [frame.tables]; rfl
  have nextPage := congrArg (fun k : KernelData => k.backing.nextPage) frame.store
  rw [nextPage_memStore] at nextPage
  intro a ha
  obtain ⟨m, p, found, backed, bound, kind, rwPerm⟩ := prior a ha
  exact ⟨m, p, same.symm ▸ found, backed, nextPage.symm ▸ bound, kind, rwPerm⟩

private theorem CallFrame.textByte {e} (frame : CallFrame e)
    (stack : (stackPtr e.before).toNat = Control.phaseSP ∨ (stackPtr e.before).toNat = Control.phaseSP - 32)
    (sep : SeparateBacking (LinuxUserProofs.Memory.space e.before.external))
    {a : Nat} (bound : a < 2^64) (apart : a < 0x408000 ∨ 0x555000 ≤ a) :
    LinuxUserProofs.Memory.byte (LinuxUserProofs.Memory.space e.after.external) e.after.external.backing a =
      LinuxUserProofs.Memory.byte (LinuxUserProofs.Memory.space e.before.external) e.before.external.backing a := by
  let addr := BitVec.ofNat 64 a
  have addrEq : addr.toNat = a := Nat.mod_eq_of_lt bound
  have outside : ¬ (Component.mem (pushAddr e.before) 8).Covers addr := by
    rintro ⟨j, hj, eq⟩
    have le : (8 : BitVec 64) ≤ stackPtr e.before := by
      change 8 ≤ (stackPtr e.before).toNat
      rcases stack with h | h <;> rw [h] <;> decide
    have noWrap : (pushAddr e.before).toNat + j < 2^64 := by
      rw [pushAddr, BitVec.toNat_sub_of_le le]
      change (stackPtr e.before).toNat - 8 + j < _
      rcases stack with h | h <;> rw [h] <;> dsimp [Control.phaseSP] <;> omega
    have bits := congrArg BitVec.toNat eq
    rw [addrEq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt noWrap, pushAddr, BitVec.toNat_sub_of_le le] at bits
    change a = (stackPtr e.before).toNat - 8 + j at bits
    rcases stack with h | h <;> rw [h] at bits <;> dsimp [Control.phaseSP] at bits <;> omega
  rw [← addrEq]
  apply byte_outside frame.changes
  · intro c member covers
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases covers
    · exact outside covers
    · cases covers
  · intro c member w hit
    exact sep.noWriteAlias _ w

/-- Derive the deployed processor and mappings from the source endpoint and the
ordinary hardware CALL. The CALL word can change the bytes on its own stack page. -/
theorem deploymentAtCall {im e ret h cursor} (_reached : Reached installed h e.before)
    (endpoint : Endpoint installed h e.before cursor) (call : CryptoCall im e ret) : Deployment e := by
  let machine := endpoint.refined.machine
  have frame := frameAtCall call machine
  have act := call.selectedBefore
  obtain ⟨ref,selected,sid⟩ := machine.user act
  have task : e.before.external.task? pid1 = some ref.task := (Option.some_get ref.toTaskAt.present).symm
  have phase : ref.task.phase = .user := by
    have h := ref.user
    change ref.task.phase.isUser = true at h
    cases p : ref.task.phase <;> simp_all [Task.Phase.isUser]
  obtain ⟨arg,cfg,ch,sp,_,vm,_,_⟩ := machine.images.source
  have current : LinuxUserProofs.Memory.space e.before.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, ref.selected, task, sid, vm]
  have same : LinuxUserProofs.Memory.space e.after.external = LinuxUserProofs.Memory.space e.before.external := by rw [frame.tables]; rfl
  have beforeSep : SeparateBacking (LinuxUserProofs.Memory.space e.before.external) :=
    current.symm ▸ machine.separateBacking sp vm
  have allData := gateData_of_layout machine.images machine.privateWrites vm
  have afterData := WritableData.afterCall frame (current.symm ▸ allData)
  have stack := call.callerStack machine.dispatcher
  refine ⟨frame.ready, ?_, Refined.soloAtCryptoCall_of_endpoint endpoint call, frame.tables, same.symm ▸ beforeSep, ?_, afterData, ?_, ?_⟩
  · have cur : e.after.external.current = some pid1 := by rw [frame.tables]; exact ref.selected
    have found : e.after.external.task? pid1 = some ref.task := by rw [frame.tables]; exact task
    obtain ⟨post, lookup, eq⟩ := userExecution?_of cur found phase (by rw [frame.tables, sid]; exact vm ▸ rfl)
    exact ⟨post,lookup,eq ▸ sid⟩
  · intro w off hi
    obtain ⟨m,bp,lookup,back,rx,byte⟩ := executableText_of_layout machine.images vm w off hi
    have ranges : w.text.base + w.text.lengths.size < 2^64 ∧
        (w.text.base + w.text.lengths.size ≤ 0x408000 ∨ 0x555000 ≤ w.text.base) := by cases w <;> decide +kernel
    refine ⟨m,bp,(same.trans current).symm ▸ lookup,back,rx,?_⟩
    exact (frame.textByte stack beforeSep (by omega) (by omega)).trans (current.symm ▸ byte)
  · intro w
    exact WritableData.afterCall frame (current.symm ▸ arena_of_layout machine.images machine.privateWrites vm w)
  · intro w a belongs
    apply afterData
    obtain ⟨lo,hi⟩ := belongs
    change (stackPtr e.after).toNat - w.stackBudget ≤ a at lo
    change a < (stackPtr e.after).toNat - w.stackBudget + (w.stackBudget + 8) at hi
    have budget : w.stackBudget ≤ 4104 := by cases w <;> decide
    have pushed : (stackPtr e.after).toNat + 8 = (stackPtr e.before).toNat := call.stack
    change 0x408000 ≤ a ∧ a < 0x408000 + 0x14c728
    rcases stack with h | h <;> rw [h] at pushed <;> dsimp [Control.phaseSP] at pushed <;> omega

/-- Expose the caller-selected output buffer using its actual allocation bounds. -/
theorem Deployment.output {e im r} {v : EntryView e.after r} (d : Deployment e)
    (placement : Footprint v im) :
    WritableData (LinuxUserProofs.Memory.space e.after.external) e.after.external.backing (im.output e.after) :=
  fun a ha => d.gateData a (placement.outputPlacement a ha)

end ProvableZdr.Gate.Proof.Crypto

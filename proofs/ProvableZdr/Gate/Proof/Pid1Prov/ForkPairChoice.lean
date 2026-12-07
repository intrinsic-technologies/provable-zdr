import ProvableZdr.Gate.Proof.Pid1Prov.ForkAllocation
import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeReply

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The table belonging to PID 1, including when a different task is scheduled. -/
def parentFileTable (s : KernelState) : Option FileTable := do
  let t ← s.external.task? pid1
  s.external.fileTable? t.fileTable

/-- A pair of allocations in the caller's table, with no assumption about its holes. -/
structure PipePairInstalled (before after_ : FileTable) (rd wr : Nat) : Prop where
  choice : PipePairChoice before rd wr
  inserted : ∃ readEntry writeEntry, after_ = (before.insert rd readEntry).insert wr writeEntry

theorem PipePairChoice.ordered {tbl rd wr} (chosen : PipePairChoice tbl rd wr) : rd < wr := by
  obtain ⟨_,_,read,write⟩ := chosen
  have free := (lowestFree_spec write).1
  rw [occupied_insert] at free
  apply Classical.byContradiction
  intro bad
  by_cases eq : wr = rd
  · simp [eq] at free
  · simp [(lowestFree_spec read).2 wr (by omega)] at free

theorem PipePairInstalled.occupiedThrough {before after_ rd wr} (pair : PipePairInstalled before after_ rd wr)
    (fd : Nat) (bound : fd ≤ wr) : after_.occupied fd = true := by
  obtain ⟨⟨_,e,_,last⟩,r,w,rfl⟩ := pair
  by_cases atEnd : fd = wr
  · simp [occupied_insert,atEnd]
  · have held := (lowestFree_spec last).2 fd (by omega)
    simpa only [occupied_insert,decide_eq_false atEnd,Bool.false_or] using held

private theorem pipeNumber {s} {fd : Nat} {f id} («slots» : Pid1FdsSlots s)
    (atFd : descriptorFile? s pid1 fd = some f) (target : f.target = .pipe id) :
    2 ≤ fd ∧ fd ≤ 7 := by
  change 2 ≤ (fd : Nat) ∧ (fd : Nat) ≤ 7
  obtain ⟨nsm,socket,_,_,_,_,_,_,high⟩ := «slots»
  have admits {kind : OpenTarget → Prop} (at_ : Pid1OptionalDescriptor s fd kind) : kind (.pipe id) := by
    rcases at_ with absent | ⟨g,there,ok⟩
    · simp [atFd] at absent
    · cases Option.some.inj (there.symm.trans atFd); exact target ▸ ok
  constructor
  · apply Classical.byContradiction
    intro small
    have splitFd : ∀ n : Nat, ¬ 2 ≤ n → n = 0 ∨ n = 1 := by omega
    rcases splitFd fd small with rfl | rfl
    · rcases admits nsm with h | h <;> contradiction
    · obtain ⟨_,eq⟩ := admits socket; contradiction
  · apply Classical.byContradiction
    intro large
    rw [high fd (Nat.lt_of_not_ge large)] at atFd; cases atFd

/-- A successful reply exposes the numbers in the two BSS words, the two
installed pipe descriptions, the table update and the limits on both numbers. -/
structure ForkPairReply (s u : KernelState) (addr rd wr : Nat) : Prop where
  tables : ∃ a b, parentFileTable s = some a ∧ parentFileTable u = some b ∧ PipePairInstalled a b rd wr
  range : 2 ≤ rd ∧ wr ≤ 7
  words : Extra.taskBytes u pid1 addr (Extra.leBytes 4 rd ++ Extra.leBytes 4 wr)
  files : ∀ fd, descriptorFile? u pid1 fd =
    if fd = wr then some (Llama2c.pipeFile s.external.freshPipe 1)
    else if fd = rd then some (Llama2c.pipeFile s.external.freshPipe 0)
    else descriptorFile? s pid1 fd
  pipe : u.external.pipe? s.external.freshPipe = some {}

set_option maxHeartbeats 3200000 in
theorem forkPair_at_reply {h s w a u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    («slots» : Pid1FdsSlots u) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 293)
    (buf : (Engine.syscallArguments call.entry.context).arg1 = 0x451080 ∨
      (Engine.syscallArguments call.entry.context).arg1 = 0x451088 ∨ (Engine.syscallArguments call.entry.context).arg1 = 0x451090)
    (flags : (Engine.syscallArguments call.entry.context).arg2.setWidth 32 = OpenFlags.O_CLOEXEC)
    (step : Engine.step P s (.reply a) = .next u es) (ok : u.regValue .rax = 0) :
    ∃ rd wr, ForkPairReply s u (Engine.syscallArguments call.entry.context).arg1.toNat rd wr := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨_,observed⟩ : ∃ result, (Edge.mk s (.reply a) u es).call = some ⟨pid1,(Engine.syscallNumber call.entry.context).toNat,raw,result⟩ := by
    simp [Edge.call,call.selected,pending,raw]
  obtain ⟨r,executed,done⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step observed rfl
  simp only [BitVec.ofNat_toNat] at executed
  rw [nr] at executed
  have buffers : raw.arg1.toNat ∈ [0x451080,0x451088,0x451090] := by rcases buf with eq | eq | eq <;> simp [raw,eq]
  obtain ⟨⟨v,out⟩,tasks,_⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeReply ProvableZdr.Gate.Proof.Pid1Prov.prepPipeHandler)
    inv call buffers flags executed
  have old : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have found : r.kernel.task? pid1 = some call.task := by simpa only [KernelData.task?,tasks] using old
  obtain ⟨ref,returned⟩ := Contracts.Attempt.complete_returns out (fun t hit => by
    cases Option.some.inj (hit.symm.trans found)
    exact ⟨(Cleanup.pid1_signals_quiet inv).not_pending old,Launch.noNotify_of_machineInv mi old⟩) done
  have rax : u.regValue .rax = v := returned ▸ Contracts.Attempt.complete_rax ref.entry v
  obtain rfl := rax.symm.trans ok
  obtain ⟨tbl,rd,wr,table,choice,sp,back,vm,copy,installed⟩ := forkPipeChoice_after_install inv call buf flags executed out
  let k := {s.external with backing := back}
  let input := Llama2c.pipeFile s.external.freshPipe 0
  let output := Llama2c.pipeFile s.external.freshPipe 1
  let k1 := k.installOpenFile call.task.fileTable rd input true
  let readEnt : DescriptorEntry := ⟨k.freshOpenFile,true⟩
  let writeEnt : DescriptorEntry := ⟨k1.freshOpenFile,true⟩
  let finalTable := (tbl.insert rd readEnt).insert wr writeEnt
  have first := fileTable?_installed k table rd input true
  have second : r.kernel.fileTable? call.task.fileTable = some finalTable := by
    rw [installed]; exact fileTable?_installed k1 first wr output true
  have sameTask : ref.task = call.task := Option.some.inj ((Option.get_mem ref.present).symm.trans found)
  have updated : u.external = r.kernel.setTask pid1 {call.task with phase := .user} := by rw [returned,← sameTask]; rfl
  have taskU : u.external.task? pid1 = some {call.task with phase := .user} := by rw [updated,task?_setTask,ite_eq_left rfl]
  have atTable : parentFileTable u = some finalTable := by
    simp only [parentFileTable,taskU,Option.bind_eq_bind,Option.bind_some]; rw [updated]; exact second
  have files (fd : Nat) : descriptorFile? u pid1 fd =
      if fd = wr then some output else if fd = rd then some input else descriptorFile? s pid1 fd := by
    have lhs : descriptorFile? u pid1 fd = descriptorFile? {s with external := r.kernel} pid1 fd := by
      unfold descriptorFile?
      change ((u.external.task? pid1).bind _) = ((r.kernel.task? pid1).bind _)
      rw [taskU,found]
      simp only [Option.bind_some,updated]
      rfl
    rw [lhs,installed]
    exact (descriptorFile?_installed s k1 (show k1.task? pid1 = some call.task from old) first wr output true fd).trans
      (by rw [descriptorFile?_installed s k old table rd input true fd]; rfl)
  have low := pipeNumber «slots» (show descriptorFile? u pid1 rd = some input by
    rw [files,ite_eq_right (Nat.ne_of_lt choice.ordered),ite_eq_left rfl]) (show input.target = .pipe _ from rfl)
  have high := pipeNumber «slots» (show descriptorFile? u pid1 wr = some output by rw [files,ite_eq_left rfl]) (show output.target = .pipe _ from rfl)
  refine ⟨rd,wr,⟨⟨tbl,finalTable,by simpa [parentFileTable,old] using table,atTable,choice,readEnt,writeEnt,rfl⟩,
    ⟨low.1,high.2⟩,?_,files,?_⟩⟩
  · have bounds : 0x408000 ≤ raw.arg1.toNat ∧ raw.arg1.toNat + 8 ≤ 0x554728 ∧
        raw.arg1.toNat + 8 ≤ (raw.arg1.toNat / BackingStore.pageSize + 1) * BackingStore.pageSize := by
      rcases buf with addr | addr | addr <;> simp only [raw,addr] <;> decide
    obtain ⟨space,m,b,look,page,backed,_,read,alloc,_⟩ :=
      (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.bss_page_props)
        inv raw.arg1.toNat 8 bounds.1 bounds.2.1 (by decide) bounds.2.2
    obtain rfl := Option.some.inj (look.symm.trans vm)
    have vmU : u.external.space? ⟨0⟩ = some space := by rw [updated,installed]; exact look
    have bk : u.external.backing = back := by rw [updated,installed]; rfl
    have enc (n : Nat) : littleEndianBytes n 4 = Extra.leBytes 4 n := by simp [littleEndianBytes,Extra.leBytes,Nat.pow_mul]
    rw [enc,enc] at copy
    have len : (Extra.leBytes 4 rd ++ Extra.leBytes 4 wr).length = 8 := by simp [Extra.leBytes]
    intro j small
    have user : AddressSpace.isUserAddress (raw.arg1.toNat+j) = true := by
      change decide (raw.arg1.toNat+j < 2^47-BackingStore.pageSize) = true
      rw [len] at small; apply decide_eq_true; unfold BackingStore.pageSize; omega
    have result := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.writeBytes_readByte_self)
      (inv.endpoint.refined.machine.separateBacking space look) page backed read alloc (len ▸ bounds.2.2) copy j small
    simpa only [Extra.taskByte,taskU,inv.endpoint.refined.machine.images.taskSpace _ old,vmU,raw,user,
      ite_true,Option.bind_eq_bind,Option.bind_some,bk] using result
  · rw [updated]
    change r.kernel.pipe? s.external.freshPipe = _
    rw [installed]
    simp only [KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]

end ProvableZdr.Gate.Proof.Pid1Prov

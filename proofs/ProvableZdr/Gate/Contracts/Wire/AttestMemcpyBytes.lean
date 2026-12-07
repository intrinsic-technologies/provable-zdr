import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyStep
import ProvableZdr.Gate.Contracts.Wire.AttestCopyStore
import X86Proofs.Program.ReadWrite.Store

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

private def moveByte (s : KernelState) (j : Nat) : Nat × UInt8 :=
  (((rdi.read s) + BitVec.ofNat 64 j).toNat, memByte s.external (rsi.read s + BitVec.ofNat 64 j))

private theorem copy_stores (p : MemcpyPart) {s : KernelState} (pc : s.RIP = p.pc)
    (i : StepInputs) (count : rcx.read s ≠ 0) :
    pid1Stores s i = (List.range p.width).map (moveByte s) := by
  have nz : rcx.read (attemptState s i.bits) ≠ 0 := count
  cases p <;> first
    | rw [memcpy_lead_stores i pc, ite_eq_right nz]
    | rw [memcpy_word_stores i pc, ite_eq_right nz]
    | rw [memcpy_tail_stores i pc, ite_eq_right nz]
  all_goals
    unfold writeBytes
    apply List.map_congr_left
    intro j hj
    exact Prod.ext rfl (storedByte_memLoad s.external (rsi.read s) j (List.mem_range.mp hj))

private theorem offset_address (base : BitVec 64) (i : Nat) (bound : base.toNat + i < 2^64) :
    (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt bound]

private theorem source_byte {h s} {addr : BitVec 64} {value} (machine : Control.MachineControl h s)
    (active : Control.selected s) (read : Control.gateByte s addr.toNat = some value) :
    memByte s.external addr = value := by
  obtain ⟨ref,_,_⟩ := machine.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have vm : s.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have current : LinuxUserProofs.Memory.space s.external = ref.space := by
    simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,active.1,task,vm]
  have low : AddressSpace.isUserAddress addr.toNat = true := by
    cases bad : AddressSpace.isUserAddress addr.toNat with
    | true => rfl
    | false => simp [Control.gateByte,task,bad] at read
  have bound : addr.toNat < 2^47 - BackingStore.pageSize := of_decide_eq_true low
  rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega),current]
  unfold Control.gateByte at read
  simp [task,vm,low,AddressSpace.readByte?] at read
  unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
  cases loc : ref.space.resolve addr.toNat with
  | none => simp [loc] at read
  | some cell =>
    rcases cell with ⟨mapping,page,offset⟩
    simp [loc] at read ⊢
    exact read.2

/-- A positive memcpy iteration copies each source byte to the corresponding
PID 1 BSS address, including all eight distinct bytes of an unaligned load. -/
theorem memcpy_step_byte {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (p : MemcpyPart) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) (count : rcx.read s ≠ 0)
    (lo : 0x408000 ≤ (rdi.read s).toNat) (hi : (rdi.read s).toNat + p.width ≤ 0x554728)
    {j : Nat} (index : j < p.width) {value}
    (source : Control.gateByte s (rsi.read s + BitVec.ofNat 64 j).toNat = some value) :
    Control.gateByte u ((rdi.read s).toNat+j) = some value := by
  let f := moveByte s
  have addr (k : Nat) (hk : k < p.width) : (f k).1 = (rdi.read s).toNat + k :=
    offset_address _ _ (by omega)
  have got : f j = ((rdi.read s).toNat+j,value) :=
    Prod.ext (addr j index) (source_byte m active source)
  let rest := (List.range (p.width - (j+1))).map (fun n => f (j+1+n))
  have split : pid1Stores s i = (List.range j).map f ++ ((rdi.read s).toNat+j,value) :: rest := by
    rw [copy_stores p pc i count]
    change (List.range p.width).map f = _
    conv => lhs; rw [show p.width = (j+1)+(p.width-(j+1)) by omega,List.range_add,List.range_succ]
    simp [List.map_append,List.map_map,Function.comp_def,got,rest,List.append_assoc]
  apply encoder_store_byte m active (memcpy_step_stores m active p pc i ran).2 split _ (by omega) (by omega)
  intro x member
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp member
  have limit := List.mem_range.mp hn
  rw [addr _ (by omega)]
  omega

/-- Every byte written by an accepted REP iteration has an offset within
its current destination element. An empty iteration writes nothing. -/
theorem memcpy_store_offset (p : MemcpyPart) {s : KernelState} (pc : s.RIP = p.pc)
    (i : StepInputs) {x} (member : x ∈ pid1Stores s i) :
    rcx.read s ≠ 0 ∧ ∃ j < p.width, x.1 = (rdi.read s + BitVec.ofNat 64 j).toNat := by
  by_cases empty : rcx.read s = 0
  · have zero : rcx.read (attemptState s i.bits) = 0 := empty
    cases p with
    | lead => simp [memcpy_lead_stores i pc,zero] at member
    | tail => simp [memcpy_tail_stores i pc,zero] at member
    | words => simp [memcpy_word_stores i pc,zero] at member
  · rw [copy_stores p pc i empty] at member
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp member
    exact ⟨empty,j,List.mem_range.mp hj,rfl⟩

/-- Bytes outside the destination interval are preserved by a positive
iteration. A zero-count iteration preserves every PID 1 byte. -/
theorem memcpy_step_frame {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (p : MemcpyPart) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) {address : Nat}
    (outside : rcx.read s ≠ 0 → ∀ j < p.width, (rdi.read s + BitVec.ofNat 64 j).toNat ≠ address) :
    Control.gateByte u address = Control.gateByte s address := by
  apply gateByte_of_store_list m active (memcpy_step_stores m active p pc i ran).2
  intro x member
  obtain ⟨nz,j,bound,atByte⟩ := memcpy_store_offset p pc i member
  exact atByte ▸ outside nz j bound

end ProvableZdr.Gate.Contracts.Wire

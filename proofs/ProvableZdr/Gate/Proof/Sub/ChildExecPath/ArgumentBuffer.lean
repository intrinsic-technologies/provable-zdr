import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState
import LinuxUserProofs.VM.UserMemory
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ResumeRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

/-- A syscall can read every byte in the buffer from the current address space. -/
structure KernelBuffer (k : KernelData) (sp : AddressSpace) (a : Nat) (bs : List UInt8) : Prop where
  space : k.currentSpace? = some sp
  bound : a + bs.length ≤ AddressSpace.userAddressLimit
  full : sp.accessiblePrefix k.backing .read a bs.length = bs.length
  byte : ∀ i (hi : i < bs.length), sp.readByte? k.backing .read (a+i) = some bs[i]

theorem KernelBuffer.of_task {s : KernelState} {tid sp a bs} (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (space : s.external.space? call.task.space = some sp)
    (bound : a + bs.length ≤ LinuxUserProofs.Memory.userLimit) (user : a + bs.length ≤ AddressSpace.userAddressLimit)
    (bytes : taskBytes s tid a bs) : KernelBuffer s.external sp a bs := by
  have found : s.external.task? tid = some call.task := TaskAt.lookup call.toTaskAt
  have selected : s.external.currentSpace? = some sp := by
    simp only [KernelData.currentSpace?,KernelData.currentTask?,call.selected,Option.bind_some,found]
    exact space
  have actual : LinuxUserProofs.Memory.space s.external = sp := congrArg (fun o : Option AddressSpace => o.getD {}) selected
  have repr : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by unfold LinuxUserProofs.Memory.userLimit at bound; omega)
  refine ⟨selected,user,?_,?_⟩
  · have readable : Accessible .Memory_Read s.external (BitVec.ofNat 64 a) bs.length := by
      intro i hi
      rw [repr]
      exact (current_byte call.selected (bytes i hi)).2.1
    have allocated {a bp off} (loc : LinuxUserProofs.Memory.location (LinuxUserProofs.Memory.space s.external) a = some (bp,off)) :
        bp < s.external.backing.nextPage := by
      rw [actual] at loc
      exact (mi.peerPages.2.peers tid call.task other found).2 sp space _ _ (VM.location_backing_page loc)
    have full := VM.accessiblePrefix_of_accessible s.external (BitVec.ofNat 64 a) bs.length .Memory_Read (.inl rfl)
      readable (by rw [repr]; exact bound) (fun _ _ _ => allocated)
    rw [repr,actual] at full
    exact full
  · intro i hi
    have low : AddressSpace.isUserAddress (a+i) = true := decide_eq_true (by omega)
    have byte := bytes i hi
    simp only [taskByte,found,Option.bind_eq_bind,Option.bind_some] at byte
    rw [space] at byte
    simpa only [Option.bind_some,low,↓reduceIte] using byte

theorem KernelBuffer.readBytes {k sp a bs} (b : KernelBuffer k sp a bs) :
    sp.readBytes k.backing a bs.length = some bs := by
  unfold AddressSpace.readBytes
  simp [b.full,guard]

  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    have byte := b.byte i hj
    cases mapped : sp.resolve (a+i) with
    | none => simp [AddressSpace.readByte?,mapped] at byte
    | some pair =>
      rcases pair with ⟨m,pb,off⟩
      simp [AddressSpace.readByte?,mapped] at byte
      simpa [AddressSpace.readByte,mapped] using byte.2

theorem KernelBuffer.access {k sp a bs} (b : KernelBuffer k sp a bs) : VM.AccessOk k .read a bs.length :=
  VM.AccessOk.of_full b.space b.full

structure PendingVectors (s : KernelState) (tid : Tid) (call : KernelData.PendingSyscall s.external tid) : Prop where
  argv : (Engine.syscallArguments call.entry.context).arg2.toNat = argvBase
  env : (Engine.syscallArguments call.entry.context).arg3.toNat = 0x4070d8
  words : ArgvSlots s tid 13
  literals : ArgumentLiterals s tid

theorem PathState.vectors {s tid} (old : PathState s tid) (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59) :
    PendingVectors s tid call := by
  let r : Extra.Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have shown : taskResume? s tid = some r := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have pc : r.pc = 0x400257 := pending_return mi other call nr
  have row := old.args _ shown
  exact ⟨congrArg BitVec.toNat (row.argv (by rw [pc]; decide +kernel)),
    congrArg BitVec.toNat (row.env (by rw [pc]; decide +kernel)),by simpa only [pc,show argvDepth 0x400257 = 13 by decide +kernel] using row.slots,
    old.storage.literals _ (TaskAt.lookup call.toTaskAt)⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

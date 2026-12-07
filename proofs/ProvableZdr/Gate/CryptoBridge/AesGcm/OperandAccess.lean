import ProvableZdr.Gate.CryptoBridge.AesGcm.PartialMemory
import ProvableZdr.Gate.CryptoBridge.AesGcm.BodyAccess

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86.Helpers _root_.X86Proofs
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

/-- Access facts for the matched lifted and process states. Only memory operands
present in the partial store can supply input data. Write permission is available
only at a destination in this instruction's evaluated write list. -/
structure OperandAccess (r : RamState) (k : KernelState) (e : Effect) : Prop where
  rip : r.RIP = k.RIP
  regs : r.GPR = k.GPR
  read : ∀ a n, MemReadable r a n → Accessible .Memory_Read k.external a n
  load : ∀ a n, MemReadable r a (n/8) → memLoad r.external a n = memLoad k.external a n
  write : ∀ a n, (∃ wr ∈ e.writes, wr.component = .mem a n) →
    a.toNat + n ≤ 2^47 → Accessible .Memory_Write k.external a n

theorem OperandAccess.of_watched {r : RamState} {k : KernelState} {actual : Ram} {watch inside e}
    (ip : r.RIP = k.RIP) (regs : r.GPR = k.GPR)
    (supported : WatchedStore watch r.external) (full : ExtendsStore r.external actual)
    (bytes : Bytes watch actual (LinuxUserProofs.Memory.space k.external) k.external.backing)
    (resident : ResidentFootprint (LinuxUserProofs.Memory.space k.external) inside)
    (bounds : ∀ wr ∈ e.writes, ∀ a, wr.component.Covers a → inside a.toNat) :
    OperandAccess r k e where
  rip := ip
  regs := regs
  read a n available := read_of_watch bytes a n (Nat.le_trans available.low (by decide))
    (fun j hj => supported _ (available.mem j hj))
  load a n available := (full.load a n available.mem).trans
    (bytes.load a n (fun j hj => supported _ (available.mem j hj)))
  write a n dest low := by
    obtain ⟨wr, mem, eq⟩ := dest
    exact (resident.operand bounds mem eq low).1

theorem OperandAccess.attempt {r k e} (acc : OperandAccess r k e) (i : StepInputs) :
    OperandAccess r (attemptState k i.bits) e := ⟨acc.rip, acc.regs, acc.read, acc.load, acc.write⟩

theorem OperandAccess.addr {r k e} (acc : OperandAccess r k e) (am : AddrMode) (next : BitVec 64) :
    am.addr r next = am.addr k next := by
  cases am with
  | base => simp [AddrMode.addr, AddrMode.reg64, Operand.read, acc.regs]
  | rip => rfl
  | sib b ix sc d | abs ix sc d => cases ix <;> simp [AddrMode.addr, AddrMode.reg64, Operand.read, acc.regs]

theorem OperandAccess.stack {r k e} (acc : OperandAccess r k e) : stackPtr r = stackPtr k :=
  congrArg (fun g => g[gprIndex 4]) acc.regs

theorem OperandAccess.push {r k e} (acc : OperandAccess r k e) : pushAddr r = pushAddr k :=
  congrArg (fun a : BitVec 64 => a - 8) acc.stack

local macro "usingProcessModels" t:ident pf:ident : tactic =>
  `(tactic|
    (letI := Platform.Profile.bindings $t
     letI : Translate_Linear_To_Physical.Semantics KernelData :=
       ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := $pf)⟩
     letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
     letI := memoryModel $t $pf
     letI := dataModel $t $pf
     letI := stackModel $t $pf))

theorem OperandAccess.loadPre {r k e pc n} {rAddr : RamState → BitVec 64} {kAddr : KernelState → BitVec 64}
    (acc : OperandAccess r k e) (pre : LoadPre pc rAddr n r) (ea : rAddr r = kAddr k) :
    ForAllInputs (DataLoadPre pc kAddr n) k := by
  intro t pf
  usingProcessModels t pf
  refine ⟨acc.rip.symm.trans pre.rip, ?_, ?_⟩
  · change (kAddr k).toNat + n ≤ 2^47
    rw [← ea]; exact Nat.le_trans pre.read.low (by decide)
  · exact ea ▸ acc.read _ _ pre.read

theorem OperandAccess.storePre {r k e pc len n} {rAddr : RamState → BitVec 64} {kAddr : KernelState → BitVec 64}
    (acc : OperandAccess r k e) (pre : StorePre pc len rAddr n r) (ea : rAddr r = kAddr k)
    (mem : ∃ wr ∈ e.writes, wr.component = .mem (rAddr r) n) :
    ForAllInputs (DataStorePre pc kAddr n) k := by
  intro t pf
  usingProcessModels t pf
  have low : (rAddr r).toNat + n ≤ 2^47 := Nat.le_trans pre.write.low (by decide)
  exact ⟨acc.rip.symm.trans pre.rip, ea ▸ low, ea ▸ acc.write _ _ mem low, trivial⟩

theorem OperandAccess.rmwPre {r k e pc len n} {rAddr : RamState → BitVec 64} {kAddr : KernelState → BitVec 64}
    (acc : OperandAccess r k e) (pre : StorePre pc len rAddr n r) (ea : rAddr r = kAddr k)
    (mem : ∃ wr ∈ e.writes, wr.component = .mem (rAddr r) n) :
    ForAllInputs (DataRmwPre pc kAddr n) k := by
  intro t pf
  usingProcessModels t pf
  have store := acc.storePre (kAddr := kAddr) pre ea mem t pf
  exact ⟨store.rip, store.write, store.write.mem⟩

theorem OperandAccess.retPre {r k e pc} (acc : OperandAccess r k e) (pre : RetPre pc r) :
    ForAllInputs (DataRetPre pc) k := by
  have eq : stackTop r = stackTop k := (acc.load _ 64 pre.1.read).trans (congrArg (fun a => memLoad k.external a 64) acc.stack)
  intro t pf
  usingProcessModels t pf
  refine ⟨acc.loadPre (kAddr := stackPtr) pre.1 acc.stack t pf, ?_⟩
  change (stackTop k).toNat < 2^47
  rw [← eq]; exact Nat.lt_of_lt_of_le pre.2 (by decide)

theorem OperandAccess.callPre {r k e pc len} {rTarget : RamState → BitVec 64}
    {kTarget : KernelState → BitVec 64} (acc : OperandAccess r k e) (pre : CallPre pc len rTarget r)
    (target : rTarget r = kTarget k) (mem : ∃ wr ∈ e.writes, wr.component = .mem (pushAddr r) 8) :
    ForAllInputs (DataCallPre pc kTarget) k := by
  intro t pf
  usingProcessModels t pf
  refine ⟨acc.storePre (kAddr := pushAddr) pre.1 acc.push mem t pf, ?_⟩
  change (kTarget k).toNat < 2^47
  rw [← target]; exact Nat.lt_of_lt_of_le pre.2 (by decide)

theorem OperandAccess.callMemPre {r k e pc am} (acc : OperandAccess r k e) (pre : CallMemPre pc am r)
    (mem : ∃ wr ∈ e.writes, wr.component = .mem (pushAddr r) 8) :
    ForAllInputs (DataCallMemPre pc am) k := by
  have addr := acc.addr am (pc + BitVec.ofNat 64 (callMemLen am))
  have target : callMemPtr pc am r = callMemPtr pc am k :=
    (acc.load _ 64 pre.2).trans (congrArg (fun a => memLoad k.external a 64) addr)
  have read : LoadPre pc (fun s => am.addr s (pc + BitVec.ofNat 64 (callMemLen am))) 8 r := ⟨pre.1.1.rip, pre.2⟩
  intro t pf
  usingProcessModels t pf
  exact ⟨acc.callPre pre.1 target mem t pf, (acc.loadPre (kAddr := fun s => am.addr s (pc + BitVec.ofNat 64 (callMemLen am))) read addr t pf).read⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm

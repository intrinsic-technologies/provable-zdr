import ProvableZdr.Gate.CryptoBridge.AesGcm.LiveFlags
import ProvableZdr.Gate.CryptoBridge.AesGcm.OperandAccess

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86.Helpers _root_.X86Proofs LinuxUser LinuxUserProofs

/-- The data read by a scalar AES instruction on either physical backend.
A word load transfers when each of its bytes exists in the partial store. -/
structure ScalarOperands {σ : Type} [PhysicalMemory σ] (r : RamState) (s : X86.State σ) : Prop where
  rip : r.RIP = s.RIP
  gpr : r.GPR = s.GPR
  flags : StatusFlags.ofRFLAGS r.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS
  direction : dfBit r.RFLAGS = dfBit s.RFLAGS
  load : ∀ a n, MemReadable r a (n/8) → memLoad r.external a n = memLoad s.external a n

theorem ScalarOperands.ram {r : RamState} (full : Ram) (extendsStore : ExtendsStore r.external full) :
    ScalarOperands r {r with external := full} :=
  ⟨rfl, rfl, rfl, rfl, fun a n h => extendsStore.load a n h.mem⟩

theorem ScalarOperands.process {r k e} (acc : OperandAccess r k e)
    (df : dfBit r.RFLAGS = dfBit k.RFLAGS) : ScalarOperands (withProcessFlags r k) k where
  rip := acc.rip
  gpr := acc.regs
  flags := withProcessFlags_status r k
  direction := (dfBit_store ..).trans df
  load a n h := acc.load a n ⟨h.low, h.mem⟩

theorem ScalarOperands.addr {σ} [PhysicalMemory σ] {r : RamState} {s : X86.State σ}
    (obs : ScalarOperands r s) (am : AddrMode) (next : BitVec 64) : am.addr r next = am.addr s next := by
  cases am with
  | base => simp [AddrMode.addr, AddrMode.reg64, Operand.read, obs.gpr]
  | rip => rfl
  | sib b ix sc d | abs ix sc d => cases ix <;> simp [AddrMode.addr, AddrMode.reg64, Operand.read, obs.gpr]

theorem ScalarOperands.stack {σ} [PhysicalMemory σ] {r : RamState} {s : X86.State σ}
    (obs : ScalarOperands r s) : stackPtr r = stackPtr s := congrArg (fun g => g[gprIndex 4]) obs.gpr

theorem ScalarOperands.push {σ} [PhysicalMemory σ] {r : RamState} {s : X86.State σ}
    (obs : ScalarOperands r s) : pushAddr r = pushAddr s := congrArg (fun a : BitVec 64 => a - 8) obs.stack

end ProvableZdr.Gate.CryptoBridge.AesGcm

import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatInput
import ProvableZdr.Gate.CryptoBridge.AesGcm.OperandAccess

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.Helpers X86.UserProcess _root_.X86Proofs
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

/-- All future source operands of this repeat lie in the watch set of the
initial restricted execution. The witness uses the width and iteration index. -/
theorem RepeatOp.source_at {op : RepeatOp} {pc entry small watch j r k}
    (start : op.aggregatePre pc {entry with external := small})
    (watched : WatchedStore watch small) (position : RepeatPosition op entry j k)
    (cpu : Ascon.AtCPU watch r k) (nz : rcx.read k ≠ 0) :
    ∀ b < op.sourceWidth, watch (rsi.read r + BitVec.ofNat 64 b) := by
  have regs : r.GPR = k.GPR := cpu.regs
  have same : rsi.read r = rsi.read k := congrArg (·[gprIndex 6]) regs
  have remain := position.remaining nz
  rcases start with ⟨_, zero⟩ | guard
  · change rcx.read entry = 0 at zero
    simp [zero] at remain
  cases op with
  | stosb | stosq => exact fun b hb => False.elim (Nat.not_lt_zero b hb)
  | movsb | movsq =>
    intro b hb
    rw [same, position.src (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    apply watched
    apply guard.srcMem
    first | change b < 1 at hb | change b < 8 at hb
    first | change 1*j+b < 1*(rcx.read entry).toNat | change 8*j+b < 8*(rcx.read entry).toNat
    omega

/-- Obtain write permission on the actual iteration from the resident
footprint and the bound already proved for the aggregate lifted operation. -/
theorem RepeatOp.destination_at (op : RepeatOp) {pc entry j k inside}
    (position : RepeatPosition op entry j k) (nz : rcx.read k ≠ 0)
    (bounded : ∀ wr ∈ (op.aggregate pc entry).writes, ∀ a, wr.component.Covers a → inside a.toNat)
    (resident : ResidentFootprint (LinuxUserProofs.Memory.space k.external) inside)
    (low : (rdi.read k).toNat + op.storeWidth ≤ 2^47) :
    Accessible .Memory_Write k.external (rdi.read k) op.storeWidth := by
  intro b hb
  let dest := rdi.read k + BitVec.ofNat 64 b
  obtain ⟨wr, hit, covers⟩ := op.iter_covered pc entry j (position.remaining nz) (address := dest) b hb
    (congrArg (· + BitVec.ofNat 64 b) position.dst)
  obtain ⟨mapping, _, lookup, _, _, rwPerm⟩ := resident dest.toNat (bounded _ hit _ covers)
  have fits : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt (by omega)
  have addr : dest.toNat = (rdi.read k).toNat + b :=
    (BitVec.toNat_add_of_lt (by rw [fits]; omega)).trans (congrArg (_ + ·) fits)
  exact ⟨mapping, addr ▸ lookup, by rw [rwPerm]; rfl⟩

/-- Transfer the current MOVS/STOS guard to the Linux first attempt. The slice
of the output region and the watched source are specific to this iteration. -/
theorem RepeatOp.process_guard [Bindings] (op : RepeatOp) {pc r k watch}
    (before : op.pre pc r) (cpu : Ascon.AtCPU watch r k)
    (source : ∀ b < op.sourceWidth, watch (rsi.read r + BitVec.ofNat 64 b))
    (dest : Accessible .Memory_Write k.external (rdi.read k) op.storeWidth)
    (i : StepInputs) : op.kernelPre pc k i := by
  have gprs : r.GPR = k.GPR := cpu.regs
  have src : rsi.read r = rsi.read k := congrArg (·[gprIndex 6]) gprs
  have dst : rdi.read r = rdi.read k := congrArg (·[gprIndex 7]) gprs
  have cx : rcx.read r = rcx.read k := congrArg (·[gprIndex 1]) gprs
  have ip : k.RIP = pc := cpu.rip.symm.trans (by cases op <;> exact before.rip)
  have df : DirectionFlagClear k.RFLAGS := (show dfBit r.RFLAGS = dfBit k.RFLAGS from cpu.direction).symm.trans
    (show dfBit r.RFLAGS = 0 by cases op <;> exact before.df)
  have nz : rcx.read k ≠ 0 := cx ▸ (show rcx.read r ≠ 0 by cases op <;> exact before.rcx)
  have dl : (rdi.read k).toNat + op.storeWidth ≤ 2^47 := by
    rw [← dst]
    cases op <;> exact Nat.le_trans before.write.low (show (2:Nat)^32 ≤ 2^47 by decide)
  have sl (copy : op.sourceWidth ≠ 0) : (rsi.read r).toNat + op.sourceWidth ≤ 2^47 := by
    cases op <;> first | contradiction | exact Nat.le_trans before.read.low (show (2:Nat)^32 ≤ 2^47 by decide)
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  cases op with
  | stosb | stosq => exact ⟨⟨ip, df, dl, dest, trivial⟩, nz⟩
  | movsb | movsq =>
    have low := sl (by decide)
    have bytes := read_of_watch cpu.bytes _ _ low source
    exact ⟨⟨ip, df, ⟨src ▸ low, src ▸ bytes⟩, dl, dest, trivial⟩, nz⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm

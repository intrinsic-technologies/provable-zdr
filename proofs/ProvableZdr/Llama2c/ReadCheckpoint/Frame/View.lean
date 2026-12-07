import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Basic
import ProvableZdr.Llama2c.Musl.Mman.Mmap

/-! # The frame of a non-fixed `mmap` wrapper call, from its kept prefix, view and return footprint. -/

namespace ProvableZdr.Llama2c.Basic.Frame
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ProvableZdr.Llama2c.Musl.Mman

theorem survives_of_view {c : Call} {m₄ z o : KernelData} {B : BitVec 64} {F : List Range}
    (kept : KeptBytes c.mem m₄ [(B, 64)]) (view : View m₄ z (MmapKeeps c)) (notFixed : (mmapArgs c.args).flags ≠ 0x32)
    (foot : KeptBytes z o F) (mapped : ∀ w ∈ F, Mapped c.mem w.1 w.2) :
    Survives c.mem o ((B, 64) :: F) := by
  have keeps (x : Nat) (hx : (Memory.space c.mem).mappingAt? x ≠ none) : MmapKeeps c x := by
    refine ⟨?_, fun e => (notFixed e).elim⟩
    cases e : (Memory.space c.mem).mappingAt? x with
    | none => exact (hx e).elim
    | some mp => exact ⟨mp, rfl⟩
  have zmap (x : Nat) (hx : (Memory.space c.mem).mappingAt? x ≠ none) :
      (Memory.space z).mappingAt? x = (Memory.space c.mem).mappingAt? x := by
    rw [view.maps x (keeps x hx), kept.space]
  have zloc (x : Nat) (hx : (Memory.space c.mem).mappingAt? x ≠ none) :
      Memory.location (Memory.space z) x = Memory.location (Memory.space c.mem) x := by
    unfold Memory.location AddressSpace.resolve; rw [zmap x hx]
  refine ⟨fun a lo hm _ => by rw [foot.space]; exact zmap _ hm, fun a lo hm hap => ?_⟩
  have ma : Mapped c.mem a 1 := ⟨by omega, fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using hm⟩
  have zl : memByte z a = memByte m₄ a := by
    have := view.load (n := 8) (by omega) (fun i hi => keeps _ (ma.2 i hi))
    simp [memLoad] at this
    exact UInt8.toBitVec_inj.mp this
  rw [foot.bytes a lo (fun w hw => Apart.of_locations zloc ma (mapped w hw) (hap w (List.mem_cons_of_mem _ hw))), zl]
  exact kept.bytes a lo (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hap _ List.mem_cons_self)

end ProvableZdr.Llama2c.Basic.Frame

namespace ProvableZdr.Llama2c.Basic.Frame
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

theorem currentSpace_expiredKernel (k : KernelData) (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline)
    (time : TimeState) : (expiredKernel k file state deadline time).currentSpace? = k.currentSpace? := by
  obtain ⟨t, c, -, s, -⟩ := expiredKernel_kept k file state deadline time
  have tk : (expiredKernel k file state deadline time).task? = k.task? := by
    funext x; unfold KernelData.task?; rw [t]
  simp only [KernelData.currentSpace?, KernelData.currentTask?, KernelData.space?, tk, c, s]

theorem space_expiredKernel (k : KernelData) (file : OpenFileId) (state : Timerfd.State) (deadline : Deadline)
    (time : TimeState) : Memory.space (expiredKernel k file state deadline time) = Memory.space k := by
  unfold Memory.space; rw [currentSpace_expiredKernel]

/-- A timer expiry after the return keeps the frame. -/
theorem Survives.expiredKernel {m o : KernelData} {W : List Range} (h : Survives m o W) (file : OpenFileId)
    (state : Timerfd.State) (deadline : Deadline) (time : TimeState) :
    Survives m (VM.expiredKernel o file state deadline time) W :=
  h.congr (currentSpace_expiredKernel o file state deadline time) (expiredKernel_kept o file state deadline time).2.2.2.2.1

end ProvableZdr.Llama2c.Basic.Frame

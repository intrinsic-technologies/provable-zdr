import ProvableZdr.Llama2c.Compute.Quantize.Round
import ProvableZdr.Llama2c.Compute.Quantize.Store

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.quantize

variable {img : Image KernelData} {π : Placement} {m₀ m : KernelData} {b : Buffers}
variable (lookup : img.func "quantize" = some (ir π))
variable (round : img.func "roundf" = some (Img.Fn.roundf.ir (Musl.Libm.placement π.sym "roundf")))
variable (p : MemoryPre img.code π m₀ b)
include lookup round p

/-- All 64 calls to roundf in the byte-writing loop. The postcondition describes the
complete writes accumulated since entry, including earlier groups. -/
theorem bytes {g : Nat} (v : Regs) (h : GroupRegs b g v) (gs : word v 1 = 64)
    (ctr : word v 15 = 0) (gBound : g < b.count/64) (mx : MxcsrMasked v) (mem : BodyMem b m₀ m) :
    ∃ w m', StepsLe img 2880 (atBlock 7 (b7 π) v m) (atBlock 9 (b9 π) w m') ∧
      BodyMem b m₀ m' ∧ GroupRegs b g w ∧ word w 1 = 64 ∧ savedControls w = savedControls v := by
  have loop (remaining : Nat) (positive : 0 < remaining) (i : Nat) (sum : i+remaining = 64)
      (u : Regs) (k : KernelData) (regs : GroupRegs b g u) (stepSize : word u 1 = 64)
      (pos : word u 15 = BitVec.ofNat 64 i) (maskIn : MxcsrMasked u) (frame : BodyMem b m₀ k) :
      ∃ w k', StepsLe img (45*remaining) (atBlock 7 (b7 π) u k) (atBlock 9 (b9 π) w k') ∧
        BodyMem b m₀ k' ∧ GroupRegs b g w ∧ word w 1 = 64 ∧ savedControls w = savedControls u := by
    induction remaining generalizing i u k with
    | zero => omega
    | succ n ih =>
      obtain ⟨a,ka,called,fa,ra,idx,ii,ca⟩ := roundElement lookup p round u regs stepSize pos gBound (by omega) maskIn frame
      obtain ⟨z,kz,wrote,fz,rz,gsz,iz,cz⟩ := storeElement lookup p a ra idx ii gBound (by omega)
        (MxcsrMasked.of_saved ca maskIn) fa
      cases n with
      | zero =>
        rw [ite_eq_right (by omega : ¬i+1 < 64)] at wrote
        exact ⟨z,kz,called.trans wrote,fz,rz,gsz,cz.trans ca⟩
      | succ n =>
        rw [ite_eq_left (by omega : i+1 < 64)] at wrote
        obtain ⟨w,kw,tail,fw,rw_,gsw,cw⟩ := ih (by omega) (i+1) (by omega) z kz rz gsz iz
          (MxcsrMasked.of_saved (cz.trans ca) maskIn) fz
        exact ⟨w,kw,((called.trans wrote).trans tail).mono (by omega),fw,rw_,gsw,cw.trans (cz.trans ca)⟩
  exact loop 64 (by decide) 0 rfl v m h gs ctr mx mem

end ProvableZdr.Llama2c.Compute.Quantize

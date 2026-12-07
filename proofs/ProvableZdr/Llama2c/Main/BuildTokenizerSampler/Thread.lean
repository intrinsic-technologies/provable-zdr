import ProvableZdr.Llama2c.Img.Instrs
import LinuxUserProofs.VM.Context

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

abbrev VMState := LinuxUserProofs.VM.State Img.image

/-- At an ordinary-instruction cut the running thread and the physical processor agree. -/
structure AtThread (tid : Tid) (x : VMState) (t : Thread KernelData) : Prop where
  agrees : Agrees Img.instrs.lifting x
  running : Running x tid t

theorem AtThread.relation {tid x t} (h : AtThread tid x t) : ThreadRel Img.instrs 0 t x.machine := by
  obtain ⟨task, found, user⟩ := h.running.user
  have store := ((h.agrees.tasks tid _ h.running.position).user found user).2.2.2.2.2
  have rel := h.agrees.instrRel h.running.current h.running.position found user
  rw [Thread.withStore_eq_self store] at rel
  exact ⟨rel.boundary.congr (by rw [install_rip]; rfl) (fun r => (Reg.read_install r _ default).symm),
    rel.store, ⟨rel.user, fun _ _ => ReadyMidRepAt.of_inputs rel.ready, rel.rep, rel.fsgs⟩, rel.code⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

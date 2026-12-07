import ProvableZdr.Llama2c.Basic.Space.Reply
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileData

namespace ProvableZdr.Llama2c.BuildTokenizer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.ReadFileVector Musl.Stdio.ReadRequest

/-- `ReadFile.Data` preserves code in the caller's address space using only
    the destination `Writable` guards, with no global `CodeApart`. -/
theorem data_spaceReturn {c k buf size pages raw out tid} {f : File c k}
    (d : ReadFile.Data f buf size pages raw out)
    (cur : k.current = some tid)
    (left : ∀ x ∈ code, Apart k x.1 1 (word c.args 6) (directLength c))
    (right : Writable code k buf 1024) :
    ProvableZdr.Llama2c.Basic.Space.SpaceReturn image k out tid := by
  cases d with
  | error _ => exact ⟨rfl, rfl, rfl, fun _ _ hc => hc⟩
  | copied n mid _ _ _ fr _ _ =>
    obtain ⟨b, eqMid⟩ := fr.eq
    refine ⟨by rw [KernelData.setOpenFileOffset, eqMid],
      by rw [KernelData.setOpenFileOffset, eqMid],
      by rw [KernelData.setOpenFileOffset, eqMid], ?_⟩
    intro task htask hc
    obtain ⟨space, hspace, hbytes⟩ := hc
    have hsel : k.currentSpace? = some space := by
      simpa only [KernelData.currentSpace?, KernelData.currentTask?, cur, Option.bind_some, htask] using hspace
    have hview : Memory.space k = space := congrArg (fun o : Option AddressSpace => o.getD {}) hsel
    refine ⟨space, by simpa [KernelData.setOpenFileOffset, KernelData.space?, eqMid] using hspace, fun x hx => ?_⟩
    obtain ⟨hlow, mp, hmp, hexec, hbyte⟩ := hbytes x hx
    refine ⟨hlow, mp, hmp, hexec, ?_⟩
    have hmb := fr.bytes x.1 hlow (fun w hw => by
      simp only [ReadFile.kernelWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact left x hx
      · exact right.2.2 x hx)
    rw [memByte_kernel _ _ hlow, memByte_kernel _ _ hlow, fr.space, hview] at hmb
    simpa [KernelData.setOpenFileOffset, eqMid] using hmb.trans hbyte

end ProvableZdr.Llama2c.BuildTokenizer

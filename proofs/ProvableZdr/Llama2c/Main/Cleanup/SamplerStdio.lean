import ProvableZdr.Llama2c.Main.Cleanup.ReleaseStdio
import ProvableZdr.Llama2c.Main.Cleanup.SamplerPost

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86 X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Musl.Stdio Mallocng Llama2c.Calls

/-- Free preserves each FILE word, both pipe queues and pending-output charges.
    The list head passed by the caller is the one read from this entry. -/
theorem samplerStdio {l H s z o J} (files : Concrete.StdioInv l s H)
    (resources : Resources l s (reg s .rsp+8))
    (old : HeapInv (heapEnv l) s.external H)
    (post : HeapPost (freeCallAt l H s) o J freeScratch none)
    (store : z.external=o.store) (pipes : PipeFrame l z) : Concrete.StdioInv l z J := by
  let hc := freeCallAt l H s
  have perms : ProvableZdr.Llama2c.MapWeights.Permissions (heapEnv l) s.external o.store :=
    ProvableZdr.Llama2c.MapWeights.Permissions.heap (c:=hc) old post
  have bytes : BytesKept s.external o.store FileHeap.staticRanges := fun r member =>
    post.keep r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ member)))
  have floor : 0x416fe0≤(scratchBase hc freeScratch).toNat := by
    let base := reg s .rsp+8
    have pos := resources.window.at_ (k:=3152) (by decide)
    have stack := resources.stackBase
    change ((base+968)-3152).toNat=(base+968).toNat-3152 at pos
    change 0x419000≤(base+968).toNat-32712 at stack
    rw [scratchBase,freeCallAt_rsp]
    rw [show reg s .rsp-BitVec.ofNat 64 freeScratch=(base+968)-3152 by dsimp only [base,freeScratch]; bv_omega,pos]
    omega
  have image := ReleaseImage.ofHeap (l:=l) (c:=hc) rfl rfl old post floor
  apply stdioAfterRelease files (store ▸ perms) (store ▸ bytes) (store ▸ image) pipes
  intro id _
  unfold Llama2c.pipeBytes KernelData.pipe?
  rw [store,post.frame.pipes]; rfl

end ProvableZdr.Llama2c.Main.Cleanup

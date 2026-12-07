import ProvableZdr.Llama2c.Compute.Greedy.Dispatch
import ProvableZdr.Llama2c.Compute.Greedy.Scan
import ProvableZdr.Llama2c.Img.Image

namespace ProvableZdr.Llama2c.Compute.Greedy
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private theorem lookupChat : image.func "chat" = some (Fn.chat.ir place_chat) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.chat.fn, place_chat⟩)
    (i := entries.findIdx (fun e => e.fn.name == "chat")) rfl

/-- The entire inlined greedy sampling path after either call to forward. The only application
data it reads are the sampler's two fields and the 32,000 logits in the returned buffer. -/
theorem sampleFrame (s : Site) (v : Regs) {m : KernelData}
    (temp : memLoad m (word v 13 + 16) 32 = 0) (r : Readable m (word v 13 + 16) 4)
    (vocab : memLoad m (word v 13) 32 = 32000) (sampler : Readable m (word v 13) 4)
    (logits : Readable m (word v 0) (4*32000)) (mx : MxcsrMasked v) :
    ∃ w, StepsLe image 256004 (s.atPhase .temperature place_chat v m) (s.atPhase .finish place_chat w m) ∧
      (s.index w).toNat < 32000 ∧ SiteFrame s v w := by
  have first : Readable m (word v 0) 4 := logits.sub (by omega) (by omega)
  obtain ⟨u, setup, h, frame⟩ := dispatchFrame lookupChat s v temp r vocab sampler first mx
  obtain ⟨w, body, range, last⟩ := scanFrame lookupChat s u (word v 0) logits (MxcsrMasked.of_saved frame.controls mx)
    h.counter h.seed h.logits h.vocab
  exact ⟨w, setup.trans body, range, frame.trans last⟩

theorem sample (s : Site) (v : Regs) {m : KernelData}
    (temp : memLoad m (word v 13 + 16) 32 = 0) (r : Readable m (word v 13 + 16) 4)
    (vocab : memLoad m (word v 13) 32 = 32000) (sampler : Readable m (word v 13) 4)
    (logits : Readable m (word v 0) (4*32000)) (mx : MxcsrMasked v) :
    ∃ w, StepsLe image 256004 (s.atPhase .temperature place_chat v m) (s.atPhase .finish place_chat w m) ∧
      (s.index w).toNat < 32000 ∧ Frame v w := by
  obtain ⟨w,path,r,kept⟩ := sampleFrame s v temp r vocab sampler logits mx
  exact ⟨w,path,r,kept.toFrame⟩

end ProvableZdr.Llama2c.Compute.Greedy

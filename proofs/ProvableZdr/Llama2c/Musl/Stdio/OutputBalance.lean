import ProvableZdr.Llama2c.Musl.Stdio.OutputChange

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

theorem OutputRetained.ofSpace {k m p fs ws} (g : OutputRetained k p fs ws) (view : Memory.space m=Memory.space k) :
    OutputRetained m p fs ws :=
  ⟨fun r hr w hw => Apart.of_space' view (g.globals r hr w hw),fun w hw => Apart.of_space' view (g.stdin w hw),
   fun q h ne w hw => Apart.of_space' view (g.other q h ne w hw),fun f h w hw => Apart.of_space' view (g.heap f h w hw)⟩

theorem preserveOutputBound {k m p files ws s H phase n} (inv : StdioInv s (FileHeap.owns H) files phase k)
    (fr : KeptBytes k m ws) (g : OutputRetained k p files ws) (which : p=stdout ∨ p=stderr)
    (updated : ∀ {kind}, FileRep k p kind → (kind=.stdout ∨ kind=.stderr) → FileRep m p kind)
    (limit : pending m p≤pending k p+n)
    (room : written s k+pending k stdout+pending k stderr+n≤Spec.Llama2c.outMax) :
    StdioInv s (FileHeap.owns H) files phase m := by
  obtain ⟨_,eq⟩ := fr.eq
  apply preserveOutputState inv fr.space (fun h a => fr.load h a) ?_ ?_ g which updated ?_ room
  · intro fd target h
    obtain ⟨tab,entry,desc,t,slot,found,type⟩ := h; rw [eq]; exact ⟨tab,entry,desc,t,slot,found,type⟩
  · rw [eq]; exact inv.queue
  · have same : written s m=written s k := by rw [eq]; rfl
    rw [same]; omega

end ProvableZdr.Llama2c.Musl.Stdio

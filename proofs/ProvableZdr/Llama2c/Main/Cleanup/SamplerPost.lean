import ProvableZdr.Llama2c.Main.Cleanup.SamplerPre
import ProvableZdr.Llama2c.Calls.Code

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng Llama2c.Calls

theorem mainCodeForeign (l : Launch) (x) (atCode : x ∈ Img.code) :
    Musl.Stdio.FileHeap.Foreign (heapEnv l) x.1 1 := by
  obtain ⟨lo,hi⟩ := code_bounds x atCode
  refine ⟨(0x401000,0x11056),List.mem_cons_of_mem _ (List.mem_cons_self ..),lo,?_⟩
  change x.1.toNat+1 ≤ 0x401000+69718
  omega

/-- Each main-frame word is protected by the native free's keep list.
This includes the sampler field, both objects, the six saved registers and RET. -/
theorem samplerKeptWord {l H s o J off bits}
    (post : HeapPost (freeCallAt l H s) o J freeScratch none) (bound : off+bits/8 ≤ 976) :
    memLoad o.store ((reg s .rsp+8)+BitVec.ofNat 64 off) bits =
      memLoad s.external ((reg s .rsp+8)+BitVec.ofNat 64 off) bits :=
  Musl.Stdio.FileHeap.fieldKept post.keep (List.mem_cons_of_mem _ (List.mem_cons_self ..)) bound

/-- The same model mapping is still present and outside every surviving heap
region. Its pointer is read from the protected transformer object. -/
theorem samplerMapped {l H s o J} (post : HeapPost (freeCallAt l H s) o J freeScratch none)
    (mapped : MappedModel l H s.external (modelBase s.external (reg s .rsp+8))) :
    MappedModel l J o.store (modelBase o.store (reg s .rsp+8)) := by
  let base := reg s .rsp+8
  have field : modelBase o.store base = modelBase s.external base := by
    change memLoad o.store (base+80+272) 64 = memLoad s.external (base+80+272) 64
    rw [BitVec.add_assoc]
    exact samplerKeptWord post (off:=352) (by decide)
  obtain ⟨regions,read⟩ := post.keepAfter (modelBase s.external base,mappingLength) (List.mem_cons_self ..)
  rw [show modelBase o.store (reg s .rsp+8) = _ from field]
  exact ⟨mapped.1,mapped.2.1,mapped.2.2.1,regions,read⟩

private theorem savedFS {v w : Regs} (ctrl : savedControls v = savedControls w) :
    word v 53 = word w 53 := congrArg Prod.fst ctrl

/-- Rebuild the caller's stack window, TLS and DF after free returns.
The RET successor supplies only its relation to the native output registers and store. -/
theorem samplerResources {l H s o J} {t : KernelState} (h : Resources l s (reg s .rsp+8))
    (inv : HeapInv (heapEnv l) s.external H) (post : HeapPost (freeCallAt l H s) o J freeScratch none)
    (memory : t.external = o.store) (sp : reg t .rsp = reg s .rsp+8)
    (fs : word (argsOf (Machine.ThreadContext.capture t)) 53 = word o.values 53)
    (df : (argsOf (Machine.ThreadContext.capture t))[22].get 1 = o.values[22].get 1) :
    Resources l t (reg t .rsp) := by
  let c := freeCallAt l H s
  let base := reg s .rsp+8
  have w := h.window
  have lowStack : Musl.Stdio.FileHeap.Foreign c.E ((base+968)-32712) 32712 := by
    obtain ⟨r,member,lo,hi⟩ := h.foreignStack
    exact ⟨r,member,lo,Nat.le_trans (Nat.add_le_add_left (by decide : 32712 ≤ 32712+56) _) hi⟩
  have kept : CalleeSavedKept c.call.args o.values := post.returns.2.2
  have ctrl : savedControls o.values = savedControls c.call.args := kept.2.2.2.2.2.2
  have tls := savedFS ctrl
  rw [sp]
  refine ⟨fs.trans (tls.trans h.fs),memory ▸ post.errno,df.trans post.df,h.aligned,
    ?_,h.foreignStack,h.stackBase⟩
  rw [memory]
  refine ⟨w.low,w.high,?_,?_,post.inj⟩
  · exact Musl.Stdio.FileHeap.foreignReadable (c:=c) inv post h.foreignStack w.read
  · exact Musl.Stdio.FileHeap.foreignWritable (c:=c) inv post lowStack w.write (mainCodeForeign l)

end ProvableZdr.Llama2c.Main.Cleanup

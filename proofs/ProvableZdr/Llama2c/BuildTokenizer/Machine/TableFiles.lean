import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontSeams
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontInodes
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontOpenRoom
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontStdio
import ProvableZdr.Llama2c.Basic.PageZero

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Musl.Stdio Mallocng Llama2c.Main.BuildTokenizerSampler

private theorem pathAfterTable {c o J base p name} (post : HeapPost c o J) (kept : (p,8) ∈ c.keep)
    (old : ParsedPath c.H c.call.mem base p name) : ParsedPath J o.store base p name := by
  obtain ⟨apart,read⟩ := post.keepAfter _ kept
  obtain ⟨_,slash,file,zero,lo,hi,off⟩ := old
  have byte (i : Nat) (ok : i+8/8 ≤ 8) :
      memLoad o.store (p+BitVec.ofNat 64 i) 8 = memLoad c.call.mem (p+BitVec.ofNat 64 i) 8 :=
    FileHeap.fieldKept post.keep kept ok
  have firstByte : memLoad o.store p 8 = memLoad c.call.mem p 8 := by simpa using byte 0 (by decide)
  refine ⟨read,firstByte.trans slash,
    (byte 1 (by decide)).trans file,(byte 2 (by decide)).trans zero,lo,hi,?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl|hr
  · exact off _ List.mem_cons_self
  · obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hr
    exact apart r mem

/-- The next builder block still has an unopened tokenizer file. Its path,
    the next available descriptor and the static FILEs survive this actual
    table allocation, including the null-return arm. -/
theorem BeforeFopen.afterTable {l entry s z c o J} (prior : BeforeFopen l entry c.H s)
    (before : BeforeChat s.external) (pre : (mallocSpec replyRule).pre c c.call.args c.call.mem)
    (post : HeapPost c o J) (env : c.E = heapEnv l) (tp : c.tp = 0x418078)
    (input : c.call.mem = s.external) (out : o.store = z.external)
    (floor : 0x416fe0 ≤ (scratchBase c).toNat)
    (statics : ∀ r ∈ FileHeap.staticRanges, r ∈ c.keep)
    (path : (reg (atPrefix l entry) .rsi,8) ∈ c.keep) (physical : Calls.AllocatorReplies.PhysicalFacts l z) :
    BeforeFopen l entry J z ∧ BeforeChat z.external := by
  obtain ⟨files,pristine,bc⟩ := tableStdio prior.streams prior.pristine before pre.1.inv post
    env tp input out floor statics physical.pipe
  let ptr := reg (atPrefix l entry) .rsi
  have started : ParsedPath c.H c.call.mem (reg (atPrefix l entry) .rsp+8) ptr 116 := input ▸ prior.path
  have next := pathAfterTable post path started
  have room : Nonempty (OpenEntry.KernelRoom c.call.mem ptr true) := input ▸ prior.openRoom
  have inside : FileHeap.Covered c.keep ptr 8 := ⟨ptr,8,0,path,by simp,by decide⟩
  obtain ⟨opened⟩ := room
  have covered := openRoomAfterTable post (fun r hr => (pre.1.keepApartAtLeastOne r hr).1)
    inside started.1 opened
  have hole : Basic.PageZeroUnmapped c.call.mem := input ▸ prior.zero
  have zero := hole.afterHeap post pre.1.inv.1
  exact ⟨⟨files,pristine,out ▸ next,out ▸ covered,tokenizerUnmapped physical,out ▸ zero⟩,bc⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine

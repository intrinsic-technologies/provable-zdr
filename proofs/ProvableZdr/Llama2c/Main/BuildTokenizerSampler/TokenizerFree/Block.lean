import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Span
import ProvableZdr.Llama2c.BuildTokenizer.FreeEdges

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Cleanup Llama2c.BuildTokenizer.Free

/-- Every strict prefix of a completed tokenizer block still has the same
function name. The destination may be the free wrapper. -/
theorem blockSpan {l row H b label body v m outer u bound}
    (closed : heapCallsClosed l row)
    (registered : (Img.Fn.free_tokenizer.ir Img.place_free_tokenizer).blocks label=some (body Img.place_free_tokenizer))
    (go : (Llama2c.BuildTokenizer.Free.block label body v m outer).blockStep Img.image=.next u)
    (size : max 1 ((Img.Fn.free_tokenizer.counts label).length) ≤ bound)
    (resume : ∀ p x, AtCursor l row p H u x → RowSuffix l .freeTokenizer (atPrefix l row) b p x) :
    ∀ p x, AtCursor l row p H (Llama2c.BuildTokenizer.Free.block label body v m outer) x →
      RowSuffix l .freeTokenizer (atPrefix l row) (b+ordinaryCost l bound) p x := by
  let F := Img.Fn.free_tokenizer.ir Img.place_free_tokenizer
  let t := Llama2c.BuildTokenizer.Free.block label body v m outer
  have path := StepsN.of_blockStep (F:=F) Llama2c.BuildTokenizer.Free.lookup go
  intro p x at_
  refine RowSuffix.weaken (span closed path ?_ resume p x at_) ?_
  · intro j z pre short
    by_cases zero : (F.counts label).length=0
    · change j<max 1 ((F.counts label).length-0) at short
      rw [zero] at short
      have eq : j=0 := by omega
      subst j; cases pre; rfl
    · have loc := localBlocks label _ registered
      apply (localInsideBlock (F:=F) pre Llama2c.BuildTokenizer.Free.lookup ?_ loc).1
      change j<max 1 ((F.counts label).length-0) at short
      change 0+j<(F.counts label).length
      omega
  · change b + ordinaryCost l (max 1 ((Img.Fn.free_tokenizer.counts label).length-0)) ≤ _
    simpa only [ordinaryCost,Nat.sub_zero] using Nat.add_le_add_left (Nat.mul_le_mul_right (1+armedCount l.initial.external) size) b

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree

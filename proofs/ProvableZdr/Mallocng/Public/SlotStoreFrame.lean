import ProvableZdr.Mallocng.Public.CallerStore

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot)

def InnerWrite (c : HeapCall) (H : HeapState) (w : Range) :=
  Below c 128 w ∨ Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w

theorem inner_fields {c m H sc w} (hp : HeapPre c c.call.args c.call.mem)
    (mem : MemoryState c m H) (caller : SlotCaller c m H sc) (sub : Within w (scratchBase c,stackScratch)) :
    ∀ f∈H.fields, NumDisjoint f.range w := by
  have apart := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
  have same (a : Range) : Within a a := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have ext : Within w (scratchBase c,stackScratch+8) := ⟨sub.1,by have := sub.2; dsimp only at *; omega⟩
  exact mem.inv.1.layout.apart_fields (fun f hf => NumDisjoint.within (same _) sub (apart.2.2 f hf))
    (NumDisjoint.within (same _) sub apart.1.symm) (fun r hr => NumDisjoint.within (same _) ext (caller.stackRegions r hr))

theorem inner_store_frame {c m z H J sc W} (hp : HeapPre c c.call.args c.call.mem)
    (mem : MemoryState c m H) (caller : SlotCaller c m H sc) (kb : KeptBytes m z W)
    (writes : ∀ w∈W, InnerWrite c H w) (inv : HeapInv c.E z J)
    (regions : J.regions=H.regions) (allocs : J.allocs=H.allocs) (base : J.dataBase=H.dataBase) :
    MemoryState c z J ∧ SlotCaller c z J sc := by
  have old : CallerMemory c m H :=
    ⟨mem,caller.read,caller.write,caller.stackRegions,caller.tlsRegions,caller.errnoRegions⟩
  obtain ⟨out,load⟩ := caller_stores 128 (by decide) (by decide) hp old kb writes inv regions allocs base
  have sub := stack_within (i:=60) (n:=4) hp (by decide) (by decide)
  have ext : Within (c.call.rsp-60,4) (scratchBase c,stackScratch+8) :=
    ⟨sub.1,Nat.le_trans sub.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
  have cls := load 60 32 (by decide) ext (Nat.le_trans sub.2 caller.read.1)
  exact ⟨out.toMemoryState,cls.trans caller.savedClass,out.read,out.write,out.stackRegions,out.tlsRegions,out.errnoRegions⟩

end ProvableZdr.Mallocng.Malloc.Public

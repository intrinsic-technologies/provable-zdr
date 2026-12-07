import ProvableZdr.Mallocng.AllocSlot.MappedReads
import ProvableZdr.Mallocng.AllocSlot.MappedActive
import ProvableZdr.Mallocng.AllocSlot.GroupBacking
import ProvableZdr.Mallocng.AllocMeta.Frame

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes Range)

/-- Memory after blocks 67 and 68. -/
def mappedSetup (m : KernelData) (addr : BitVec 64) (pages : Nat) : KernelData :=
  bumpMmapCounter (memStore m (addr+32) (mappedWord pages (memLoad m (addr+32) 64)))

theorem mappedSetup_kept (m : KernelData) (addr : BitVec 64) (pages : Nat) :
    KeptBytes m (mappedSetup m addr pages) [(addr+32,8),(ctxAddr+12,4)] :=
  (KeptBytes.store m _ _).trans (KeptBytes.store _ _ _)

theorem mappedSetup_raw {m : KernelData} {addr : BitVec 64} (pages : Nat)
    (inj : AllInjective m) (wr : Writable image.code m (addr+32) 8)
    (apart : NumDisjoint (addr+32,8) (ctxAddr+12,4)) :
    memLoad (mappedSetup m addr pages) (addr+32) 64=mappedWord pages (memLoad m (addr+32) 64) := by
  let w := mappedWord pages (memLoad m (addr+32) 64)
  let z := memStore m (addr+32) w
  have last : KeptBytes z (mappedSetup m addr pages) [(ctxAddr+12,4)] := .store _ _ _
  refine (last.load_disj (inj.of_space (KeptBytes.store m (addr+32) w).space) wr.1 ?_).trans
    (memLoad_memStore_kernel image.code _ _ (by decide) (by decide) w wr)
  intro u hu; obtain rfl := List.mem_singleton.mp hu
  exact ⟨by decide,apart⟩

theorem mappedSetup_oldInv {E H m} (inv : HeapInv E m H) (inj : AllInjective m) (addr : BitVec 64) (pages : Nat)
    (issued : H.Issued addr) (fresh : addr∉H.metaAddrs++H.freeAddrs) :
    HeapInv E (mappedSetup m addr pages) H := by
  let k := mappedSetup_kept m addr pages
  have counter := initContext_apart inv.1.layout (sc:=0) (by decide) (Or.inr rfl)
  have lo := inv.1.layout.unused_low issued fresh
  have start : (addr+32).toNat=addr.toNat+32 := toNat_add_small (c:=32) (by unfold Memory.userLimit metaBytes at lo; omega)
  have inside : Within (addr+32,8) (addr,metaBytes) := ⟨by dsimp only; omega,by dsimp only [metaBytes]; omega⟩
  refine ⟨inv.1,inv.2.1.frame inj k ?_,inv.2.2.of_kept k⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl|tail
  · exact ⟨Nat.le_trans inside.2 lo,fun f hf =>
      NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ inside (inv.1.layout.unused_apart issued fresh hf)⟩
  · obtain rfl := List.mem_singleton.mp tail
    exact ⟨by decide,counter.2⟩

/-- A zero pair from alloc_meta supplies both individual null links, even
if the remaining bytes of that meta had previously been used. -/
theorem links_of_zero {m : KernelData} {addr : BitVec 64} (pair : memLoad m addr 128=0) :
    memLoad m addr 64=0 ∧ memLoad m (addr+8) 64=0 := by
  have low := LinuxUserProofs.VM.extractLsb'_memLoad m addr (n:=128) 0 64 (by decide) (by decide) (by decide)
  have high := LinuxUserProofs.VM.extractLsb'_memLoad m addr (n:=128) 64 64 (by decide) (by decide) (by decide)
  rw [pair] at low high
  exact ⟨by simpa using low.symm,high.symm⟩

end ProvableZdr.Mallocng.AllocSlot

import ProvableZdr.Llama2c.BuildTokenizer.VectorNull
import LinuxUserProofs.VM.LoadImage
import LinuxUserProofs.Memory.AddressSpace

namespace ProvableZdr.Llama2c.BuildTokenizer.VectorNull
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Memory

/-- Every present page up to and including the ELF header is a non-stack
    mapping. The header bounds the kernel's search for the first page. -/
structure LowPages (sp : AddressSpace) : Prop where
  header : sp.mapping? 0x400≠none
  nonStack : ∀ page≤0x400, ∀ mp, sp.mapping? page=some mp → mp.growsDown=false

theorem LowPages.first {sp : AddressSpace} (h : LowPages sp) {f mp}
    (hit : sp.mappings.getEntryGT? 0=some (f,mp)) : mp.growsDown=false := by
  obtain ⟨mapped,_,least⟩ := (entryGT_iff _ _ _ _).mp hit
  cases head : sp.mapping? 0x400 with
  | none => exact (h.header head).elim
  | some header =>
    have atHeader := (LinuxUserProofs.Memory.getElem?_mappings sp 0x400).trans head
    exact h.nonStack f (least _ _ atHeader (by decide)) mp
      ((LinuxUserProofs.Memory.getElem?_mappings sp f).symm.trans mapped)

/-- Null kernel copies see a hole and cannot expand the stack through
    the image, independently of the caller's mmap minimum. -/
theorem LowPages.access {k : KernelData} {sp} (h : LowPages sp) (n : Nat)
    (selected : k.currentSpace?=some sp) (hole : sp.mappingAt? 0=none) : AccessOk k .write 0 n := by
  intro t cur
  have sel : k.space? t.space=some sp := by simpa [KernelData.currentSpace?,cur] using selected
  have reach := emptyPrefix sp k.backing n hole
  constructor
  · simp [KernelData.pastEndStop?,sel,reach,hole,guard]
  · intro other found
    have same : other=sp := Option.some.inj (found.symm.trans sel)
    subst other
    right
    intro start count perm kind
    simp only [StackGrowth.accessOutcome,sel,reach,Nat.add_zero]
    intro grew
    split at grew <;> try contradiction
    unfold StackGrowth.outcome at grew
    simp only [sel,Nat.zero_div] at grew
    split at grew <;> try contradiction
    cases next : sp.mappings.getEntryGT? 0 with
    | none => simp [next] at grew
    | some pair =>
      obtain ⟨f,mp⟩ := pair
      simp [next,h.first next] at grew

/-- Either a kernel-enforced minimum or the mapping table rules out
    stack growth at the null destination. -/
def ZeroProtection (k : KernelData) (sp : AddressSpace) : Prop :=
  (∃ n, k.mmapMinAddr=.known n ∧ 0<n) ∨ LowPages sp

theorem ZeroProtection.access {k sp} (h : ZeroProtection k sp) (n : Nat)
    (cur : k.currentSpace?=some sp) (hole : sp.mappingAt? 0=none) : AccessOk k .write 0 n := by
  rcases h with ⟨minimum,eq,pos⟩|low
  · exact VectorNull.access k sp n minimum cur hole eq pos
  · exact low.access n cur hole

theorem ZeroProtection.kept {m k sp} (h : ZeroProtection m sp) (policy : k.mmapMinAddr=m.mmapMinAddr) :
    ZeroProtection k sp := h.imp_left (fun ⟨n,eq,pos⟩ => ⟨n,policy.trans eq,pos⟩)

end ProvableZdr.Llama2c.BuildTokenizer.VectorNull

import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Vocabulary
import ProvableZdr.Llama2c.ChatLoop.Decode.SafePrint
import ProvableZdr.Llama2c.Img.Evals137
import ProvableZdr.Llama2c.Img.Evals138

namespace ProvableZdr.Llama2c.ChatLoop.Decode
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Greedy (Site)
open ForwardSite (lookup)
set_option maxRecDepth 12000

def single (x : UInt8) : List UInt8 := if x=0 then [] else [x]

private theorem index : ∀ b : BitVec 8, cbwSpec 64 (b.setWidth 32+b.setWidth 32) =
    BitVec.ofNat 64 (2*b.toNat) := by decide +kernel

/-- The two bytes initialized in Tokenizer.byte_pieces spell either the
    empty C string (for byte zero) or the indicated one-byte C string. -/
theorem byteString {m p x} (read : Readable m p 2) (first : memLoad m p 8=x.toBitVec)
    (nul : memLoad m (p+1) 8=0) : CString m p (single x) := by
  by_cases zero : x=0
  · subst x
    refine ⟨by simp [single],read.sub (by omega) (by simp [single]),?_⟩
    intro i hi
    have : i=0 := by simp [single] at hi; omega
    subst i
    simpa [single] using first
  · simp only [single,ite_eq_right zero]
    refine ⟨by simp [Ne.symm zero],read,?_⟩
    intro i hi
    have cases : i=0 ∨ i=1 := by simp at hi; omega
    rcases cases with rfl | rfl
    · simpa using first
    · simpa using nul

noncomputable def encodedBlock (s : Site) (v : Regs) (m : KernelData) : Thread KernelData :=
  match s with
  | .initial => ⟨"chat",86,0,⟨v,b86 Img.place_chat,m⟩,[]⟩
  | .subsequent => ⟨"chat",98,0,⟨v,b98 Img.place_chat,m⟩,[]⟩

structure ByteFrame (s : Site) (v w : Regs) : Prop where
  kept : Keep v w
  df : w[22]=v[22]
  token : s=.subsequent → w[1]=v[1]

/-- Both successful scanf paths zero-extend the parsed byte, double it,
    and use the byte-pair table at offset 32 in the tokenizer. -/
theorem encoded {v m tok} (s : Site) (x : UInt8)
    (read : Readable m (word v 4+96) 1) (value : memLoad m (word v 4+96) 8=x.toBitVec)
    (slot : Readable m (word v 4+32) 8) (tokenizer : memLoad m (word v 4+32) 64=tok) :
    ∃ w, StepsLe Img.image 6 (encodedBlock s v m) (Filter.block s .first w m) ∧
      Filter.pointer s w=byteAddress tok x ∧ ByteFrame s v w := by
  have step : ∃ w, (encodedBlock s v m).blockStep Img.image=.next (Filter.block s .first w m) ∧
      Filter.pointer s w=byteAddress tok x ∧ ByteFrame s v w := by
    unfold word at read value slot tokenizer
    cases s <;> simp only [encodedBlock,Filter.block,Filter.label,Filter.body,Thread.blockStep_enter lookup]
    all_goals first | rw [b86_eval] | rw [b98_eval]
    all_goals rw [ite_eq_left read,ite_eq_left slot,value,tokenizer,index]
    all_goals
      refine ⟨?_,?move,?_,?frame⟩
      case move =>
        simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
        rfl
      · rfl
      case frame =>
        refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
        intro h; cases h <;> rfl
  obtain ⟨w,go,ptr,regs⟩ := step
  cases s <;> exact ⟨w,StepsLe.blockAt lookup go (by decide),ptr,regs⟩

/-- From a successful byte conversion to the correct printf or fflush site.
    The selected token in ECX survives the subsequent-position path. -/
theorem encodedPrint {v m tok} (s : Site) (x : UInt8) (read : Readable m (word v 4+96) 1)
    (value : memLoad m (word v 4+96) 8=x.toBitVec) (slot : Readable m (word v 4+32) 8)
    (tokenizer : memLoad m (word v 4+32) 64=tok)
    (str : CString m (byteAddress tok x) (single x)) :
    ∃ w, StepsLe Img.image 17 (encodedBlock s v m)
        (Filter.block s (if Filter.emits (single x) then .print else .flush) w m) ∧
      Filter.pointer s w=byteAddress tok x ∧ ByteFrame s v w := by
  obtain ⟨u,go,ptr,first⟩ := encoded s x read value slot tokenizer
  obtain ⟨w,test,last⟩ := Filter.safePrint (ptr.symm ▸ str)
  exact ⟨w,go.trans test,(last.ptr s).trans ptr,first.kept.trans last.saved,last.df.trans first.df,
    fun h => last.rcx.trans (first.token h)⟩

end ProvableZdr.Llama2c.ChatLoop.Decode

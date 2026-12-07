import ProvableZdr.Llama2c.ChatLoop.Prompt.Template
import ProvableZdr.Llama2c.Musl.Fmt.Print.Spec

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Fmt.Print

def tables : List ElfWord := [lockAndLbf,stateWord .pointer,popWord .pointer,conversionWord .pointer]

/-- The FILE lock/lbf initializer and all three string conversion tables in
    B3's sprintf entry predicate are present in the actual loaded ELF. -/
theorem tablesOfImage {m : KernelData} (ro : Mallocng.RodataAtLaunch m) :
    ∀ w∈tables, TableAt m w [] := by
  intro w member
  have bounds : 0x413000≤w.addr.toNat ∧ w.addr.toNat+w.size≤0x415de8 ∧
      Mallocng.romLoad w.addr.toNat (8*w.size)=w.value := by
    simp only [tables,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl <;> decide +kernel
  have width : 8*w.size/8=w.size := by omega
  exact ⟨ro.access _ _ bounds.1 bounds.2.1,(ro.load _ (8*w.size) bounds.1 (by rw [width]; exact bounds.2.1)).trans bounds.2.2,by simp⟩

theorem tablesAtLaunch {s : KernelState} {tid : Tid} {input : Loader.Input} {launch : Loader.Launch}
    (loaded : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) :
    ∀ w∈tables, TableAt s.external w [] :=
  tablesOfImage (Mallocng.rodataAtLaunch loaded)

/-- Carry B3's conditions on a table word through a framed store update. -/
theorem tableAfterWrites {m n w W U} (table : TableAt m w U) (frame : KeptBytes m n W)
    (apart : ∀ r∈W, Apart m w.addr w.size r.1 r.2) : TableAt n w U := by
  have width : 8*w.size/8=w.size := by omega
  refine ⟨frame.readable table.readable,Eq.trans (frame.load ?_ ?_) table.load,
    fun r member => Apart.of_space' frame.space (table.apart r member)⟩
  · rw [width]; exact table.readable.1
  · rw [width]; exact apart

end ProvableZdr.Llama2c.ChatLoop.Prompt

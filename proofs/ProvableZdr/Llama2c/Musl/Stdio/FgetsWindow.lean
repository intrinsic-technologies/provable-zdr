import ProvableZdr.Llama2c.Musl.Stdio.FgetsScanRoom
import ProvableZdr.Llama2c.Musl.Stdio.UflowFrame
import ProvableZdr.Llama2c.Musl.Stdio.UflowInv
import ProvableZdr.Llama2c.Musl.Fn.MemchrSpan

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The initial byte came from __uflow. The complete remaining part of a
nonempty prompt in the FILE is the body tail followed by exactly one LF. -/
structure Window (m : KernelData) (tail : List UInt8) : Prop where
  pos : field m stdin 8 64 = first
  last : field m stdin 16 64 = first + BitVec.ofNat 64 (tail.length+1)
  readable : Readable m first (tail.length+1)
  bytes : ∀ i (hi : i < (tail ++ [10]).length), memLoad m (first+BitVec.ofNat 64 i) 8 = (tail ++ [10])[i].toBitVec

theorem Window.span {m tail} (h : Window m tail) (lf : (10 : UInt8) ∉ tail) :
    Memchr.Span m first (tail.length+1) tail.length 10 := by
  have low := h.readable.1
  have sub (i len : Nat) (hi : i < tail.length+1) (fits : i+len ≤ tail.length+1) :
      Readable m (first+BitVec.ofNat 64 i) len := by
    have addr := toNat_add_ofNat low hi
    apply h.readable.sub <;> omega
  refine ⟨by omega,fun i _ hi => sub _ 1 hi (by omega),fun i hi _ bound => sub _ 8 (by omega) bound,?_,?_⟩
  · intro i hi eq
    have byte := h.bytes i (by simp; omega)
    rw [List.getElem_append_left hi] at byte
    have val : tail[i] = 10 := UInt8.toBitVec_inj.mp (byte.symm.trans eq)
    exact lf (val ▸ List.getElem_mem (l:=tail) (n:=i) hi)
  · intro _
    have byte := h.bytes tail.length (by simp)
    simpa using byte

theorem prompt_lf {head : UInt8} {rest : List UInt8} (ok : Spec.Llama2c.PromptOk (head :: rest)) :
    head ≠ 10 ∧ (10 : UInt8) ∉ rest := by
  have special : (10 : UInt8) ∈ Spec.Llama2c.ttySpecial := by decide
  exact ⟨fun eq => ok.2 _ (.head _) (eq ▸ special),fun hr => ok.2 _ (.tail _ hr) special⟩

/-- The actual post-__uflow bytes satisfy the span used by musl's memchr.
The whole-word alignment probes stay inside the represented stdin buffer. -/
theorem windowOfUflow {a out rs id tty sp head tail suffix}
    (post : Uflow.Post a out rs) (ready : Uflow.Ready a)
    (line : a.input = .line id tty sp (head::tail) suffix)
    (apart : Apart a.caller.mem ReadLine.buffer 1024 (Uflow.slot a.caller 9) 1)
    (fits : tail.length+2 ≤ 1024) : Window out.store tail := by
  obtain ⟨pos,last,bytes⟩ := post.buffered ready line apart
  have view := (post.boundary ready).1
  have rd := ready.file.bufRead
  change Readable a.caller.mem ReadLine.buffer 1024 at rd
  have sub : Readable a.caller.mem first (tail.length+1) := rd.sub (by decide) (by
    change 0x4177e9 + (tail.length+1) ≤ 0x4177e8+1024; omega)
  refine ⟨pos,?_,⟨sub.1,Accessible.of_space' view sub.2⟩,?_⟩
  · rw [last]; simp only [List.length_append,List.length_cons,List.length_nil]
    unfold first ReadLine.buffer; rw [BitVec.ofNat_add]; bv_omega
  · intro i hi
    have val := bytes (i+1) (by simpa using hi)
    have addr : ReadLine.buffer + BitVec.ofNat 64 (i+1) = first + BitVec.ofNat 64 i := by
      unfold first ReadLine.buffer; rw [BitVec.ofNat_add]; bv_omega
    rw [addr] at val
    exact val

end ProvableZdr.Llama2c.Musl.Stdio.Fgets

import ProvableZdr.Llama2c.ChatLoop.Decode.AlignedReads
import ProvableZdr.Llama2c.ChatLoop.Budget
import ProvableZdr.Llama2c.Musl.Fn.Strlen

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86Proofs LinuxUser LinuxUserProofs

/-- The completed fgets writes exactly the prompt, LF and NUL, including on
    a blank line. All prompt buffers in chat have room for 512 bytes. -/
structure Line (m : KernelData) (p : BitVec 64) (body : List UInt8) : Prop where
  ok : body.length ≤ 510 ∧ (0 : UInt8) ∉ body
  room : Musl.Fmt.Region m p 512
  bytes : ∀ i (hi : i<(body++[10,0]).length), memLoad m (p+BitVec.ofNat 64 i) 8=(body++[10,0])[i].toBitVec

namespace Line

theorem afterWrites {m n p body W} (line : Line m p body) (frame : KeptBytes m n W)
    (apart : ∀ w∈W, Apart m p 512 w.1 w.2) : Line n p body := by
  refine ⟨line.ok,line.room.ofSpace frame.space,?_⟩
  intro i hi
  have cap : body.length≤510 := line.ok.1
  have off : i<512 := by simp at hi; omega
  have pos := toNat_add_ofNat line.room.read.1 off
  have low := line.room.read.1
  apply Eq.trans (frame.load (by change (p+BitVec.ofNat 64 i).toNat+1≤Memory.userLimit; rw [pos]; omega) ?_) (line.bytes i hi)
  intro w hw
  exact ((apart w hw).symm.sub low (by rw [pos]; omega) (by rw [pos]; omega)).symm

theorem nonzero {m p body} (line : Line m p body) : (0 : UInt8)∉body :=
  line.ok.2

theorem beforeStrip {m p body} (line : Line m p body) : CString m p (body++[10]) := by
  have cap : body.length≤510 := line.ok.1
  refine ⟨by simp [line.nonzero],line.room.read.sub (Nat.le_refl _) (by simp; omega),?_⟩
  intro i hi
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    line.bytes i (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hi)

theorem strlenSpan {m p body} (line : Line m p body) : Strlen.Span m p (body.length+1) := by
  have cap : body.length≤510 := line.ok.1
  have rd (i : Nat) (hi : i≤body.length+1) : Readable m (p+BitVec.ofNat 64 i) 1 :=
    line.room.readAt i 1 (by omega) (by decide)
  refine ⟨rd,fun i hi aligned => Decode.alignedWord (rd i hi) aligned,?_,?_⟩
  · intro i hi
    rw [line.bytes i (by simp; omega)]
    by_cases lt : i<body.length
    · rw [List.getElem_append_left lt]
      intro eq
      exact line.nonzero ((UInt8.toBitVec_inj.mp eq : body[i]=0) ▸ List.getElem_mem lt)
    · have eq : i=body.length := by omega
      subst i; simp
  · rw [line.bytes (body.length+1) (by simp)]
    simp

theorem newline {m p body} (line : Line m p body) : memLoad m (p+BitVec.ofNat 64 body.length) 8=10 := by
  rw [line.bytes body.length (by simp)]
  simp

def stripped (m : KernelData) (p : BitVec 64) (body : List UInt8) := memStore m (p+BitVec.ofNat 64 body.length) (0 : BitVec 8)

/-- Overwriting just the LF yields the original body as a terminated C string.
    The byte after the new NUL also remains the NUL stored by fgets. -/
theorem afterStrip {m p body} (line : Line m p body) : CString (stripped m p body) p body ∧
    memLoad (stripped m p body) (p+BitVec.ofNat 64 (body.length+1)) 8=0 := by
  have cap : body.length≤510 := line.ok.1
  have after_ := line.room.store (p+BitVec.ofNat 64 body.length) (0 : BitVec 8)
  refine ⟨⟨line.nonzero,after_.read.sub (Nat.le_refl _) (by omega),?_⟩,?_⟩
  · intro i hi
    by_cases lt : i<body.length
    · rw [List.getElem_append_left lt]
      exact (line.room.load_store_apart i body.length (r:=8) (0 : BitVec 8) (by omega) (by omega)
        (by decide) (by decide) (Or.inl (by omega))).trans
        (by rw [line.bytes i (by simp; omega),List.getElem_append_left lt])
    · have eq : i=body.length := by simp at hi; omega
      subst i
      simpa [stripped] using line.room.load_store_self body.length (by decide) (by decide) (by omega) (by decide) (0 : BitVec 8)
  · exact (line.room.load_store_apart (body.length+1) body.length (r:=8) (0 : BitVec 8) (by omega) (by omega)
      (by decide) (by decide) (Or.inr (by omega))).trans line.strlenSpan.nul

end Line
end ProvableZdr.Llama2c.ChatLoop.Prompt

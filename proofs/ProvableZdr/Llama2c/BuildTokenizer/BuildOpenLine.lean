import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenOutput
import ProvableZdr.Llama2c.Musl.Stdio.LaunchImage

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserPrelude Musl.Stdio Musl.Fmt Musl.Fmt.Print
open Musl.Stdio.Fwritex Musl.Stdio.Formats

/-- The writable PT_LOAD of the frozen ELF initializes stderr's libc lbf
    word to -1. This holds in the actual launch memory. -/
theorem openLbfAtLaunch {input launch s tid} (loaded : LoadedWith Spec.P Img.elfBytes input launch s tid) :
    field s.external stderr 144 32=0xffffffff := by
  unfold field
  rw [(LaunchImage.dataAtLaunch loaded).load _ 32 (by decide) (by decide)]
  decide +kernel

private theorem scanZero {c : Call} {bs : List UInt8}
    (source : chunk c.mem (src c) (count c).toNat=bs) (absent : (10 : UInt8)∉bs) : lineCount c=0 := by
  have miss (i : Nat) (hi : i<(count c).toNat) : memLoad c.mem (src c+BitVec.ofNat 64 i) 8≠10 := by
    intro lf
    apply absent
    rw [←source]
    apply List.mem_ofFn.mpr
    exact ⟨⟨i,hi⟩,by simp [BitVec.ofNat_toNat,lf]⟩
  have loop (n : Nat) (hn : n≤(count c).toNat) : throughLF c c.mem n=0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [throughLF,ite_eq_right (miss n (by omega))]; exact ih (by omega)
  exact loop _ (Nat.le_refl _)

private theorem scanOne {c : Call} (source : chunk c.mem (src c) (count c).toNat=ascii "\n") :
    lineCount c=1 := by
  have size : (chunk c.mem (src c) (count c).toNat).length=(count c).toNat := List.length_ofFn
  have one : (count c).toNat=1 := size.symm.trans ((congrArg List.length source).trans (by decide +kernel))
  have bs : chunk c.mem (src c) 1=[10] := by rw [←one,source]; decide +kernel
  have hit := congrArg (fun l : List UInt8 => (l.headD 0).toBitVec) bs
  have byte : memLoad c.mem (src c) 8=10 := by simpa [chunk,WriteRequest.chunk,List.ofFn_succ] using hit
  unfold lineCount; rw [one,throughLF]; simp [byte]

/-- On the diagnostic's five fitting calls, only the last source span
    contains a newline. There the no-flush guard tests the sign of FILE.lbf.
    __fwritex's pushes retain the original word in an active buffer. -/
theorem openNoFlush {c : Call} {bs : List UInt8} (entry : Fwritex.Entry c) (active : limit c≠0)
    (data : chunk c.mem (src c) (count c).toNat=bs)
    (span : bs∈[ascii "couldn't load ",[],ascii "/t",ascii "\n"]) :
    (¬ ((lineMode c (setup c)).msb=false ∧ lineCount c≠0)) ↔
      bs≠ascii "\n" ∨ (field c.mem (fp c) 144 32).msb=true := by
  have field_ : lineMode c (setup c)=field c.mem (fp c) 144 32 := by
    rw [setup,ite_eq_right active]; exact pushedField entry 144 32 (by decide) (by decide)
  rw [field_]
  rcases List.mem_cons.mp span with rfl|rest
  · simp [scanZero data (by decide +kernel),show ascii "couldn't load "≠ascii "\n" by decide +kernel]
  rcases List.mem_cons.mp rest with rfl|rest
  · simp [scanZero data (by decide +kernel),show []≠ascii "\n" by decide +kernel]
  rcases List.mem_cons.mp rest with rfl|last
  · simp [scanZero data (by decide +kernel),show ascii "/t"≠ascii "\n" by decide +kernel]
  obtain rfl := List.mem_singleton.mp last
  simp [scanOne data]

end ProvableZdr.Llama2c.BuildTokenizer.Build

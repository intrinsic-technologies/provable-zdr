import ProvableZdr.Llama2c.Calls.Tokenizer

namespace ProvableZdr.Llama2c.Calls.Tokenizer.Frozen
open Spec.Llama2c
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Split the kernel reductions at known record boundaries. Every offset is checked by
reading all record lengths and bytes from the embedded tokenizer. -/
private theorem part0 : Entries tokBytes 0 4 1000 11919 :=
  scanned (by decide +kernel)
private theorem part1 : Entries tokBytes 1000 11919 1000 23930 :=
  scanned (by decide +kernel)
private theorem part2 : Entries tokBytes 2000 23930 1000 36421 :=
  scanned (by decide +kernel)
private theorem part3 : Entries tokBytes 3000 36421 1000 49051 :=
  scanned (by decide +kernel)
private theorem part4 : Entries tokBytes 4000 49051 1000 61965 :=
  scanned (by decide +kernel)
private theorem part5 : Entries tokBytes 5000 61965 1000 75052 :=
  scanned (by decide +kernel)
private theorem part6 : Entries tokBytes 6000 75052 1000 88333 :=
  scanned (by decide +kernel)
private theorem part7 : Entries tokBytes 7000 88333 1000 101750 :=
  scanned (by decide +kernel)
private theorem part8 : Entries tokBytes 8000 101750 1000 115176 :=
  scanned (by decide +kernel)
private theorem part9 : Entries tokBytes 9000 115176 1000 128750 :=
  scanned (by decide +kernel)
private theorem part10 : Entries tokBytes 10000 128750 1000 142362 :=
  scanned (by decide +kernel)
private theorem part11 : Entries tokBytes 11000 142362 1000 156062 :=
  scanned (by decide +kernel)
private theorem part12 : Entries tokBytes 12000 156062 1000 169877 :=
  scanned (by decide +kernel)
private theorem part13 : Entries tokBytes 13000 169877 1000 183769 :=
  scanned (by decide +kernel)
private theorem part14 : Entries tokBytes 14000 183769 1000 197622 :=
  scanned (by decide +kernel)
private theorem part15 : Entries tokBytes 15000 197622 1000 211695 :=
  scanned (by decide +kernel)
private theorem part16 : Entries tokBytes 16000 211695 1000 225780 :=
  scanned (by decide +kernel)
private theorem part17 : Entries tokBytes 17000 225780 1000 239952 :=
  scanned (by decide +kernel)
private theorem part18 : Entries tokBytes 18000 239952 1000 254147 :=
  scanned (by decide +kernel)
private theorem part19 : Entries tokBytes 19000 254147 1000 268376 :=
  scanned (by decide +kernel)
private theorem part20 : Entries tokBytes 20000 268376 1000 282759 :=
  scanned (by decide +kernel)
private theorem part21 : Entries tokBytes 21000 282759 1000 297074 :=
  scanned (by decide +kernel)
private theorem part22 : Entries tokBytes 22000 297074 1000 311338 :=
  scanned (by decide +kernel)
private theorem part23 : Entries tokBytes 23000 311338 1000 325826 :=
  scanned (by decide +kernel)
private theorem part24 : Entries tokBytes 24000 325826 1000 340353 :=
  scanned (by decide +kernel)
private theorem part25 : Entries tokBytes 25000 340353 1000 354995 :=
  scanned (by decide +kernel)
private theorem part26 : Entries tokBytes 26000 354995 1000 369474 :=
  scanned (by decide +kernel)
private theorem part27 : Entries tokBytes 27000 369474 1000 384026 :=
  scanned (by decide +kernel)
private theorem part28 : Entries tokBytes 28000 384026 1000 398588 :=
  scanned (by decide +kernel)
private theorem part29 : Entries tokBytes 29000 398588 1000 412383 :=
  scanned (by decide +kernel)
private theorem part30 : Entries tokBytes 30000 412383 1000 422975 :=
  scanned (by decide +kernel)
private theorem part31 : Entries tokBytes 31000 422975 1000 433869 :=
  scanned (by decide +kernel)

theorem entries : Entries tokBytes 0 4 32000 tokLen := by
  apply (part0.append (k := 31000))
  apply (part1.append (k := 30000))
  apply (part2.append (k := 29000))
  apply (part3.append (k := 28000))
  apply (part4.append (k := 27000))
  apply (part5.append (k := 26000))
  apply (part6.append (k := 25000))
  apply (part7.append (k := 24000))
  apply (part8.append (k := 23000))
  apply (part9.append (k := 22000))
  apply (part10.append (k := 21000))
  apply (part11.append (k := 20000))
  apply (part12.append (k := 19000))
  apply (part13.append (k := 18000))
  apply (part14.append (k := 17000))
  apply (part15.append (k := 16000))
  apply (part16.append (k := 15000))
  apply (part17.append (k := 14000))
  apply (part18.append (k := 13000))
  apply (part19.append (k := 12000))
  apply (part20.append (k := 11000))
  apply (part21.append (k := 10000))
  apply (part22.append (k := 9000))
  apply (part23.append (k := 8000))
  apply (part24.append (k := 7000))
  apply (part25.append (k := 6000))
  apply (part26.append (k := 5000))
  apply (part27.append (k := 4000))
  apply (part28.append (k := 3000))
  apply (part29.append (k := 2000))
  apply (part30.append (k := 1000))
  exact part31

theorem record {id : Nat} (h : id < 32000) :
    ∃ p, 4 ≤ p ∧ Valid tokBytes id p ∧ following tokBytes p ≤ tokLen := by
  simpa only [Nat.zero_add] using entries.record h

theorem header : tokBytes.readLE 0 4 = maxPiece := by decide +kernel
theorem bosRecord : following tokBytes 4 = 17 ∧ pieceAt tokBytes 17 = bos := by decide +kernel

end ProvableZdr.Llama2c.Calls.Tokenizer.Frozen

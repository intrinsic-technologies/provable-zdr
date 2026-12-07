import ProvableZdr.Llama2c.ChatLoop.Decode.Classes

namespace ProvableZdr.Llama2c.ChatLoop.Decode
open Spec.Llama2c Calls.Tokenizer Musl.Stdio.Formats
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Check both literal inputs of sscanf at every tokenizer record, including
    dropping one leading space after BOS. Offsets are verified while scanning. -/
private theorem part0 : Verified tokBytes 4 1000 11919 := verified (by decide +kernel)
private theorem part1 : Verified tokBytes 11919 1000 23930 := verified (by decide +kernel)
private theorem part2 : Verified tokBytes 23930 1000 36421 := verified (by decide +kernel)
private theorem part3 : Verified tokBytes 36421 1000 49051 := verified (by decide +kernel)
private theorem part4 : Verified tokBytes 49051 1000 61965 := verified (by decide +kernel)
private theorem part5 : Verified tokBytes 61965 1000 75052 := verified (by decide +kernel)
private theorem part6 : Verified tokBytes 75052 1000 88333 := verified (by decide +kernel)
private theorem part7 : Verified tokBytes 88333 1000 101750 := verified (by decide +kernel)
private theorem part8 : Verified tokBytes 101750 1000 115176 := verified (by decide +kernel)
private theorem part9 : Verified tokBytes 115176 1000 128750 := verified (by decide +kernel)
private theorem part10 : Verified tokBytes 128750 1000 142362 := verified (by decide +kernel)
private theorem part11 : Verified tokBytes 142362 1000 156062 := verified (by decide +kernel)
private theorem part12 : Verified tokBytes 156062 1000 169877 := verified (by decide +kernel)
private theorem part13 : Verified tokBytes 169877 1000 183769 := verified (by decide +kernel)
private theorem part14 : Verified tokBytes 183769 1000 197622 := verified (by decide +kernel)
private theorem part15 : Verified tokBytes 197622 1000 211695 := verified (by decide +kernel)
private theorem part16 : Verified tokBytes 211695 1000 225780 := verified (by decide +kernel)
private theorem part17 : Verified tokBytes 225780 1000 239952 := verified (by decide +kernel)
private theorem part18 : Verified tokBytes 239952 1000 254147 := verified (by decide +kernel)
private theorem part19 : Verified tokBytes 254147 1000 268376 := verified (by decide +kernel)
private theorem part20 : Verified tokBytes 268376 1000 282759 := verified (by decide +kernel)
private theorem part21 : Verified tokBytes 282759 1000 297074 := verified (by decide +kernel)
private theorem part22 : Verified tokBytes 297074 1000 311338 := verified (by decide +kernel)
private theorem part23 : Verified tokBytes 311338 1000 325826 := verified (by decide +kernel)
private theorem part24 : Verified tokBytes 325826 1000 340353 := verified (by decide +kernel)
private theorem part25 : Verified tokBytes 340353 1000 354995 := verified (by decide +kernel)
private theorem part26 : Verified tokBytes 354995 1000 369474 := verified (by decide +kernel)
private theorem part27 : Verified tokBytes 369474 1000 384026 := verified (by decide +kernel)
private theorem part28 : Verified tokBytes 384026 1000 398588 := verified (by decide +kernel)
private theorem part29 : Verified tokBytes 398588 1000 412383 := verified (by decide +kernel)
private theorem part30 : Verified tokBytes 412383 1000 422975 := verified (by decide +kernel)
private theorem part31 : Verified tokBytes 422975 1000 433869 := verified (by decide +kernel)

theorem release : Verified tokBytes 4 32000 tokLen := by
  apply part0.append (b:=31000)
  apply part1.append (b:=30000)
  apply part2.append (b:=29000)
  apply part3.append (b:=28000)
  apply part4.append (b:=27000)
  apply part5.append (b:=26000)
  apply part6.append (b:=25000)
  apply part7.append (b:=24000)
  apply part8.append (b:=23000)
  apply part9.append (b:=22000)
  apply part10.append (b:=21000)
  apply part11.append (b:=20000)
  apply part12.append (b:=19000)
  apply part13.append (b:=18000)
  apply part14.append (b:=17000)
  apply part15.append (b:=16000)
  apply part16.append (b:=15000)
  apply part17.append (b:=14000)
  apply part18.append (b:=13000)
  apply part19.append (b:=12000)
  apply part20.append (b:=11000)
  apply part21.append (b:=10000)
  apply part22.append (b:=9000)
  apply part23.append (b:=8000)
  apply part24.append (b:=7000)
  apply part25.append (b:=6000)
  apply part26.append (b:=5000)
  apply part27.append (b:=4000)
  apply part28.append (b:=3000)
  apply part29.append (b:=2000)
  apply part30.append (b:=1000)
  exact part31

theorem pieceClass {token : Nat} (bound : token<32000) (previousBos : Bool) :
    ∃ c : ScanPiece, c.bytes=(if previousBos then strip (piece token) else piece token) :=
  release.classes token bound previousBos

end ProvableZdr.Llama2c.ChatLoop.Decode

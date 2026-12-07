import ProvableZdr.Llama2c.Basic.Release
import ProvableZdr.Llama2c.ChatLoop.OutputCharge

namespace ProvableZdr.Llama2c.ChatLoop
open Spec.Llama2c

theorem frozenGuides :
    elfBytes.toListFrom 0x131d8 33 = systemGuide++[0] ∧
    elfBytes.toListFrom 0x130c0 7 = userGuide++[0] ∧
    elfBytes.toListFrom 0x130b4 12 = assistantGuide++[0] := by decide +kernel

def plainPrompt (user : List UInt8) := "[INST] ".toUTF8.toList ++ user ++ " [/INST]".toUTF8.toList
def systemPrompt (sys user : List UInt8) :=
  "[INST] <<SYS>>\n".toUTF8.toList ++ sys ++ "\n<</SYS>>\n\n".toUTF8.toList ++ user ++ " [/INST]".toUTF8.toList

/-- Both rendered strings fit the 1,152-byte stack buffer including their terminating NUL. -/
theorem rendered {sys user : List UInt8} (s : sys.length ≤ 511) (u : user.length ≤ 511) :
    (plainPrompt user).length+1 ≤ 1152 ∧ (systemPrompt sys user).length+1 ≤ 1152 := by
  simp only [plainPrompt,systemPrompt,List.length_append]
  simp only [show "[INST] ".toUTF8.toList.length = 7 from by decide +kernel,
    show " [/INST]".toUTF8.toList.length = 8 from by decide +kernel,
    show "[INST] <<SYS>>\n".toUTF8.toList.length = 15 from by decide +kernel,
    show "\n<</SYS>>\n\n".toUTF8.toList.length = 11 from by decide +kernel]
  omega

end ProvableZdr.Llama2c.ChatLoop

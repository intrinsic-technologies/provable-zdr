import Lean
import ProvableZdr.Gate.CryptoBridge.Sites

namespace ProvableZdr.Gate.CryptoBridge

open Lean Elab Command

/-- Split the closed ELF computation into bounded kernel checks. Each declaration adds
one contiguous range to its predecessor. The final theorem checks the total section size. -/
elab "verify_sites " image:ident width:num count:num " as " result:ident : command => do
  let mut previous := mkIdent (result.getId.appendAfter "_zero")
  elabCommand (← `(private theorem $previous :
      CheckedBlocks (Text.checkSite $image) $width 0 := True.intro))
  for i in [:count.getNat] do
    let n := Syntax.mkNumLit (toString (i + 1))
    let next := mkIdent (result.getId.appendAfter s!"_{i+1}")
    elabCommand (← `(private theorem $next : CheckedBlocks (Text.checkSite $image) $width $n :=
        ⟨$previous, by decide +kernel⟩))
    previous := next
  elabCommand (← `(theorem $result {pc : Nat} {bytes : List UInt8}
      (site : Text.Site $image pc bytes) : eligible bytes = true :=
      eligible_of_blocks $previous (by decide +kernel) site))

end ProvableZdr.Gate.CryptoBridge

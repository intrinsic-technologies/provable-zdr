import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFrame
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringBody

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Img Scan

abbrev stringChanges (B : BitVec 64) : List Range :=
  [(B+64#64,8),(B+112#64,4),(B+136#64,4),scanScratch B]

private theorem extendHere {m k W p} {n : Nat} (h : KeptBytes m k W) (value : BitVec n)
    (inW : (p,n/8)∈W) (low : p.toNat+n/8≤Memory.userLimit) :
    KeptBytes m (memStore k p value) W :=
  h.extend (KeptBytes.store ..) inW (Nat.le_refl _) (Nat.le_refl _) low

theorem stringPrecise {m B p bs n} (geo : StringGeometry m B p bs) {d : Call}
    (mem : d.mem=stringLink m B n) (sp : d.rsp=B-8#64) (spills : List (Strnlen.Slot × BitVec 64)) :
    KeptBytes m (stringBodyMem (StackWords.save d spills d.mem) B bs.length) (stringChanges B) := by
  have fr := geo.framed
  let W := stringChanges B
  have local64 : (B+64#64,8)∈W := by simp [W,stringChanges]
  have local112 : (B+112#64,4)∈W := by simp [W,stringChanges]
  have local136 : (B+136#64,4)∈W := by simp [W,stringChanges]
  have low64 := (fr.readAt 64 8 (by decide) (by decide)).1
  have low112 := (fr.readAt 112 4 (by decide) (by decide)).1
  have low136 := (fr.readAt 136 4 (by decide) (by decide)).1
  have a := extendHere (KeptBytes.refl m W) (u32 n) local112 low112
  have b := extendHere a 0#32 local136 low136
  have offset : B-8#64=(scanScratch B).1+40#64 := by unfold scanScratch; bv_omega
  have c : KeptBytes m d.mem W := by
    rw [mem,stringLink,offset]
    exact geo.scratch.keptStore b (by simp [W,stringChanges]) _ (a:=40#64) (by decide)
  have nested := scanSaveFoot (geo.scratch.ofSpace c.space) sp spills
  have saved := c.absorb nested (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact ⟨_,by simp [W,stringChanges],Nat.le_refl _,Nat.le_refl _,geo.scratch.low⟩)
  exact extendHere (extendHere (extendHere saved (u32 bs.length) local136 low136) (u32 bs.length) local112 low112)
    signPtr local64 low64

end ProvableZdr.Llama2c.Musl.Fmt.Print

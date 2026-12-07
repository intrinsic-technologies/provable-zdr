import ProvableZdr.Llama2c.Musl.Fmt.Region
import ProvableZdr.Llama2c.Musl.Stdio.Formats

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio.Formats

/-- The first and repeated user prompts share the user-only template. -/
inductive Site where | first | repeatUser | system
  deriving DecidableEq

def Site.format : Site → StringFormat
  | .system => .system | _ => .user

def firstArg (site : Site) (sys user : Bytes) := if site=.system then sys else user
def firstOff (site : Site) : Nat := if site=.system then 144 else 656

abbrev base (sp : BitVec 64) := sp-1328
abbrev Room (m : KernelData) (sp : BitVec 64) := Musl.Fmt.Region m (base sp) 3648

theorem offset (sp : BitVec 64) (n : Nat) :
    base sp+BitVec.ofNat 64 (1328+n)=sp+BitVec.ofNat 64 n := by
  unfold base; rw [BitVec.ofNat_add]; bv_omega

/-- The hardware templates are local at +96, system/user inputs are at
    +144/+656 and the rendered buffer begins at +1168. -/
structure Geometry (site : Site) (m : KernelData) (sp : BitVec 64) (sys user : Bytes) : Prop where
  intMax : (site.format.render (firstArg site sys user) user).length < 2147483647
  dest : Writable Img.code m (sp+1168) ((site.format.render (firstArg site sys user) user).length+1)
  destScratch : Apart m (sp+1168) ((site.format.render (firstArg site sys user) user).length+1) (base sp) 1328
  templateScratch : Apart m (sp+96) (site.format.template.length+1) (base sp) 1328
  templateDest : Apart m (sp+96) (site.format.template.length+1) (sp+1168)
    ((site.format.render (firstArg site sys user) user).length+1)
  firstScratch : Apart m (sp+BitVec.ofNat 64 (firstOff site)) ((firstArg site sys user).length+1) (base sp) 1328
  firstDest : Apart m (sp+BitVec.ofNat 64 (firstOff site)) ((firstArg site sys user).length+1) (sp+1168)
    ((site.format.render (firstArg site sys user) user).length+1)
  second : site.format.hasSecond=true → Apart m (sp+656) (user.length+1) (base sp) 1328 ∧
    Apart m (sp+656) (user.length+1) (sp+1168) ((site.format.render (firstArg site sys user) user).length+1)

theorem geometry {m sp sys user} (site : Site) (room : Room m sp) (hs : sys.length≤511) (hu : user.length≤511) :
    Geometry site m sp sys user := by
  let out := (site.format.render (firstArg site sys user) user).length+1
  have size : out≤1057 := by
    cases site <;> simp only [out,Site.format,firstArg,rendered_size] <;> simp <;> omega
  have small : site.format.template.length+1≤40 := by cases site <;> decide +kernel
  have first : (firstArg site sys user).length+1≤512 := by cases site <;> simp [firstArg] <;> omega
  have write := room.writeAt (1328+1168) out (by omega) (by dsimp [out]; omega)
  have scratch {i n : Nat} (length : 0<n) (end_ : i+n≤2320) :
      Apart m (sp+BitVec.ofNat 64 i) n (base sp) 1328 := by
    have a := room.apartAt (1328+i) n 0 1328 (by omega) (by decide) length (by decide) (by omega)
    simpa only [offset,BitVec.add_zero] using a
  have dst {i n : Nat} (length : 0<n) (end_ : i+n≤1168) :
      Apart m (sp+BitVec.ofNat 64 i) n (sp+1168) out := by
    have a := room.apartAt (1328+i) n (1328+1168) out (by omega) (by omega) length (by dsimp [out]; omega) (by omega)
    rw [offset sp i,offset sp 1168] at a
    exact a
  have firstEnd : firstOff site+(firstArg site sys user).length+1≤1168 := by cases site <;> simp [firstOff,firstArg] <;> omega
  exact ⟨by dsimp [out] at size; omega,offset sp 1168 ▸ write,scratch (i:=1168) (n:=out) (Nat.succ_pos _) (by omega),
    scratch (i:=96) (by omega) (by omega),dst (i:=96) (by omega) (by omega),scratch (i:=firstOff site) (by omega) (by omega),
    dst (i:=firstOff site) (by omega) (by omega),fun _ => ⟨scratch (i:=656) (by omega) (by omega),dst (i:=656) (by omega) (by omega)⟩⟩

end ProvableZdr.Llama2c.ChatLoop.Prompt

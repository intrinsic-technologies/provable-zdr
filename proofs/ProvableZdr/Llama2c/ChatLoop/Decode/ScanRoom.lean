import ProvableZdr.Llama2c.ChatLoop.Decode.ScanSites
import ProvableZdr.Llama2c.Musl.Fmt.Region
import ProvableZdr.Llama2c.Musl.Stdio.FormatArgs

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Scan
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)
open Musl.Stdio.Formats (ScanPiece scanFormat)

def bottom (v : Regs) := word v 4-1120
abbrev Room (v : Regs) (m : KernelData) := Musl.Fmt.Region m (bottom v) 1224

/-- Source bytes and local permissions before the caller spills the selected piece. -/
structure Input (s : Site) (v : Regs) (m : KernelData) (piece : ScanPiece) : Prop where
  room : Room v m
  dest : memLoad m (word v 4+56) 64=word v 4+96
  text : CString m (Filter.pointer s v) piece.bytes
  format : CString m 0x413077 scanFormat
  textApart : Apart m (Filter.pointer s v) (piece.bytes.length+1) (bottom v) 1224
  formatApart : Apart m 0x413077 (scanFormat.length+1) (bottom v) 1224

theorem pushAddr (v : Regs) : bottom v+BitVec.ofNat 64 1112=word v 4-8 := by unfold bottom; bv_omega
theorem plus (v : Regs) (k : Nat) : bottom v+BitVec.ofNat 64 (1120+k)=word v 4+BitVec.ofNat 64 k := by
  unfold bottom; rw [BitVec.ofNat_add]; bv_omega

theorem localGuards {v m} (r : Room v m) : Readable m (word v 4+56) 8 ∧ Writable Img.code m (word v 4+64) 8 ∧
    Writable Img.code m (word v 4+72) 8 ∧ Writable Img.code m (word v 4-8) 8 := by
  exact ⟨plus v 56 ▸ r.readAt 1176 8 (by decide) (by decide),plus v 64 ▸ r.writeAt 1184 8 (by decide) (by decide),
    plus v 72 ▸ r.writeAt 1192 8 (by decide) (by decide),pushAddr v ▸ r.writeAt 1112 8 (by decide) (by decide)⟩

theorem outsideSlots {m p n v} (r : Room v m) (away : Apart m p n (bottom v) 1224) (s : Site) (bos : Bool) :
    ∀ a∈slots s bos v++[(word v 4-8,8)], Apart m p n a.1 a.2 := by
  have a64 := (plus v 64) ▸ r.apartOut away 1184 8 (by decide) (by decide)
  have a64short := (plus v 64) ▸ r.apartOut away 1184 4 (by decide) (by decide)
  have a72 := (plus v 72) ▸ r.apartOut away 1192 8 (by decide) (by decide)
  have push := (pushAddr v) ▸ r.apartOut away 1112 8 (by decide) (by decide)
  cases s <;> cases bos <;> intro a member <;>
    simp only [slots,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals rcases member with h|rest
  all_goals first | (subst a; assumption) | (rcases rest with h|h <;> subst a <;> assumption) | (subst a; assumption)

theorem scannerRoom {v m} (r : Room v m) (s : Site) (bos : Bool) :
    let c := call s bos v m
    1112≤c.rsp.toNat ∧ Musl.Fmt.Region c.mem (c.rsp-1112) 1120 := by
  let c := call s bos v m
  have sp : c.rsp=word v 4-8 := rfl
  have base : c.rsp-1112=bottom v := by rw [sp]; unfold bottom; bv_omega
  have low := r.base_toNat (r:=word v 4) (j:=1120) (by decide)
  have pos := toNat_add_ofNat r.read.1 (by decide : 1112<1224)
  rw [pushAddr] at pos
  have region : Musl.Fmt.Region m (bottom v) 1120 :=
    ⟨r.read.sub (Nat.le_refl _) (by omega),r.write.sub (Nat.le_refl _) (by omega),
      fun a b ha hb => r.injective a b ⟨ha.1,by have := ha.2; omega⟩ ⟨hb.1,by have := hb.2; omega⟩⟩
  exact ⟨sp ▸ (by omega),base ▸ region.ofSpace (callFrame s bos v m).space⟩

end ProvableZdr.Llama2c.ChatLoop.Decode.Scan

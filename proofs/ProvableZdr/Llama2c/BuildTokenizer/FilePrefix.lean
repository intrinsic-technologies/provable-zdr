import ProvableZdr.Llama2c.BuildTokenizer.FileCursor
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderPrefix

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls
open Llama2c.ReadCheckpoint (RegularFileRoom)

/-- The initial prefix copy cannot overwrite any unread tokenizer byte,
    even when the previous refill read past the requested item. -/
theorem Cursor.apartPrefix {c above id bytes pos left} (cur : Cursor c.mem (Fread.fp c) id bytes pos left)
    (h : RegularFileRoom c above .tokenizer) (r : Range) (member : r∈Fread.regions c Fread.bufferWrites) :
    Apart c.mem (Fread.first c) left r.1 r.2 := by
  by_cases z : left=0
  · subst left; intro i hi; omega
  have raw : (Fread.last c).toNat=(Fread.first c).toNat+left := cur.range
  have b : (Fread.fp c+BitVec.ofNat 64 240).toNat=(Fread.fp c).toNat+240 :=
    toNat_add_ofNat h.allocated.1 (by decide : 240<allocationBytes)
  have span : (Fread.fp c).toNat+240≤(Fread.first c).toNat ∧
      (Fread.first c).toNat+left≤(Fread.fp c).toNat+1264 := by
    rcases h.rep.readBounds with ⟨lo,hi⟩|⟨lo,_,hi⟩
    · change Fread.first c=0 at lo
      change Fread.last c=0 at hi
      rw [lo,hi] at raw; change 0=0+left at raw; omega
    · change (Fread.fp c+BitVec.ofNat 64 240).toNat≤(Fread.first c).toNat at lo
      change (Fread.last c).toNat≤(Fread.fp c+BitVec.ofNat 64 240).toNat+1024 at hi
      rw [b] at lo hi; omega
  have inside : Within (Fread.first c,left) (Fread.fp c,allocationBytes) := ⟨by change (Fread.fp c).toNat≤(Fread.first c).toNat; omega,span.2⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp member
  apply h.window.injective.apart cur.low (h.reads a).1
  rcases h.bufferRegions ha with stack|⟨field,_⟩|dest
  · exact NumDisjoint.within inside stack h.offStack
  · rcases field with rfl|rfl
    · right; change (Fread.fp c+BitVec.ofNat 64 8).toNat+8≤(Fread.first c).toNat
      rw [toNat_add_ofNat h.allocated.1 (by decide : 8<allocationBytes)]; omega
    · right; change (Fread.fp c+BitVec.ofNat 64 136).toNat+4≤(Fread.first c).toNat
      rw [toNat_add_ofNat h.allocated.1 (by decide : 136<allocationBytes)]; omega
  · exact NumDisjoint.within inside dest h.destFile.symm

end ProvableZdr.Llama2c.BuildTokenizer.File

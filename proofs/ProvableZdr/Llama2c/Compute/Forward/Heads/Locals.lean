import ProvableZdr.Llama2c.Compute.Forward.Heads.Layout

namespace ProvableZdr.Llama2c.Compute.Forward.Heads
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open AttentionNorm
open Projection (Outside)
set_option maxRecDepth 18000

/-- These eight saved normalization operands are live across the projections
    and the cache copies. The query quantizer has already assigned all eight. -/
theorem keptFields {start budget v w m n layer pos file q s} (rows : RowsFrom start budget v w m n layer pos file q s)
    (u : QuantInput v m pos q s) (map : AllInjective m)
    (guarded : ∀ i bits, (i,bits)∈fieldOffsets → Outside (word v 4+BitVec.ofNat 64 i,bits/8)
      (QKV.toHeadsWrites (queryArgs v m) m layer pos file q s)) : Fields (word v 4) v pos n := by
  obtain ⟨_,a,k,_,r,f,g,_⟩ := rows
  have load (i bits : Nat) (ok : (i,bits)∈fieldOffsets) (fit : Fits i (bits/8) 276) :=
    g.load_disj (a:=word v 4+BitVec.ofNat 64 i) (n:=bits) (map.of_space f.space) (fit.read (f.readable u.stack.read)).1 (guarded i bits ok)
  exact ⟨(load 16 64 (by decide) ⟨by decide,by decide⟩).trans r.fields.stride,(load 144 64 (by decide) ⟨by decide,by decide⟩).trans r.fields.count,
    (load 200 64 (by decide) ⟨by decide,by decide⟩).trans r.fields.displacement,(load 184 64 (by decide) ⟨by decide,by decide⟩).trans r.fields.index,
    (load 256 64 (by decide) ⟨by decide,by decide⟩).trans r.fields.position,(load 160 64 (by decide) ⟨by decide,by decide⟩).trans r.fields.packedBytes,
    (load 192 32 (by decide) ⟨by decide,by decide⟩).trans r.fields.bound,(load 196 32 (by decide) ⟨by decide,by decide⟩).trans r.fields.divisor⟩

def permanent : List (Nat × Nat) := [(140,32),(40,32),(48,64),(88,32),(152,64),(120,64)]

structure Saved (v : Regs) (m : KernelData) (pos : Nat) : Prop where
  share : memLoad m (word v 4+140) 32=1
  limit : memLoad m (word v 4+40) 32=127
  bytes : memLoad m (word v 4+48) 64=16384
  count : memLoad m (word v 4+88) 32=BitVec.ofNat 32 (pos+1)
  last : memLoad m (word v 4+152) 64=BitVec.ofNat 64 (4*pos)
  width : memLoad m (word v 4+120) 64=128

theorem Saved.after {v w m n pos W} (p : Saved v m pos) (sp : word w 4=word v 4)
    (stack : Readable m (word v 4) 276) (map : AllInjective m) (f : KeptBytes m n W)
    (guarded : ∀ i bits, (i,bits)∈permanent → Outside (word v 4+BitVec.ofNat 64 i,bits/8) W) :
    Saved w n pos := by
  have load (i bits : Nat) (yes : (i,bits)∈permanent) (fit : Fits i (bits/8) 276) :=
    f.load_disj (a:=word v 4+BitVec.ofNat 64 i) (n:=bits) map (fit.read stack).1 (guarded i bits yes)
  constructor <;> rw [sp]
  · exact (load 140 32 (by decide) ⟨by decide,by decide⟩).trans p.share
  · exact (load 40 32 (by decide) ⟨by decide,by decide⟩).trans p.limit
  · exact (load 48 64 (by decide) ⟨by decide,by decide⟩).trans p.bytes
  · exact (load 88 32 (by decide) ⟨by decide,by decide⟩).trans p.count
  · exact (load 152 64 (by decide) ⟨by decide,by decide⟩).trans p.last
  · exact (load 120 64 (by decide) ⟨by decide,by decide⟩).trans p.width

end ProvableZdr.Llama2c.Compute.Forward.Heads

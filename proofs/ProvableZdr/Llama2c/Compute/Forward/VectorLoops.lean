import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Img.Evals68
import ProvableZdr.Llama2c.Img.Evals71
import ProvableZdr.Llama2c.Img.Evals80

namespace ProvableZdr.Llama2c.Compute.Forward.VectorLoops

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

set_option maxRecDepth 16000

/-- Each loop updates four adjacent floats per iteration. -/
inductive Phase where
  | weighted | attentionResidual | ffnResidual

def Phase.header : Phase → Nat
  | .weighted => 85
  | .attentionResidual => 106
  | .ffnResidual => 145

noncomputable def Phase.atHeader (p : Phase) (π : Placement) := atBlock p.header (match p with
  | .weighted => b85 π | .attentionResidual => b106 π | .ffnResidual => b145 π)

noncomputable def Phase.after (p : Phase) (π : Placement) := atBlock (p.header + 1) (match p with
  | .weighted => b86 π | .attentionResidual => b107 π | .ffnResidual => b146 π)

def Phase.source (p : Phase) (v : Regs) := match p with
  | .weighted => word v 0 | _ => word v 3

def Phase.destination (p : Phase) (v : Regs) := match p with
  | .weighted => word v 1 | _ => word v 14

def Phase.offset (p : Phase) (v : Regs) := match p with
  | .weighted => word v 6 | _ => word v 0

/-- The word registers needed by the next iteration and the enclosing attention loop. -/
structure Stable (p : Phase) (v w : Regs) : Prop where
  kept : Keep v w
  src : p.source w = p.source v
  dst : p.destination w = p.destination v
  limit : word w 2 = word v 2
  r8 : w[8] = v[8]
  r9 : w[9] = v[9]
  r10 : w[10] = v[10]
  r11 : w[11] = v[11]
  multiplier : w[24] = v[24]
  divisor : w[26] = v[26]
  df : w[22] = v[22]

theorem Stable.refl (p : Phase) (v : Regs) : Stable p v v :=
  ⟨Keep.refl v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Stable.trans {p v w z} (a : Stable p v w) (b : Stable p w z) : Stable p v z :=
  ⟨a.kept.trans b.kept,b.src.trans a.src,b.dst.trans a.dst,b.limit.trans a.limit,
    b.r8.trans a.r8,b.r9.trans a.r9,b.r10.trans a.r10,b.r11.trans a.r11,b.multiplier.trans a.multiplier,
    b.divisor.trans a.divisor,b.df.trans a.df⟩

/-- The compiler's unsigned overlap check selects packed execution for disjoint
    source and destination ranges of at least sixteen bytes, in either order. -/
theorem noOverlap {src dst : BitVec 64} {n : Nat} (long : 16 ≤ n) (s : src.toNat + n ≤ Memory.userLimit)
    (d : dst.toNat + n ≤ Memory.userLimit) (apart : NumDisjoint (src,n) (dst,n)) :
    ((cmpSpec (dst - (src + 4)) 8).CF || (cmpSpec (dst - (src + 4)) 8).ZF) = false := by
  let diff := dst - (src + 4)
  have enough : 8 < diff.toNat := by
    have off := toNat_add_ofNat s (by omega : 4 < n)
    change (src+4).toNat = src.toNat+4 at off
    change src.toNat+n ≤ dst.toNat ∨ dst.toNat+n ≤ src.toNat at apart
    change src.toNat+n ≤ 2^47 at s
    change dst.toNat+n ≤ 2^47 at d
    dsimp only [diff]
    rw [BitVec.toNat_sub,off]
    omega
  change ((cmpSpec diff 8).CF || (cmpSpec diff 8).ZF) = false
  rw [cmpSpec_ZF]
  have cf : (cmpSpec diff 8).CF = false := by
    change decide (diff.toNat < 8) = false
    exact decide_eq_false (by omega)
  have ne : diff ≠ 8 := by
    intro eq; rw [eq] at enough; exact (by decide : ¬ 8 < (8 : BitVec 64).toNat) enough
  simp
  exact ⟨cf,ne⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem chunk (p : Phase) (v : Regs) {m : KernelData} (mx : MxcsrMasked v)
    (src : Readable m (p.source v + p.offset v) 16)
    (dst : Readable m (p.destination v + p.offset v) 16)
    (wr : Writable img.code m (p.destination v + p.offset v) 16) :
    ∃ w n, StepsLe img 18 (p.atHeader π v m)
      (if p.offset v + 16 = word v 2 then p.after π w n else p.atHeader π w n) ∧
      p.offset w = p.offset v + 16 ∧ Stable p v w ∧
      KeptBytes m n [(p.destination v + p.offset v, 16)] := by
  have step : ∃ w n, (p.atHeader π v m).blockStep img = .next
      (if p.offset v + 16 = word v 2 then p.after π w n else p.atHeader π w n) ∧
      p.offset w = p.offset v + 16 ∧ Stable p v w ∧
      KeptBytes m n [(p.destination v + p.offset v,16)] := by
    change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
    by_cases same : p.offset v + 16 = word v 2
    all_goals
      first
      | (have flag := eq_true same; have reverse := eq_true (Eq.symm same))
      | (have flag := eq_false same; have reverse := eq_false (Ne.symm same))
      cases p <;> simp only [Phase.atHeader,Phase.header,Phase.after,Phase.offset,
        Phase.source,Phase.destination,word,atBlock] at flag reverse src dst wr ⊢
    all_goals
      rw [Thread.blockStep_enter lookup]
      first | rw [b85_eval] | rw [b106_eval] | rw [b145_eval]
      extract_lets
      simp only [src,dst,wr,mx,↓reduceIte,cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne]
      simp only [ne_eq,flag,reverse,not_true_eq_false,not_false_eq_true,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?_,?move,?_,?_,?_⟩
      case move => rfl
      · rfl
      · exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · exact KeptBytes.store ..
  obtain ⟨w,n,advance,regs⟩ := step
  have cost : max 1 (counts p.header).length ≤ 18 := by cases p <;> decide
  exact ⟨w,n,StepsLe.blockAt lookup advance cost,regs⟩

/-- Starting with a zero cursor, execute every vector cell. The step bound is linear in
the number of cells and writes stay in the full destination range. -/
theorem run (p : Phase) (v : Regs) {m : KernelData} {cells : Nat}
    (positive : 0 < cells) (first : p.offset v = 0)
    (limit : word v 2 = BitVec.ofNat 64 (16*cells)) (mx : MxcsrMasked v)
    (src : Readable m (p.source v) (16*cells))
    (dst : Readable m (p.destination v) (16*cells))
    (wr : Writable img.code m (p.destination v) (16*cells)) :
    ∃ w n, StepsLe img (18*cells) (p.atHeader π v m) (p.after π w n) ∧
      p.offset w = word v 2 ∧ Stable p v w ∧ KeptBytes m n [(p.destination v,16*cells)] := by
  have loop (remaining i : Nat) (pos : 0 < remaining) (total : i + remaining = cells)
      (u : Regs) (k : KernelData) (regs : Stable p v u)
      (ix : p.offset u = BitVec.ofNat 64 (16*i)) (frame : KeptBytes m k [(p.destination v,16*cells)]) :
      ∃ w n, StepsLe img (18*remaining) (p.atHeader π u k) (p.after π w n) ∧
        p.offset w = word v 2 ∧ Stable p v w ∧ KeptBytes m n [(p.destination v,16*cells)] := by
    induction remaining generalizing i u k with
    | zero => omega
    | succ r ih =>
      have fits : Fits (16*i) 16 (16*cells) := ⟨by decide,by omega⟩
      obtain ⟨w,n,go,inc,kept,store⟩ := chunk lookup p u
        (MxcsrMasked.of_saved regs.kept.2.2.2.2.2.2.2 mx)
        (by rw [regs.src,ix]; exact frame.readable (fits.read src))
        (by rw [regs.dst,ix]; exact frame.readable (fits.read dst))
        (by rw [regs.dst,ix]; exact frame.writable (fits.write wr))
      rw [regs.dst,ix] at store
      have addr := toNat_add_ofNat wr.1 (by omega : 16*i < 16*cells)
      have updated := frame.extend store (List.mem_singleton_self _) (by rw [addr]; omega)
        (by rw [addr]; omega) wr.1
      have next : p.offset u + 16 = BitVec.ofNat 64 (16*(i+1)) := by
        rw [ix,Nat.mul_add,BitVec.ofNat_add]; rfl
      rw [next,regs.limit] at go
      cases r with
      | zero =>
        have last : i+1=cells := by omega
        rw [last,← limit,ite_eq_left rfl] at go
        exact ⟨w,n,go,by rw [inc,next,last,← limit],regs.trans kept,updated⟩
      | succ r =>
        have ne : BitVec.ofNat 64 (16*(i+1)) ≠ word v 2 := by
          rw [limit]
          intro eq
          have sizes := congrArg BitVec.toNat eq
          simp only [BitVec.toNat_ofNat] at sizes
          have room := wr.1
          change _ ≤ 2^47 at room
          omega
        rw [ite_eq_right ne] at go
        obtain ⟨z,last,tail,rest⟩ := ih (i+1) (by omega) (by omega) w n (regs.trans kept)
          (inc.trans next) updated
        exact ⟨z,last,(go.trans tail).mono (by omega),rest⟩
  exact loop cells 0 positive (Nat.zero_add cells) v m (Stable.refl ..) first (KeptBytes.refl ..)

end ProvableZdr.Llama2c.Compute.Forward.VectorLoops

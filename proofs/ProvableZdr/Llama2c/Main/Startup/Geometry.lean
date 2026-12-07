import ProvableZdr.Llama2c.Main.Startup.Enter

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl

/-- A fixed image range or a range below the original, randomized process RSP. -/
inductive Span where
  | fixed (address bytes : Nat)
  | stack (depth bytes : Nat)
  deriving DecidableEq

namespace Span

def atRsp (raw : BitVec 64) : Span → Range
  | .fixed a n => (BitVec.ofNat 64 a,n)
  | .stack d n => (raw-BitVec.ofNat 64 d,n)

def valid : Span → Bool
  | .fixed a n => decide (a+n≤0x419000)
  | .stack d n => decide (n≤d ∧ d≤4096)

def mutable : Span → Bool
  | .fixed a n => decide (0x416000≤a ∧ a+n≤0x419000)
  | .stack d n => decide (0<n ∧ n≤d ∧ d≤4096)

def separate : Span → Span → Bool
  | .fixed a n,.fixed b k => decide (a+n≤b ∨ b+k≤a)
  | .stack a n,.stack b k => decide (b+n≤a ∨ a+k≤b)
  | _,_ => true

theorem stackNat {raw : BitVec 64} {d : Nat} (lo : d≤raw.toNat) :
    (raw-BitVec.ofNat 64 d).toNat=raw.toNat-d := by
  have bound := raw.isLt
  have d64 : (BitVec.ofNat 64 d).toNat=d := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub_of_le (show BitVec.ofNat 64 d≤raw by change (BitVec.ofNat 64 d).toNat≤_; omega),d64]

variable {s : KernelState} {c : InitLibcCall}
local notation "raw" => Boot.initialRsp s

theorem below (h : Input s c) {x : Span} (v : x.valid=true) :
    (x.atRsp raw).1.toNat+(x.atRsp raw).2≤(Boot.initialRsp s).toNat := by
  have hi := h.high
  cases x with
  | fixed a n =>
    simp only [valid,decide_eq_true_eq] at v
    change a%2^64+n≤_; rw [Nat.mod_eq_of_lt (by omega)]; omega
  | stack d n =>
    simp only [valid,decide_eq_true_eq] at v
    change (raw-BitVec.ofNat 64 d).toNat+n≤_
    rw [stackNat (by omega)]; omega

theorem disjoint (h : Input s c) {x y : Span} (vx : x.valid=true) (vy : y.valid=true)
    (sep : separate x y=true) : NumDisjoint (x.atRsp raw) (y.atRsp raw) := by
  have hi := h.high
  cases x <;> cases y <;>
    simp only [valid,separate,decide_eq_true_eq] at vx vy sep <;>
    simp only [NumDisjoint,atRsp,BitVec.toNat_ofNat] <;>
    repeat' first | rw [stackNat (by omega)] | rw [Nat.mod_eq_of_lt (by omega)]
  all_goals omega

theorem apart (h : Input s c) {x y : Span} (vx : x.valid=true) (vy : y.valid=true)
    (sep : separate x y=true) :
    Apart c.mem (x.atRsp raw).1 (x.atRsp raw).2 (y.atRsp raw).1 (y.atRsp raw).2 := by
  have ux := below h vx
  have uy := below h vy
  have top := h.tables.range
  exact h.injective.apart (by omega) (by omega) (disjoint h vx vy sep)

theorem access (h : Input s c) (data : Musl.Stdio.LaunchImage.DataAtLaunch s.external)
    {x : Span} (ok : x.mutable=true) :
    Readable c.mem (x.atRsp raw).1 (x.atRsp raw).2 ∧ Writable Img.code c.mem (x.atRsp raw).1 (x.atRsp raw).2 := by
  cases x with
  | fixed a n =>
    simp only [mutable,decide_eq_true_eq] at ok
    have eqn : (BitVec.ofNat 64 a).toNat=a := Nat.mod_eq_of_lt (by omega)
    have w := data.access (BitVec.ofNat 64 a) n (by rw [eqn]; exact ok.1) (by rw [eqn]; exact ok.2)
    exact ⟨h.memory.readable w.1,h.memory.writable w.2⟩
  | stack d n =>
    simp only [mutable,decide_eq_true_eq] at ok
    have eqn : raw-65536+BitVec.ofNat 64 (65536-d)=raw-BitVec.ofNat 64 d := by
      have e : 65536-d+d=65536 := by omega
      have v := congrArg (BitVec.ofNat 64) e
      rw [BitVec.ofNat_add] at v; bv_omega
    obtain ⟨rd,wr⟩ := And.intro (h.stack.readAt (65536-d) n (by omega) ok.1)
      (h.stack.writeAt (65536-d) n (by omega) ok.1)
    rw [eqn] at rd wr
    exact ⟨rd,wr⟩

end Span
end ProvableZdr.Llama2c.Main.Startup

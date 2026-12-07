import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputIssue

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86Proofs.Lift
open Launch Census WriteCensus Pid1Entries.Phase

/-- The value saved in the overflow slot is zero exactly while the output still fits. -/
def OverflowWord (s : KernelState) (size : Nat) : Prop :=
  ∃ ov : BitVec 64, Word s 0x447a98 ov ∧ (ov = 0 ↔ size ≤ 0x3618)

theorem OverflowWord.frame {s u n} (x : OverflowWord s n)
    (same : ∀ a, 0x447a98 ≤ a → a < 0x447aa0 → Control.gateByte u a = Control.gateByte s a) :
    OverflowWord u n := by
  obtain ⟨ov,word,flag⟩ := x
  exact ⟨ov,word.of_bytes (fun k hk => same _ (by omega) (by change k < 8 at hk; omega)),flag⟩

/-- A positive return reenters setup after adding to RSI, or retries the discard
buffer after setting the overflow word. -/
inductive GrowBack (used : Nat) (v : ThreadContext) : Prop where
  | fill (ip : v.RIP = 0x4057ce) (si : v.get .rsi = BitVec.ofNat 64 used)
  | discard (ip : v.RIP = 0x4057c9) (regs : DrainRegs used v.get)

inductive GrowControl (old : Nat) (n : BitVec 64) (v : ThreadContext) : Prop where
  | cmp (ip : v.RIP = 0x4057a2) (regs : DrainRegs (min old 0x3618) v.get)
      (si : v.get .rsi = v.get .rbx) (ax : v.get .rax = n)
  | branch (ip : v.RIP = 0x4057a9) (regs : DrainRegs (min old 0x3618) v.get)
      (si : v.get .rsi = v.get .rbx) (ax : v.get .rax = n) (cf : (fl v).CF = decide (old < 0x3618))
  | fill (ip : v.RIP = 0x4057cb) (small : old < 0x3618) (si : v.get .rsi = BitVec.ofNat 64 old) (ax : v.get .rax = n)
  | load (ip : v.RIP = 0x4057ab) (full : 0x3618 ≤ old) (regs : DrainRegs 0x3618 v.get) (ax : v.get .rax = n)
  | add (ip : v.RIP = 0x4057b3) (full : 0x3618 ≤ old) (regs : DrainRegs 0x3618 v.get) (ax : v.get .rax = n)
  | clamp (ip : v.RIP = 0x4057b6) (full : 0x3618 ≤ old) (regs : DrainRegs 0x3618 v.get)
      (positive : (fl v).CF = false → v.get .rcx ≠ 0)
  | move (ip : v.RIP = 0x4057bd) (full : 0x3618 ≤ old) (regs : DrainRegs 0x3618 v.get)
      (positive : (fl v).CF = false → v.get .rcx ≠ 0) (allOnes : v.get .rax = -1)
  | store (ip : v.RIP = 0x4057c1) (full : 0x3618 ≤ old) (regs : DrainRegs 0x3618 v.get) (positive : v.get .rcx ≠ 0)

set_option hygiene false in
local macro "grow_reg " row:ident wr:ident dest:term : tactic => `(tactic|
  (obtain ⟨eff,su,keep,same⟩ := reg_step $row (d := $dest) (fun _ => rfl) $wr inv sel ip run
   refine ⟨su,fun a _ => same a,?_⟩))

set_option hygiene false in
local macro "grow_kept" : term => `(regs.keep (fun r m => keep r (by simp at m; rcases m with rfl | rfl | rfl <;> decide)))

/-- Instruction-by-instruction update of the saturated length and the overflow slot.
On the discard arm the carry from RCX+RAX selects UINT64_MAX on overflow. -/
theorem outputGrow_step {h s w i u es old n w'} (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (next : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w')
    (pos : 0 < n.toNat) (room : old < 0x3618 → old+n.toNat ≤ 0x3618)
    (word : OverflowWord s old) (stage : GrowControl old n (ThreadContext.capture s)) :
    Control.selected u ∧ (∀ a, 0x447ac4 ≤ a → Control.gateByte u a = Control.gateByte s a) ∧
      ((OverflowWord u old ∧ GrowControl old n (ThreadContext.capture u)) ∨
       (OverflowWord u (old+n.toNat) ∧ GrowBack (min (old+n.toNat) 0x3618) (ThreadContext.capture u))) := by
  cases stage with
  | cmp ip regs si ax =>
    grow_reg F4011a0P18.row4057a2 W4011a0P18.write4057a2 .r8
    refine .inl ⟨word.frame (fun a _ _ => same a),.branch eff.rip grow_kept
      ((keep .rsi (by decide)).trans (si.trans (keep .rbx (by decide)).symm)) ((keep .rax (by decide)).trans ax) ?_⟩
    have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .rsi).toNat < 0x3618) := eff.flags.1
    change s.regValue .rsi = s.regValue .rbx at si
    have bx : s.regValue .rbx = BitVec.ofNat 64 (min old 0x3618) := regs.saved
    rw [si,bx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at cf
    change (StatusFlags.ofRFLAGS u.RFLAGS).CF = _
    rw [cf,Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
  | branch ip regs si ax cf =>
    obtain ⟨ext,gpr,flags,_,_,br⟩ := jcc8_exact_step 2 0x20 inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    obtain ⟨su,keep,_⟩ := jump_view sel ext gpr flags
    have same := none_frame W4011a0P18.write4057a9 inv sel ip run
    refine ⟨su,fun a _ => same a,.inl ⟨word.frame (fun a _ _ => same a),?_⟩⟩
    rcases br with ⟨taken,rip⟩ | ⟨fall,rip⟩
    · have small : old < 0x3618 := of_decide_eq_true (cf.symm.trans taken)
      exact .fill rip small ((keep .rsi).trans (si.trans (by simpa [Nat.min_eq_left (Nat.le_of_lt small)] using regs.saved))) ((keep .rax).trans ax)
    · have full : 0x3618 ≤ old := by have := of_decide_eq_false (cf.symm.trans fall); omega
      rw [Nat.min_eq_right full] at regs
      exact .load rip full (regs.keep fun r _ => keep r) ((keep .rax).trans ax)
  | fill ip small si ax =>
    grow_reg F4011a0P18.row4057cb W4011a0P18.write4057cb .rsi
    obtain ⟨ov,before,flag⟩ := word
    have eq : u.regValue .rsi = s.regValue .rsi + s.regValue .rax := eff.writes
    have count : s.regValue .rax = n := ax
    have off : s.regValue .rsi = BitVec.ofNat 64 old := si
    rw [off,count] at eq
    refine .inr ⟨⟨ov,before.of_bytes (fun k _ => same _),⟨fun _ => room small, fun _ => flag.mpr (Nat.le_of_lt small)⟩⟩,
      .fill eff.rip ?_⟩
    change u.regValue .rsi = _
    rw [eq,Nat.min_eq_left (room small),BitVec.ofNat_add,BitVec.ofNat_toNat]; simp
  | load ip full regs ax =>
    grow_reg F4011a0P18.row4057ab W4011a0P18.write4057ab .rcx
    exact .inl ⟨word.frame (fun a _ _ => same a),.add eff.rip full grow_kept ((keep .rax (by decide)).trans ax)⟩
  | add ip full regs ax =>
    grow_reg F4011a0P18.row4057b3 W4011a0P18.write4057b3 .rcx
    refine .inl ⟨word.frame (fun a _ _ => same a),.clamp eff.rip full grow_kept ?_⟩
    have sum : u.regValue .rcx = s.regValue .rcx + s.regValue .rax := eff.writes
    have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
      decide ((s.regValue .rcx+s.regValue .rax).toNat ≠ (s.regValue .rcx).toNat+(s.regValue .rax).toNat) := eff.flags.1
    have value : s.regValue .rax = n := ax
    intro nocarry zero
    change u.regValue .rcx = 0 at zero
    have exactSum := of_decide_eq_false (cf.symm.trans nocarry)
    rw [← sum,zero,value] at exactSum
    change ¬ 0 ≠ _ at exactSum
    omega
  | clamp ip full regs positive =>
    grow_reg F4011a0P18.row4057b6 W4011a0P18.write4057b6 .rax
    exact .inl ⟨word.frame (fun a _ _ => same a),.move eff.rip full grow_kept
      (fun cf z => positive ((congrArg StatusFlags.CF (flags_of_effect eff rfl)).symm.trans cf) ((keep .rcx (by decide)).symm.trans z)) eff.writes⟩
  | move ip full regs positive allOnes =>
    grow_reg F4011a0P18.row4057bd W4011a0P18.write4057bd .rcx
    have mov : u.regValue .rcx = if (StatusFlags.ofRFLAGS s.RFLAGS).CF then s.regValue .rax else s.regValue .rcx := eff.writes
    refine .inl ⟨word.frame (fun a _ _ => same a),.store eff.rip full grow_kept ?_⟩
    change u.regValue .rcx ≠ 0
    cases cf : (StatusFlags.ofRFLAGS s.RFLAGS).CF
    · rw [mov]; simp only [cf,Bool.false_eq_true,ite_false]; exact positive cf
    · have ax : s.regValue .rax = -1 := allOnes
      simp [mov,cf,ax]
  | store ip full regs positive =>
    obtain ⟨su,nxt,keep⟩ := fall_at F4011a0P18.step4057c1 (regs := [.rbx,.rbp,.r13]) (by decide) inv sel ip run
    have frame := const_frame W4011a0P18.write4057c1 (by decide) inv sel ip run
    have eff := (F4011a0P18.row4057c1.step inv.endpoint.refined.machine sel ip run).1
    have actual : memLoad u.external (s.regValue .rsp+0xc8) 64 = s.regValue .rcx := eff.writes
    rw [phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide))] at actual
    have written := Word.stored next.endpoint.refined.machine su actual (by decide) (by decide)
    refine ⟨su,fun a lo => frame a (.inr (by change 0x447a98+8 ≤ a; omega)),.inr ⟨⟨_,written,?_⟩,?_⟩⟩
    · change s.regValue .rcx ≠ 0 at positive
      exact ⟨fun z => (positive z).elim,fun lo => by omega⟩
    · rw [Nat.min_eq_right (show 0x3618 ≤ old+n.toNat by omega)]
      exact .discard nxt (regs.keep keep)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain

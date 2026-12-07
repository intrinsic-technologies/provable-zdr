import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfPro
import ProvableZdr.Llama2c.Img.Evals336

/-! The 29 iterations of REP STOSQ in musl's vsscanf. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

set_option maxRecDepth 8192 in
theorem lookupVss : image.func "vsscanf" = some (Fn.vsscanf.ir place_vsscanf) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.vsscanf.fn, place_vsscanf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "vsscanf")) rfl

abbrev clearAddr (p : BitVec 64) (i : Nat) := p + BitVec.ofNat 64 (8*i)

def clearFile (m : KernelData) (p : BitVec 64) : Nat → KernelData
  | 0 => m
  | i+1 => memStore (clearFile m p i) (clearAddr p i) 0#64

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

theorem clearKept {m : KernelData} {p : BitVec 64} (f : Region m p 232) (i : Nat) (hi : i ≤ 29) :
    KeptBytes m (clearFile m p i) [(p,232)] := by
  induction i with
  | zero => exact KeptBytes.refl _ _
  | succ i ih =>
    have fit : 8*i < 232 := by omega
    have ei := toNat_add_ofNat f.low fit
    exact (ih (by omega)).extend (KeptBytes.store _ _ _) List.mem_cons_self (by dsimp only [clearAddr]; omega)
      (by dsimp only [clearAddr]; omega) f.low

theorem clearWord {m : KernelData} {p : BitVec 64} (f : Region m p 232) (i j : Nat)
    (hi : i ≤ 29) (hj : j < i) : memLoad (clearFile m p i) (clearAddr p j) 64 = 0#64 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hs := (clearKept f i (by omega)).space
    rw [clearFile]
    by_cases eq : j = i
    · subst j
      exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((f.ofSpace hs).writeAt (8*i) 8 (by omega) (by decide))
    · have ap := f.apartAt (8*j) 8 (8*i) 8 (by omega) (by omega) (by decide) (by decide) (Or.inl (by omega))
      rw [memLoad_memStore_apart_kernel _ _ ((f.readAt (8*j) 8 (by omega) (by decide)).1) (Apart.of_space' hs ap)]
      exact ih (by omega) (by omega)

theorem clearLow {m : KernelData} {p : BitVec 64} (f : Region m p 232) (j : Nat) (hj : j < 29) :
    memLoad (clearFile m p 29) (clearAddr p j) 32 = 0#32 := by
  have eq := extractLsb'_memLoad (clearFile m p 29) (clearAddr p j) (n := 64) 0 32 (by decide) (by decide) (by decide)
  rw [clearWord f 29 j (by decide) hj] at eq
  simpa using eq.symm

noncomputable abbrev vssBlock (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"vsscanf", i, 0, ⟨v, b place_vsscanf, m⟩, []⟩

structure ClearRegs (c : Call) (p : BitVec 64) (i : Nat) (v : Regs) : Prop where
  ptr : word v 7 = clearAddr p i
  count : word v 1 = BitVec.ofNat 64 (29-i)
  zero : word v 0 = 0#64
  src : word v 8 = word c.args 7
  fmt : word v 6 = word c.args 6
  ap : word v 2 = word c.args 2
  sp : word v 4 = p
  df : v[22] = c.args[22]
  saved : CalleeSavedKept c.args v

private theorem oneClear {c : Call} {p : BitVec 64} (f : Region c.mem p 232) (df : c.args[22].get 1 = 0)
    (i : Nat) (hi : i < 29) (v : Regs) (h : ClearRegs c p i v) :
    ∃ w, (vssBlock 1 Fn.vsscanf.b1 v (clearFile c.mem p i)).blockStep image = .next
      (if i+1 < 29 then vssBlock 1 Fn.vsscanf.b1 w (clearFile c.mem p (i+1))
       else vssBlock 2 Fn.vsscanf.b2 w (clearFile c.mem p (i+1))) ∧ ClearRegs c p (i+1) w := by
  have nz : BitVec.ofNat 64 (29-i) ≠ 0 := by
    intro eq; have := congrArg BitVec.toNat eq; change (29-i) % (2^64) = 0 at this; omega
  have sub : BitVec.ofNat 64 (29-i) - 1 = BitVec.ofNat 64 (29-(i+1)) := by
    rw [show 29-(i+1) = 29-i-1 by omega]; exact BitVec.ofNat_sub_ofNat_of_le _ 1 (by omega) (by omega)
  have inc : clearAddr p i + 8 = clearAddr p (i+1) := by simp [clearAddr, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  have wr := (clearKept f i (by omega)).writable (f.writeAt (8*i) 8 (by omega) (by decide))
  have reg := h.count; have dst := h.ptr; have zero := h.zero
  unfold word at reg dst zero
  rw [Thread.blockStep_enter lookupVss, Fn.vsscanf.b1_eval]
  dsimp only
  rw [reg, dst, zero, h.df, image_code]
  simp only [nz, false_or, df, true_and, wr, ↓reduceIte, sub, inc]
  by_cases more : i+1 < 29
  · have nonzero : BitVec.ofNat 64 (29-(i+1)) ≠ 0 := by
      intro eq; have := congrArg BitVec.toNat eq; change (29-(i+1)) % (2^64) = 0 at this; omega
    simp only [bne_iff_ne.mpr nonzero, more, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func lookupVss,
      Fn.vsscanf.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, rfl, rfl, h.zero, h.src, h.fmt, h.ap, h.sp, rfl, h.saved⟩
  · have none : 29-(i+1) = 0 := by omega
    simp only [none, show (BitVec.ofNat 64 0 != 0) = false from rfl, Bool.false_eq_true, more, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookupVss, Fn.vsscanf.ir, Table.reduceGet?, Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, rfl, by change BitVec.ofNat 64 0 = BitVec.ofNat 64 (29-(i+1)); rw [none],
      h.zero, h.src, h.fmt, h.ap, h.sp, rfl, h.saved⟩

private theorem clearLoop {c : Call} {p : BitVec 64} (f : Region c.mem p 232) (df : c.args[22].get 1 = 0)
    (left i : Nat) (rem : i+left+1 = 29) (v : Regs) (h : ClearRegs c p i v) :
    ∃ w, StepsLe image (left+1) (vssBlock 1 Fn.vsscanf.b1 v (clearFile c.mem p i))
      (vssBlock 2 Fn.vsscanf.b2 w (clearFile c.mem p 29)) ∧ ClearRegs c p 29 w := by
  obtain ⟨w, step, live⟩ := oneClear f df i (by omega) v h
  induction left generalizing i v w with
  | zero =>
    have eq : i+1 = 29 := by omega
    rw [eq, ite_eq_right (by decide : ¬29<29)] at step
    exact ⟨w, StepsLe.blockAt lookupVss step (by decide), eq ▸ live⟩
  | succ l ih =>
    have more : i+1<29 := by omega
    rw [ite_eq_left more] at step
    obtain ⟨u, next, live'⟩ := oneClear f df _ more w live
    obtain ⟨z, rest, final⟩ := ih (i+1) (by omega) w live u next live'
    exact ⟨z, ((StepsLe.blockAt lookupVss step (n := 1) (by decide)).trans rest).mono (by omega), final⟩

/-- From entry through all 29 stores to the FILE initialization and call block. -/
theorem vssClear {c : Call} {p : BitVec 64} (f : Region c.mem p 232) (df : c.args[22].get 1 = 0)
    (sp : c.rsp = p + 248#64) {Bk : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (k : ∀ w, ClearRegs c p 29 w → Runs Bk (vssBlock 2 Fn.vsscanf.b2 w (clearFile c.mem p 29)) Q) :
    Runs (40 + Bk) (vssBlock 0 Fn.vsscanf.b0 c.args c.mem) Q := by
  have rsp : Value.get 64 c.args[4] = p + 248#64 := sp
  apply Runs.mono
  apply Runs.stepK lookupVss 10
  · rw [Thread.blockStep_enter lookupVss, Fn.vsscanf.b0_eval]
    scan_simp [rsp, Thread.enter_of_func lookupVss, Fn.vsscanf.ir]; rfl
  · have advance (v : Regs) (init : ClearRegs c p 0 v) : Runs (29 + Bk) (vssBlock 1 Fn.vsscanf.b1 v c.mem) Q := by
      obtain ⟨w, run, live⟩ := clearLoop f df 28 0 rfl v init
      obtain ⟨o, rest, post⟩ := k w live
      exact ⟨o, run.exec rest, post⟩
    apply advance
    exact ⟨by simp [word, clearAddr], rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  all_goals first | decide | omega

end ProvableZdr.Llama2c.Musl.Fmt.Scan

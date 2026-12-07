import ProvableZdr.Llama2c.Img.Evals432
import ProvableZdr.Llama2c.Img.Evals433
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Step
import ProvableZdr.Llama2c.Musl.Fmt.Scan.File
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Split

/-! # `__toread` on vsscanf's string FILE

With no pending output (`wpos = wbase`) and no `F_NORD`/`F_EOF`, `__toread`
sets `mode |= mode - 1`, clears `wend`, `wpos`, `wbase`, puts `rpos = rend = buf`
and returns 0. Unlike B's `Stdio.Toread.within` it states DF kept and the
result as `Live` fields. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore

set_option maxRecDepth 8192 in
theorem lookupToread : image.func "__toread" = some (Fn.__toread.ir place___toread) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__toread.fn, place___toread⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__toread")) rfl

/-- A call that takes the string FILE at RDI. -/
structure FileCall extends Call where
  src : BitVec 64
  s : SF

def toreadSpec : FnSpec KernelData where
  Ctx := FileCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Sep m (word v 7) 232 (c.rsp - 8) 16 ∧ Live m (word v 7) c.src c.s
  post c o := c.Returns o ∧ o.values[22] = c.args[22] ∧ word o.values 0 = 0#64 ∧
    Live o.store (word c.args 7) c.src { c.s with rpos := c.src, rend := c.src, mode := (c.s.mode - 1) ||| c.s.mode } ∧
    KeptBytes c.mem o.store [(c.rsp - 8, 8), (word c.args 7, 232)]

theorem modeCalc (x : BitVec 32) : (BitVec.setWidth 32 (BitVec.setWidth 64 x - 1#64) ||| x) = ((x - 1) ||| x) := by
  congr 1; bv_omega

set_option maxHeartbeats 4000000 in
theorem toread_within : SatisfiesWithin image "__toread" toreadSpec (fun _ => 30) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, sep, live⟩
  change FileCall at c
  have fr := sep.right
  obtain ⟨-, -⟩ := (fr.base_toNat (by decide) : 8 ≤ c.rsp.toNat ∧ _)
  have rsp : c.rsp = (c.rsp - 8) + 8#64 := by bv_omega
  generalize hB : c.rsp - 8 = B at fr sep rsp
  generalize hp : word c.args 7 = p at sep live
  have entry : Thread.enterFn image "__toread" c.args c.mem [] =
      some ⟨"__toread", 0, 0, ⟨c.args, Fn.__toread.b0 place___toread, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupToread]; rfl
  have g4 : Value.get 64 c.args[4] = B + 8#64 := rsp
  have g7 : Value.get 64 c.args[7] = p := hp
  have rret : (memLoad c.mem (B + 8#64) 64).toNat < Memory.userLimit := by
    have := ret.2; unfold Call.ret at this; rw [rsp] at this; exact this
  refine within_of_runs entry ?_
  apply Runs.mono
  apply Runs.stepK lookupToread 9
  · rw [Thread.blockStep_enter lookupToread, Fn.__toread.b0_eval]
    scan_simp [g4, g7, fr.rdL, fr.wrL, fr.rd0L, fr.wr0L, fr.hitL, fr.hit0L, fr.skipL, fr.skipA0L, fr.skipB0L,
      sep.left.rdL, sep.left.wrL, sep.left.rd0L, sep.left.wr0L, sep.left.hitL, sep.left.hit0L, sep.left.skipL,
      sep.left.skipA0L, sep.left.skipB0L, sep.out, sep.outA0, sep.outB0, sep.outAB0, sep.symm.out,
      sep.symm.outA0, sep.symm.outB0, sep.symm.outAB0, live.mode, live.wpos, live.wbase, Thread.enter_of_func lookupToread, Fn.__toread.ir]
    rfl
  apply Runs.stepK lookupToread 6
  · rw [Thread.blockStep_enter lookupToread, Fn.__toread.b2_eval]
    scan_simp [memStore_split128, BitVec.zero_add, zero_lo, zero_hi, fr.rdL, fr.wrL, fr.rd0L, fr.wr0L, fr.hitL, fr.hit0L, fr.skipL, fr.skipA0L, fr.skipB0L,
      sep.left.rdL, sep.left.wrL, sep.left.rd0L, sep.left.wr0L, sep.left.hitL, sep.left.hit0L, sep.left.skipL,
      sep.left.skipA0L, sep.left.skipB0L, sep.out, sep.outA0, sep.outB0, sep.outAB0, sep.symm.out,
      sep.symm.outA0, sep.symm.outB0, sep.symm.outAB0, live.flags, Thread.enter_of_func lookupToread, Fn.__toread.ir]
    rfl
  apply Runs.stepK lookupToread 8
  · rw [Thread.blockStep_enter lookupToread, Fn.__toread.b3_eval]
    scan_simp [memStore_split128, BitVec.zero_add, punpck_lo, punpck_hi, fr.rdL, fr.wrL, fr.rd0L, fr.wr0L, fr.hitL, fr.hit0L, fr.skipL, fr.skipA0L, fr.skipB0L,
      sep.left.rdL, sep.left.wrL, sep.left.rd0L, sep.left.wr0L, sep.left.hitL, sep.left.hit0L, sep.left.skipL,
      sep.left.skipA0L, sep.left.skipB0L, sep.out, sep.outA0, sep.outB0, sep.outAB0, sep.symm.out,
      sep.symm.outA0, sep.symm.outB0, sep.symm.outAB0, live.buf, live.size, Thread.enter_of_func lookupToread, Fn.__toread.ir]
    rfl
  apply Runs.doneK lookupToread 2
  · rw [Thread.blockStep_enter lookupToread, Fn.__toread.b4_eval]
    scan_simp [memStore_split128, BitVec.zero_add, fr.rdL, fr.wrL, fr.rd0L, fr.wr0L, fr.hitL, fr.hit0L, fr.skipL, fr.skipA0L, fr.skipB0L,
      sep.left.rdL, sep.left.wrL, sep.left.rd0L, sep.left.wr0L, sep.left.hitL, sep.left.hit0L, sep.left.skipL,
      sep.left.skipA0L, sep.left.skipB0L, sep.out, sep.outA0, sep.outB0, sep.outAB0, sep.symm.out,
      sep.symm.outA0, sep.symm.outB0, sep.symm.outAB0, rret]
    rfl
  · have hret : c.ret = memLoad c.mem (B + 8#64) 64 := by unfold Call.ret; rw [rsp]
    refine ⟨⟨?qtag, ?qrsp, ?qcs⟩, ?qdf, ?qax, ?qlive, ?qkept⟩
    case qtag => rw [hret]
    case qrsp => call_norm; rw [g4]; bv_omega
    case qcs =>
      call_norm; simp only [true_and, savedControls]
      dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    case qdf => rfl
    case qax => call_norm
    case qlive =>
      rw [hp]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        scan_simp [modeCalc, BitVec.zero_add, fr.rdL, fr.wrL, fr.rd0L, fr.wr0L, fr.hitL, fr.hit0L, fr.skipL, fr.skipA0L, fr.skipB0L,
          sep.left.rdL, sep.left.wrL, sep.left.rd0L, sep.left.wr0L, sep.left.hitL, sep.left.hit0L, sep.left.skipL,
          sep.left.skipA0L, sep.left.skipB0L, sep.out, sep.outA0, sep.outB0, sep.outAB0, sep.symm.out,
          sep.symm.outA0, sep.symm.outB0, sep.symm.outAB0, live.flags, live.rpos, live.rend, live.wpos, live.wbase,
          live.read, live.buf, live.size, live.mode, live.lock, live.cookie, live.shend, live.shlim, live.shcnt]
    case qkept =>
      have fr8 : Region c.mem B 8 := by simpa using fr.sub 0 8 (by decide) (by decide)
      have e : [(c.rsp - 8, 8), (word c.args 7, 232)] = [(B, 8), (p, 232)] := by rw [hB, hp]
      rw [e]
      kept_chain2 fr8, sep.left
  all_goals first | decide | (dsimp only; omega)

end ProvableZdr.Llama2c.Musl.Fmt.Scan

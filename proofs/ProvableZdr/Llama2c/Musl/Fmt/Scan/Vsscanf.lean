import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfScan
import ProvableZdr.Llama2c.Musl.Fmt.Scan.VssFile

/-! vsscanf builds the string FILE, calls vfscanf, then returns the result. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

structure VssCall extends Call where
  outer : ScanCall
  base : BitVec 64

def vssSpec : FnSpec KernelData where
  Ctx := VssCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ ScanLayout c.outer c.base ∧ ScanSite c.outer c.base m ∧
    c.rsp = c.base+888#64 ∧ v[22].get 1 = 0 ∧ word v 7 = scanSrc c.outer ∧ word v 6 = fmtAddr ∧
    word v 2 = c.base+904#64
  post c o := c.Returns o ∧ word o.values 0 = c.outer.piece.result.1.setWidth 64 ∧
    memLoad o.store (scanDst c.outer) 8 = resultByte c.outer.piece (memLoad c.outer.mem (scanDst c.outer) 8) ∧
    KeptBytes c.outer.mem o.store (outerFoot c.outer c.base)

private theorem retVf : place_vsscanf.pc Fn.vsscanf.code 13 = 0x40bf85#64 := by decide +kernel

private theorem readAddr : place_vsscanf.pc Fn.vsscanf.code 6 +
    (7#64 + (place_vsscanf.rel32 Fn.vsscanf.code 0).signExtend 64) = stringReadAddr := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem vsscanf_within : SatisfiesWithin image "vsscanf" vssSpec (fun _ => 14100) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ret,l,site,sp,df,src,fmt,ap⟩
  change VssCall at c
  let B := c.base
  let p := B+640#64
  have f : Region c.mem B 1120 := l.stack.ofSpace site.kept.space
  have fp : Region c.mem p 232 := f.sub 640 232 (by decide) (by decide)
  have sub : p - 8#64 = B+632#64 := by dsimp only [p]; bv_omega
  have ent : Thread.enterFn image "vsscanf" c.args c.mem [] =
      some (vssBlock 0 Fn.vsscanf.b0 c.args c.mem) := by rw [Thread.enterFn_of_func lookupVss]; rfl
  apply within_of_runs ent
  apply Runs.mono (vssClear fp df (by rw [sp]; dsimp only [p,B]; bv_omega) ?_) (show 40+14060 ≤ 14100 by decide)
  intro w regs
  have w4 : Value.get 64 w[4] = p := regs.sp
  have w8 : Value.get 64 w[8] = scanSrc c.outer := regs.src.trans src
  have w2 : Value.get 64 w[2] = B+904#64 := regs.ap.trans ap
  have w6 : Value.get 64 w[6] = fmtAddr := regs.fmt.trans fmt
  let mk := initFile c.mem p (scanSrc c.outer)
  let pushed := memStore mk (B+632#64) 0x40bf85#64
  have cleared := clearKept fp 29 (by decide)
  have hc : Memory.space (clearFile c.mem p 29) = Memory.space c.mem := cleared.space
  have init := initFileKept fp (scanSrc c.outer)
  have ei := toNat_add_ofNat f.low (show 640 < 1120 by decide)
  have k0 : KeptBytes c.mem mk [(B,888)] := init.widen (fun x hx => by
    rw [List.mem_singleton] at hx; subst x
    exact ⟨(B,888),List.mem_cons_self, by dsimp only [p]; omega, by dsimp only [p]; omega,
      by dsimp only; have := f.low; omega⟩)
  have f888 : Region c.mem B 888 := by simpa using f.sub 0 888 (by decide) (by decide)
  have kp : KeptBytes c.mem pushed [(B,888)] := f888.keptStore k0 List.mem_cons_self (a := 632#64) _ (by decide)
  have siteP := site.transfer l kp
  have sep : Sep c.mem p 232 B 640 :=
    ⟨fp, by simpa using f.sub 0 640 (by decide) (by decide), by
      simpa only [p,B,BitVec.add_zero] using f.apartAt 640 232 0 640 (by decide) (by decide) (by decide) (by decide)
        (Or.inr (by decide))⟩
  have live : Live mk p (scanSrc c.outer) (SF.fresh (scanSrc c.outer)) := initFileLive fp (scanSrc c.outer)
  have hs : Memory.space mk = Memory.space c.mem := init.space
  have liveP : Live pushed p (scanSrc c.outer) (SF.fresh (scanSrc c.outer)) := by
    dsimp only [pushed]
    constructor <;> scan_simp [sep.out, sep.outA0, live.flags, live.rpos, live.rend, live.wpos, live.wbase,
      live.read, live.buf, live.size, live.mode, live.lock, live.cookie, live.shend, live.shlim, live.shcnt]
  have pushedRet : memLoad pushed (B+632#64) 64 = 0x40bf85#64 := f.hitL _ hs (by decide)
  have outerRet : memLoad pushed (B+888#64) 64 = c.ret := by
    rw [highSlot f kp 888 64 (by decide) (by decide) (by decide) (by decide)]
    unfold Call.ret; rw [sp]
  apply Runs.mono
  apply Runs.callK vfscanf_within (c := ⟨asVf c.outer B _ pushed, B, c.outer.piece⟩) lookupVss 15
  · rw [Thread.blockStep_enter lookupVss, Fn.vsscanf.b2_eval]
    scan_simp [w4, w8, sub, fp.wrL, f.wrL, readAddr, retVf, cleared.space]
    rfl
  · refine ⟨⟨rfl,rfl⟩, ?_, ?_, rfl⟩
    · apply siteP.vfPre l
      · rfl
      · rfl
      · exact w6
      · exact w2
      · exact ⟨f.rdL kp.space (by decide), by change (memLoad pushed (B+632#64) 64).toNat < _; rw [pushedRet]; decide⟩
      · exact regs.df ▸ df
    · exact liveP
  · intro o post
    obtain ⟨⟨tag, rsp, keep⟩, _, ax, dst, kept⟩ := post
    change o.tag = some ⟨64, memLoad pushed (B+632#64) 64⟩ at tag
    rw [pushedRet] at tag
    change Value.get 64 o.values[4] = B + 632#64 + 8#64 at rsp
    have rsp' : Value.get 64 o.values[4] = B+640#64 := by rw [rsp, BitVec.add_assoc]; rfl
    change KeptBytes pushed o.store [(B,632),(p,232),(Value.get 64 w[2],4),(scanDst c.outer,1)] at kept
    rw [w2] at kept
    obtain ⟨allKept, slot⟩ := siteP.afterVf l kept
    have old := siteP.dstByte l
    change memLoad o.store (scanDst c.outer) 8 = resultByte c.outer.piece (memLoad pushed (scanDst c.outer) 8) at dst
    rw [old] at dst
    have back : memLoad o.store (B+888#64) 64 = c.ret := slot.trans outerRet
    have low : (memLoad o.store (B+888#64) 64).toNat < Memory.userLimit := back ▸ ret.2
    have finalF : Region o.store B 1120 := l.stack.ofSpace allKept.space
    refine ⟨by rw [tag]; rfl, _, by simp only [Thread.enter_of_func lookupVss, Fn.vsscanf.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
    apply Runs.doneK lookupVss 10
    · rw [Thread.blockStep_enter lookupVss, Fn.vsscanf.b3_eval]
      scan_simp [rsp', finalF.rdL, low]
      rfl
    · refine ⟨⟨?_, ?_, ?_⟩, ?_, dst, allKept⟩
      · rw [back]
      · change B+896#64 = c.rsp+8#64
        rw [sp, BitVec.add_assoc]; rfl
      · exact regs.saved.trans keep
      · exact ax
    · decide
  all_goals decide

end ProvableZdr.Llama2c.Musl.Fmt.Scan

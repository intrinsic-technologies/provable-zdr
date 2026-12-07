import ProvableZdr.Llama2c.Musl.Fmt.Scan.Vsscanf
import ProvableZdr.Llama2c.Img.Evals251
import ProvableZdr.Llama2c.Img.Evals252

/-! The variadic entry of musl's sscanf and the public formatting obligation. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt

open Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

set_option maxRecDepth 8192 in
private theorem lookupSscanf : image.func "sscanf" = some (Fn.sscanf.ir place_sscanf) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.sscanf.fn, place_sscanf⟩)
    (i := entries.findIdx (fun e => e.fn.name == "sscanf")) rfl

private theorem vssRet : place_sscanf.pc Fn.sscanf.code 23 = 0x409047#64 := by decide +kernel

private def saveArgs (c : ScanCall) (B : BitVec 64) : KernelData :=
  memStore (memStore (memStore (memStore c.mem (B+944#64) (scanDst c)) (B+952#64) (word c.args 1))
    (B+960#64) (word c.args 8)) (B+968#64) (word c.args 9)

private def pushVss (c : ScanCall) (B : BitVec 64) : KernelData :=
  memStore (memStore (memStore (memStore (memStore (saveArgs c B) (B+904#64) 16#32)
    (B+912#64) (B+1120#64)) (B+908#64) 48#32) (B+920#64) (B+928#64)) (B+888#64) 0x409047#64

private theorem vaSite {c : ScanCall} {B : BitVec 64} (l : ScanLayout c B) :
    ScanSite c B (pushVss c B) := by
  have f := l.stack
  have f1112 : Region c.mem B 1112 := by simpa using f.sub 0 1112 (by decide) (by decide)
  unfold pushVss saveArgs
  constructor
  · kept_chain f1112
  all_goals scan_simp [f.hitL, f.skipL]

set_option maxHeartbeats 4000000 in
/-- On the frozen image, decode's call of sscanf returns the specified count
and changes the destination byte exactly on an encoded piece. -/
theorem sscanf_within : SscanfObligation (fun _ => 14200) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ret,room,df,piece,src0,fmtArg,fmt,al,dstW,dst0,sd,sf,ds,ff,fd,tab,tf⟩
  change ScanCall at c
  change c.rsp.toNat ≥ 1112 ∧ Region c.mem (c.rsp-BitVec.ofNat 64 1112) 1120 at room
  let B := c.rsp-BitVec.ofNat 64 1112
  have f : Region c.mem B 1120 := room.2
  rw [scanFormat_length] at ff fd
  have l : ScanLayout c B := ⟨f, ⟨src0, piece⟩, fmt, dstW, dst0, sf, sd, ff, fd, ds, tab, tf⟩
  have sp : c.rsp = B+1112#64 := by dsimp only [B]; bv_omega
  have r4 : Value.get 64 c.args[4] = B+1112#64 := sp
  have al0 : (Value.get 64 c.args[0]).setWidth 8 = 0#8 := al
  have site := vaSite l
  have saved : Memory.space (saveArgs c B) = Memory.space c.mem := by simp only [saveArgs, space_memStore]
  have pushedRet : memLoad (pushVss c B) (B+888#64) 64 = 0x409047#64 := by
    unfold pushVss
    scan_simp [f.hitL]
  have ent : Thread.enterFn image "sscanf" c.args c.mem [] =
      some ⟨"sscanf", 0, 0, ⟨c.args, Fn.sscanf.b0 place_sscanf, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupSscanf]; rfl
  apply within_of_runs ent
  apply Scan.Runs.mono
  apply Scan.Runs.stepK lookupSscanf 15
  · rw [Thread.blockStep_enter lookupSscanf, Fn.sscanf.b0_eval]
    scan_simp [r4, al0, f.wrL, Thread.enter_of_func lookupSscanf, Fn.sscanf.ir]
    rfl
  apply Scan.Runs.callK vsscanf_within (c := ⟨⟨_,pushVss c B⟩,c,B⟩) lookupSscanf 20
  · rw [Thread.blockStep_enter lookupSscanf, Fn.sscanf.b2_eval]
    scan_simp [f.wrL, vssRet]
    rfl
  · refine ⟨⟨rfl,rfl⟩, ?r,l,site,rfl,df,rfl,fmtArg,rfl⟩
    case r =>
      exact ⟨f.rdL site.kept.space (by decide), by
        change (memLoad (pushVss c B) (B+888#64) 64).toNat < _
        rw [pushedRet]; decide⟩
  · intro o post
    obtain ⟨⟨tag, rsp, keep⟩, ax, dst, kept⟩ := post
    change o.tag = some ⟨64, memLoad (pushVss c B) (B+888#64) 64⟩ at tag
    rw [pushedRet] at tag
    change Value.get 64 o.values[4] = B+888#64+8#64 at rsp
    have rsp' : Value.get 64 o.values[4] = B+896#64 := by rw [rsp, BitVec.add_assoc]; rfl
    have back : memLoad o.store (B+1112#64) 64 = c.ret := by
      rw [kept.load (f.readAt 1112 8 (by decide) (by decide)).1 ?_]
      · unfold Call.ret; rw [sp]
      · intro w hw
        simp only [outerFoot, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact (f.apartOut l.df 1112 8 (by decide) (by decide)).symm
        · simpa using f.apartAt 1112 8 0 1112 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
    have low : (memLoad o.store (B+1112#64) 64).toNat < Memory.userLimit := back ▸ ret.2
    have lastF := f.ofSpace kept.space
    refine ⟨by rw [tag]; rfl, _, by simp only [Thread.enter_of_func lookupSscanf, Fn.sscanf.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
    apply Scan.Runs.doneK lookupSscanf 10
    · rw [Thread.blockStep_enter lookupSscanf, Fn.sscanf.b3_eval]
      scan_simp [rsp', lastF.rdL, low]
      rfl
    · refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, kept⟩
      · rw [back]
      · change B+1120#64 = c.rsp+8#64
        rw [sp, BitVec.add_assoc]; rfl
      · exact keep
      · exact ax
      · change memLoad o.store (scanDst c) 8 = resultByte c.piece (memLoad c.mem (scanDst c) 8) at dst
        cases e : c.piece.result.2 <;> simpa [resultByte, e] using dst
    · decide
  all_goals first | decide | (change _ ≤ 14200; decide)

end ProvableZdr.Llama2c.Musl.Fmt

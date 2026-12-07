import ProvableZdr.Gate.Census.Prov.SpillRows
import ProvableZdr.Gate.Census.Prov.WordMemory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxPartsBase
import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoHistory
import ProvableZdr.Gate.Census.Rows.F400400
import ProvableZdr.Gate.Census.Rows.F4011a0P19

/-! # The reply pointer at the seal header

The spill reload at `0x405d70` and the cleanup pop at `0x400506` converge at
`0x403a69`. On the cleanup path the original pointer comes from the two measured
branches and the push at `0x400401`. The saved word is `[0x4479b8, 0x4479c0)`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.SealRestore

open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86Proofs CallSetup Census Census.Prov Sub.Kept
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def restored : Row where
  anchors := [Span.at 0x405d70, Span.at 0x400506 [0x403a64]]
  live := [⟨0x405d78, 0x405d86, []⟩, ⟨0x400508, 0x400509, [0x403a64]⟩,
    ⟨0x403a69, 0x403aaa, []⟩]
  regs := [.r15]

def beforePush : Row where
  anchors := [Span.at 0x40379f, Span.at 0x4037ad]
  live := [⟨0x403a61, 0x403a64, []⟩, ⟨0x400400, 0x400401, [0x403a64]⟩]
  regs := [.r15]

def saved : Row where
  anchors := [Span.at 0x400401 [0x403a64]]
  live := [⟨0x400403, 0x400506, [0x403a64]⟩,
    ⟨0x400280, 0x400297, [0x40041a, 0x403a64]⟩,
    ⟨0x400260, 0x400272, [0x400446, 0x403a64]⟩,
    ⟨0x400220, 0x400234, [0x4004c7, 0x403a64]⟩]
  bytes := [(0x4479b8, 0x4479c0)]

theorem restored_closed : restored.closed = true := by decide +kernel
theorem beforePush_closed : beforePush.closed = true := by decide +kernel
theorem saved_closed : saved.closed = true := by decide +kernel

variable {F : List Edge → KernelState → Prop} [CryptoHistory F]

theorem longReload {h s w i u es} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (ip : s.RIP = 0x405d70)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .r15 = 0x5510f1 := by
  have pc : (ThreadContext.capture s).RIP.toNat = 0x405d70 := by change s.RIP.toNat = _; rw [ip]; rfl
  have table : Sub.Pid1Stack.Pid1Table h s := (CryptoHistory.parts src).frames.2.2.2.2
  have word := sealWord_of_table (ctx := ThreadContext.capture s) (by rw [pc]; decide +kernel)
    (table.1 sel (by rw [pc]; decide +kernel))
  have stack : s.regValue .rsp = 0x4479d0 := BitVec.eq_of_toNat_eq
    (inv.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext sel.1 sel.2)
      (Or.inr (by change 0x4057f6 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x405e1f; rw [ip]; decide)))
  have wr := (F4011a0P19.row405d70.step inv.endpoint.refined.machine sel ip step).1.writes
  change u.regValue .r15 = memLoad s.external (s.regValue .rsp + 0x1c8) 64 at wr
  rw [wr, stack]
  exact WordAt.memLoad_eq (addr := 0x447b98) (val := 0x5510f1) sel word

private theorem constantRsp {h s pc value} (parts : Parts h s) (sel : Control.selected s)
    (atPC : s.RIP.toNat = pc) (point : Sub.Pid1Stack.rspIn pc = (value, value)) :
    (s.regValue .rsp).toNat = value := by
  have b := SessionRbxParts.rsp_in parts.frames.2.1 sel
  rw [atPC, point] at b
  exact Nat.le_antisymm b.2 b.1

private theorem r15BeforePush {h s w} (inv : Invariant installed h s w) (src : F h s)
    (sel : Control.selected s) (position : onSpan h (ThreadContext.capture s)
      (Span.at 0x400401 [0x403a64])) : s.regValue .r15 = 0x5510f1 := by
  have holds := Row.holds_of_regs beforePush beforePush_closed (by simp [beforePush]) rfl
    (by simp [beforePush]) inv (CryptoHistory.parts src) (CryptoHistory.past src)
  have on : onSpan h (ThreadContext.capture s) ⟨0x400400, 0x400401, [0x403a64]⟩ :=
    ⟨Nat.le_trans (by decide : 0x400400 ≤ 0x400401) position.1, position.2⟩
  obtain ⟨h0,e0,w0,rest,i,cut,inv0,dec,sel0,anch,regs,_⟩ :=
    holds _ (SessionRbxParts.here_of sel) ⟨_, by simp [beforePush], on⟩
  have st := SessionRbxParts.anchor_step inv cut dec
  have src0 := CryptoHistory.earlier src cut
  change (ThreadContext.capture s).get .r15 = _
  rw [regs .r15 (by simp [beforePush])]
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,mem,_⟩
  · simp only [beforePush, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    all_goals
      have ip := SessionRbxParts.pc_of_at rfl rfl lo hi
      have pc := congrArg BitVec.toNat ip
      rw [own_regs (r := beforePush) (by decide +kernel) inv0 sel0 pc st .r15 (by simp [beforePush])]
      apply sealR15_of_table (ctx := ThreadContext.capture e0.before)
      · change e0.before.RIP.toNat ∈ _; rw [ip]; decide +kernel
      · exact (CryptoHistory.parts src0).frames.2.2.2.2.1 sel0
          (by change (gateTable e0.before.RIP.toNat).isSome; rw [ip]; decide +kernel)
  · simp [beforePush] at mem

private theorem cleanupReload {h s w i u es} (inv : Invariant installed h s w)
    (src : F h s) (holds : saved.Holds h s) (sel : Control.selected s)
    (position : onSpan h (ThreadContext.capture s) (Span.at 0x400506 [0x403a64]))
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .r15 = 0x5510f1 := by
  have on : onSpan h (ThreadContext.capture s) ⟨0x400403, 0x400506, [0x403a64]⟩ :=
    ⟨Nat.le_trans (by decide : 0x400403 ≤ 0x400506) position.1, position.2⟩
  obtain ⟨h0,e0,w0,rest,j,cut,inv0,dec,sel0,anch,_,bytes,_⟩ :=
    holds _ (SessionRbxParts.here_of sel) ⟨_, by simp [saved], on⟩
  rcases anch with ⟨_,p,mem,atPush⟩ | ⟨p,mem,_⟩
  · have mem' : p = Span.at 0x400401 [0x403a64] := List.mem_singleton.mp mem
    subst p
    have src0 := CryptoHistory.earlier src cut
    have st := SessionRbxParts.anchor_step inv cut dec
    have ip : e0.before.RIP = 0x400401 := SessionRbxParts.pc_of_at rfl rfl atPush.1 atPush.2.1
    have rsp : e0.before.regValue .rsp = 0x4479c0 := BitVec.eq_of_toNat_eq
      (constantRsp (CryptoHistory.parts src0) sel0 (congrArg BitVec.toNat ip) (by decide +kernel))
    have eff := WriteCensus.gateStepExactBacking F400400.row400401 inv0.endpoint.refined.machine sel0 ip st
    have stored : memLoad e0.after.external (e0.before.regValue .rsp - 8) 64 =
        e0.before.regValue .r15 := eff.1.writes.2
    rw [rsp, r15BeforePush inv0 src0 sel0 atPush] at stored
    have word0 := WordAt.of_bss_load (addr := 0x4479b8) (val := 0x5510f1)
      inv0.endpoint.refined.machine sel0 (by rw [eff.2]) (by decide) (by decide) stored
    have word : WordAt s 0x4479b8 0x5510f1 := by
      refine ⟨word0.1, word0.2.1, fun k hk => ?_⟩
      apply Eq.trans (bytes _ ⟨(0x4479b8, 0x4479c0), by simp [saved], by dsimp; omega⟩)
      exact word0.2.2 k hk
    have ip' : s.RIP = 0x400506 := SessionRbxParts.pc_of_at rfl rfl position.1 position.2.1
    have rsp' : s.regValue .rsp = 0x4479b8 := BitVec.eq_of_toNat_eq
      (constantRsp (CryptoHistory.parts src) sel (congrArg BitVec.toNat ip') (by decide +kernel))
    have load : u.regValue .r15 = memLoad s.external (s.regValue .rsp) 64 :=
      (SessionRbxParts.effectAt F400400.row400506 inv sel step ip').writes.1
    rw [load, rsp']
    exact WordAt.memLoad_eq (addr := 0x4479b8) sel word
  · simp [saved] at mem

/-- The two restore instructions establish the reply pointer on every path to the seal header. -/
theorem r15_at_header (slot : ∀ {h s w}, Invariant installed h s w → F h s → saved.Holds h s)
    {h s w} (inv : Invariant installed h s w) (src : F h s) (sel : Control.selected s)
    (ip : s.RIP = 0x403aaa) : s.regValue .r15 = 0x5510f1 := by
  have holds := Row.holds_of_regs restored restored_closed (by simp [restored]) rfl
    (by simp [restored]) inv (CryptoHistory.parts src) (CryptoHistory.past src)
  have pc : (ThreadContext.capture s).RIP.toNat = 0x403aaa := congrArg BitVec.toNat ip
  have on : onSpan h (ThreadContext.capture s) ⟨0x403a69, 0x403aaa, []⟩ :=
    ⟨by rw [pc]; decide, by rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨h0,e0,w0,rest,i,cut,inv0,dec,sel0,anch,regs,_⟩ :=
    holds _ (SessionRbxParts.here_of sel) ⟨_, by simp [restored], on⟩
  change (ThreadContext.capture s).get .r15 = _
  rw [regs .r15 (by simp [restored])]
  have src0 := CryptoHistory.earlier src cut
  have st := SessionRbxParts.anchor_step inv cut dec
  rcases anch with ⟨_,p,mem,atPC⟩ | ⟨p,mem,_⟩
  · simp only [restored, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact longReload inv0 src0 sel0 (SessionRbxParts.pc_of_at rfl rfl atPC.1 atPC.2.1) st
    · exact cleanupReload inv0 src0 (slot inv0 src0) sel0 atPC st
  · simp [restored] at mem

end ProvableZdr.Gate.Proof.KfSigkill.SealRestore

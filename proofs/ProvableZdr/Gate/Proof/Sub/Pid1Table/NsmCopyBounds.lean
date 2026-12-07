import ProvableZdr.Gate.Proof.Sub.Kept.LibStoresSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmEncoderTail

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmCopies
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources
open KfSigkill.SessionRbxParts KfSigkill.ConfigFd.Issue

def callers : List Nat := [0x40194a,0x401bed,0x401c08,0x402d35]

private def key : Row where
  anchors := [Span.at 0x40143f]
  live := [⟨0x401447,0x401dba,[]⟩,⟨0x400140,0x400157,[0x401453]⟩,
    ⟨0x4067f0,0x40681e,[0x40194a]⟩,⟨0x4067f0,0x40681e,[0x401bed]⟩,⟨0x4067f0,0x40681e,[0x401c08]⟩]
  regs := [.r12]

private def di : Row where
  anchors := [Span.at 0x40193f,Span.at 0x401be2,Span.at 0x401bf8,Span.at 0x402d28]
  live := [⟨0x401942,0x40194a,[]⟩,⟨0x401bea,0x401bed,[]⟩,
    ⟨0x401c00,0x401c08,[]⟩,⟨0x402d30,0x402d35,[]⟩] ++ callers.map (fun c => Span.at 0x4067f0 [c])
  regs := [.rdi]

private def ax : Row where
  anchors := callers.map (fun c => Span.at 0x4067f0 [c])
  live := callers.map (fun c => ⟨0x4067f3,0x40681c,[c]⟩)
  regs := [.rax]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem keyClosed : key.closed = true := by kept_closed key
private theorem diClosed : di.closed = true := by decide +kernel
private theorem axClosed : ax.closed = true := by decide +kernel

private theorem keyPointer {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x40193f) : s.regValue .r12 = 0x447ac8 := by
  have pos : ∃ p ∈ key.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x401447,0x401dba,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,_,_,i,cut,prior,dec,active,anch,regs,_⟩ :=
    Row.holds_of_regs _ keyClosed (by simp [key]) rfl (by simp [key]) inv
      (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) pos
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x40143f := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have written := (F4011a0P00.row40143f.step prior.endpoint.refined.machine active ip (anchor_step inv cut dec)).1.writes
    change e.after.regValue .r12 = e.before.regValue .rsp + 0xf8 at written
    rw [fixedRsp (Pid1FdSources.parts_of_src (src_at src cut)) active (congrArg BitVec.toNat ip)
      (value := 0x4479d0) (by decide +kernel)] at written
    exact (regs .r12 (by decide)).trans written
  · cases bad

/-- Each copy begins at or above the saved public key, above the descriptor. -/
private theorem destination {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4067f0) {c : Nat} (m : c ∈ callers)
    (chain : [c] <+: callSites h) : 0x447ac8 ≤ (s.regValue .rdi).toNat := by
  have pos : ∃ p ∈ di.live, onSpan h (ThreadContext.capture s) p :=
    ⟨Span.at 0x4067f0 [c],List.mem_append_right _ (List.mem_map.mpr ⟨c,m,rfl⟩),
      by change 0x4067f0 ≤ s.RIP.toNat; rw [pc]; decide,by change s.RIP.toNat ≤ 0x4067f0; rw [pc]; decide,chain⟩
  obtain ⟨g,e,_,_,i,cut,prior,dec,active,anch,regs,_⟩ :=
    Row.holds_of_regs _ diClosed (by simp [di]) rfl (by simp [di]) inv
      (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) pos
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · have kept : s.regValue .rdi = e.after.regValue .rdi := regs .rdi (by decide)
    rw [kept]
    have step := anchor_step inv cut dec
    have before := Pid1FdSources.parts_of_src (src_at src cut)
    simp only [di,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · have ip : e.before.RIP = 0x40193f := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
      have store : e.after.regValue .rdi = e.before.regValue .r12 :=
        (F4011a0P02.row40193f.step prior.endpoint.refined.machine active ip step).1.writes
      rw [store,keyPointer prior (src_at src cut) active ip]; decide
    · have ip : e.before.RIP = 0x401be2 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
      have wr : e.after.regValue .rdi = e.before.regValue .rsp + 0x200 :=
        (F4011a0P02.row401be2.step prior.endpoint.refined.machine active ip step).1.writes
      rw [wr,fixedRsp before active (congrArg BitVec.toNat ip) (value := 0x4479d0) (by decide +kernel)]
      decide
    · have ip : e.before.RIP = 0x401bf8 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
      have wr : e.after.regValue .rdi = e.before.regValue .rsp + 0x160 :=
        (F4011a0P02.row401bf8.step prior.endpoint.refined.machine active ip step).1.writes
      rw [wr,fixedRsp before active (congrArg BitVec.toNat ip) (value := 0x4479d0) (by decide +kernel)]
      decide
    · have ip : e.before.RIP = 0x402d28 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
      have wr : e.after.regValue .rdi = e.before.regValue .rsp + 0xf8 :=
        (F4011a0P06.row402d28.step prior.endpoint.refined.machine active ip step).1.writes
      rw [wr,fixedRsp before active (congrArg BitVec.toNat ip) (value := 0x4479d0) (by decide +kernel)]
      decide
  · cases bad

/-- The four memcpy calls before the encoder start write at or above the saved public key
through every iteration of the byte and word copies. -/
theorem rep_lower {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat ∈ [0x406807,0x406813,0x40681c])
    {c : Nat} (m : c ∈ callers) (chain : [c] <+: callSites h) : 0x447ac8 ≤ (s.regValue .rdi).toNat := by
  have pcs : s.RIP.toNat = 0x406807 ∨ s.RIP.toNat = 0x406813 ∨ s.RIP.toNat = 0x40681c := by simpa using pc
  have pos : ∃ p ∈ ax.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4067f3,0x40681c,[c]⟩,List.mem_map.mpr ⟨c,m,rfl⟩,by change 0x4067f3 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x40681c; omega,chain⟩
  obtain ⟨g,e,_,_,i,cut,prior,dec,active,anch,regs,_⟩ :=
    Row.holds_of_regs _ axClosed (by simp [ax]) rfl (by simp [ax]) inv
      (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) pos
  rcases anch with ⟨_,p,mem,lo,hi,caller⟩ | ⟨_,bad,_⟩
  · obtain ⟨d,member,rfl⟩ := List.mem_map.mp mem
    have ip : e.before.RIP = 0x4067f0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have wr : e.after.regValue .rax = e.before.regValue .rdi :=
      (F4067f0.row4067f0.step prior.endpoint.refined.machine active ip (anchor_step inv cut dec)).1.writes
    have kept : s.regValue .rax = e.after.regValue .rax := regs .rax (by decide)
    have inC : (ThreadContext.capture s).RIP.toNat ∈ LibStores.copyPCs := by
      change s.RIP.toNat ∈ LibStores.copyPCs
      rcases pcs with h | h | h <;> rw [h] <;> decide
    have walk := LibStores.copy_invS inv src _ (Control.activeContext on.1 on.2) inC
    change (s.regValue .rax).toNat ≤ (s.regValue .rdi).toNat at walk
    rw [kept,wr] at walk
    exact Nat.le_trans (destination prior (src_at src cut) active ip member caller) walk
  · cases bad

end ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmCopies

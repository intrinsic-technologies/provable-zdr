import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssueBase
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxParts
import ProvableZdr.Gate.Census.Rows.F400560
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4005f0
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4011a0P06

/-! # Fixed caller buffers

The single-anchor rows keep the register written by the caller's LEA or MOV through
each retry and its actual wrapper. The frame at the anchor determines its address. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept SessionRbxParts

private theorem assigned {h s w pc anchor live reg value} (inv : Invariant installed h s w)
    (src : CryptoParts h s) (sel : Control.selected s) (ip : s.RIP.toNat = pc)
    (closed : (regRow anchor live [reg]).closed = true)
    (inside : ∃ p ∈ live, p.chain = [] ∧ p.lo ≤ pc ∧ pc ≤ p.hi)
    (write : ∀ {h t v i u es}, Invariant installed h t v → CryptoParts h t → Control.selected t →
      t.RIP.toNat = anchor → Engine.step P t (.run i) = .next u es → u.regValue reg = value) :
    s.regValue reg = value := by
  obtain ⟨⟨lo,hi,k⟩,member,rfl,fit⟩ := inside
  obtain ⟨_,_,_,_,_,cut,prior,active,atPC,run,kept⟩ :=
    regAnchor inv src sel closed ⟨_, member, onPlain ip fit⟩
  exact (kept reg List.mem_cons_self).trans (write prior (CryptoHistory.earlier src cut) active atPC run)

private theorem pipesSession {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : 0x402bdf ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4030d6) :
    s.regValue .rbx = 0x44e040 :=
  (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxParts
    ProvableZdr.Gate.Proof.KfSigkill.SessionRbxParts.rbx_live) inv src.current src.past sel
    ⟨⟨0x402bdf,0x4030d6,[]⟩, by decide +kernel, onPlain rfl ip⟩

private def heartbeatLive : List Span :=
  [⟨0x40059a, 0x4005b4, []⟩,
   ⟨0x4000c0, 0x4000d0, [0x4005ab]⟩]

theorem heartbeat {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x4005ab) : s.regValue .r14 = 0x44bf87 := by
  apply assigned (anchor := 0x400595) (live := heartbeatLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x40059a, 0x4005b4, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F400560.row400595.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .r14 = t.regValue .rsp + 0x7 at written
  rw [written, fixedRsp before.current active atPC (value := 0x44bf80) (by decide +kernel)]
  rfl

private def markerEofLive : List Span :=
  [⟨0x400a37, 0x400a54, []⟩,
   ⟨0x4000c0, 0x4000d0, [0x400a4b]⟩]

theorem markerEof {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x400a4b) : s.regValue .rbx = 0x44bfa8 := by
  apply assigned (anchor := 0x400a32) (live := markerEofLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x400a37, 0x400a54, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F400980P0.row400a32.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .rbx = t.regValue .rsp + 0x8 at written
  rw [written, fixedRsp before.current active atPC (value := 0x44bfa0) (by decide +kernel)]
  rfl

private def statusLive : List Span :=
  [⟨0x4038cc, 0x4038e0, []⟩,
   ⟨0x4000c0, 0x4000d0, [0x4038d7]⟩]

theorem status {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x4038d7) : s.regValue .r13 = 0x447bb0 := by
  apply assigned (anchor := 0x4038c4) (live := statusLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x4038cc, 0x4038e0, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4011a0P10.row4038c4.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .r13 = t.regValue .rsp + 0x1e0 at written
  rw [written, fixedRsp before.current active atPC (value := 0x4479d0) (by decide +kernel)]
  rfl

private def discardLive : List Span :=
  [⟨0x403942, 0x40398b, []⟩,
   ⟨0x4000c0, 0x4000d0, [0x403954]⟩]

theorem discard {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x403954) : s.regValue .r13 = 0x447bb0 := by
  apply assigned (anchor := 0x40393a) (live := discardLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x403942, 0x40398b, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4011a0P10.row40393a.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .r13 = t.regValue .rsp + 0x1e0 at written
  rw [written, fixedRsp before.current active atPC (value := 0x4479d0) (by decide +kernel)]
  rfl

private def sleepRemainderLive : List Span :=
  [⟨0x4008f0, 0x40090e, []⟩,
   ⟨0x400920, 0x400970, []⟩,
   ⟨0x4003d0, 0x4003e8, [0x400900]⟩,
   ⟨0x400330, 0x40034b, [0x400951]⟩]

theorem sleepRemainder {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x400951) : s.regValue .r14 = 0x44dfc8 := by
  apply assigned (anchor := 0x4008eb) (live := sleepRemainderLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x400920, 0x400970, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4005f0.row4008eb.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .r14 = t.regValue .rsp + 0x18 at written
  rw [written, fixedRsp before.current active atPC (value := 0x44dfb0) (by decide +kernel)]
  rfl

private def ioctlRequestLive : List Span :=
  [⟨0x402ef4, 0x402efc, []⟩]

theorem ioctlRequest {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x402efc) : s.regValue .rsi = 0x447a50 := by
  apply assigned (anchor := 0x402eec) (live := ioctlRequestLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x402ef4, 0x402efc, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4011a0P07.row402eec.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .rsi = t.regValue .rsp + 0x80 at written
  rw [written, fixedRsp before.current active atPC (value := 0x4479d0) (by decide +kernel)]
  rfl

private def pipeFirstBaseLive : List Span :=
  [⟨0x402bee, 0x402c13, []⟩,
   ⟨0x4066d0, 0x406714, [0x402bfc]⟩]

private theorem pipeFirstBase {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x402c13) : s.regValue .r14 = 0x451080 := by
  apply assigned (anchor := 0x402be7) (live := pipeFirstBaseLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x402bee, 0x402c13, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4011a0P06.row402be7.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .r14 = t.regValue .rbx + 0x3040 at written
  rw [written, pipesSession prior before active (by rw [atPC]; decide)]
  rfl

private def pipeThirdBaseLive : List Span :=
  [⟨0x402c13, 0x402c3c, []⟩,
   ⟨0x400100, 0x400117, [0x402c16]⟩,
   ⟨0x400100, 0x400117, [0x402c2e]⟩]

private theorem pipeThirdBase {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x402c3c) : s.regValue .r15 = 0x451090 := by
  apply assigned (anchor := 0x402c0c) (live := pipeThirdBaseLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x402c13, 0x402c3c, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4011a0P06.row402c0c.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .r15 = t.regValue .rbx + 0x3050 at written
  rw [written, pipesSession prior before active (by rw [atPC]; decide)]
  rfl

private def pipeFirstLive : List Span :=
  [⟨0x402c16, 0x402c16, []⟩]

theorem pipeFirst {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x402c16) : s.regValue .rdi = 0x451080 := by
  apply assigned (anchor := 0x402c13) (live := pipeFirstLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x402c16, 0x402c16, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4011a0P06.row402c13.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .rdi = t.regValue .r14 at written
  rw [written, pipeFirstBase prior before active atPC]

private def pipeSecondLive : List Span :=
  [⟨0x402c2e, 0x402c2e, []⟩]

theorem pipeSecond {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x402c2e) : s.regValue .rdi = 0x451088 := by
  apply assigned (anchor := 0x402c27) (live := pipeSecondLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x402c2e, 0x402c2e, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4011a0P06.row402c27.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .rdi = t.regValue .rbx + 0x3048 at written
  rw [written, pipesSession prior before active (by rw [atPC]; decide)]
  rfl

private def pipeThirdLive : List Span :=
  [⟨0x402c3f, 0x402c3f, []⟩]

theorem pipeThird {h s w} (inv : Invariant installed h s w) (src : CryptoParts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x402c3f) : s.regValue .rdi = 0x451090 := by
  apply assigned (anchor := 0x402c3c) (live := pipeThirdLive) inv src sel ip (by decide +kernel)
    ⟨⟨0x402c3f, 0x402c3f, []⟩, by decide, rfl, by decide⟩
  intro h t v i u es prior before active atPC run
  have written := (F4011a0P06.row402c3c.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPC) run).1.writes
  change u.regValue .rdi = t.regValue .r15 at written
  rw [written, pipeThirdBase prior before active atPC]

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.Issue

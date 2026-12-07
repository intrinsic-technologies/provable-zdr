import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmConfigStore
import ProvableZdr.Gate.Census.Prov.ConfigArgument

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources Sub.Pid1OpenSites
open KfSigkill.ConfigFd.Issue

private def configRsi : Row where
  anchors := [Span.at 0x4011ba]
  live := [Span.at 0x4011c0,Span.at 0x4013fd]
  regs := [.rsi]

private def ioctlRdi : Row where
  anchors := [Span.at 0x402ef4]
  live := [Span.at 0x402efc,⟨0x4000e0,0x4000f6,[]⟩]
  regs := [.rdi]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem configRsiClosed : configRsi.closed = true := by kept_closed configRsi
private theorem ioctlRdiClosed : ioctlRdi.closed = true := by kept_closed ioctlRdi

/-- The shared dispatcher retains the CONFIG argument on the ATTEST branch. -/
theorem config_pointer_at_attest {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4013fd) : s.regValue .rsi = 0x44e008 := by
  have live : ∃ p ∈ configRsi.live, onSpan h (ThreadContext.capture s) p :=
    ⟨Span.at 0x4013fd,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,_,_,i,cut,prior,dec,active,anch,regs,_⟩ :=
    Row.holds_of_regs _ configRsiClosed (by simp [configRsi]) rfl (by simp [configRsi]) inv
      (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) live
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = 0x4011ba := Nat.le_antisymm hi lo
    have old := src_at src cut
    have before : e.before.regValue .rsi = 0x44e008 :=
      (privconst% ProvableZdr.Gate.Census.Prov.ConfigArgument ProvableZdr.Gate.Proof.Census.Prov.visibleArgument)
        prior old.extra.transfers old.prefixMachine (Control.activeContext active.1 active.2)
        (by change e.before.RIP.toNat ∈ ConfigArgument.tracked; rw [ip]; decide +kernel)
    have kept : s.regValue .rsi = e.after.regValue .rsi := regs .rsi (by decide)
    exact kept.trans ((regSpec_of_regsAt (pc := 0x4011ba) (assigned := []) (by decide +kernel) prior
      active ip (KfSigkill.SessionRbxParts.anchor_step inv cut dec) .rsi (by decide)).trans before)
  · cases bad

/-- The ATTEST prologue saves the descriptor from CONFIG[0] into the stack
word read by the eventual ioctl CALL. -/
theorem nsm_spill_at_store (frame : Pid1FdsFrame) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x401400) (step : Engine.step P s (.run i) = .next u es) :
    memLoad u.external 0x447a98 64 = 0 := by
  obtain ⟨g,e,_,_,_,_,prior,old,_,active,ip,run,ctx,_,_⟩ :=
    prev_instruction (q := 0x4013fd) inv src on pc (by decide +kernel) (by decide) (by decide) (by decide)
  have pointer := config_pointer_at_attest prior old active ip
  have word := NsmHeartbeat.nsm_config_at_attest frame prior old active ip
  have loaded : e.after.regValue .rax = memLoad e.before.external (e.before.regValue .rsi) 64 :=
    by
      have wr := (F4011a0P00.row4013fd.step prior.endpoint.refined.machine active ip run).1.writes
      change e.after.regValue .rax = memLoad e.before.external (e.before.regValue .rsi + 0) 64 at wr
      simpa using wr
  have same : s.regValue .rax = e.after.regValue .rax := congrArg (fun c : ThreadContext => c.get .rax) ctx
  have sp := fixedRsp (Pid1FdSources.parts_of_src src) on (congrArg BitVec.toNat pc)
    (value := 0x4479d0) (by decide +kernel)
  have stored : memLoad u.external (s.regValue .rsp + 0xc8) 64 = s.regValue .rax :=
    (F4011a0P00.row401400.step inv.endpoint.refined.machine on pc step).1.writes
  rw [sp] at stored
  rw [pointer,word] at loaded
  exact stored.trans (same.trans loaded)

/-- The wrapper's RDI still has the word loaded by its sole direct caller. -/
theorem nsm_fd_at_issue_of_spill
    (spill : ∀ {g t v}, Invariant installed g t v → SourceFacts g t → Control.selected t →
      t.RIP = 0x402ef4 → memLoad t.external 0x447a98 64 = 0)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000f6) : s.regValue .rdi = 0 := by
  have live : ∃ p ∈ ioctlRdi.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4000e0,0x4000f6,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,_,_,i,cut,prior,dec,active,anch,regs,_⟩ :=
    Row.holds_of_regs _ ioctlRdiClosed (by simp [ioctlRdi]) rfl (by simp [ioctlRdi]) inv
      (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) live
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x402ef4 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have old := src_at src cut
    have word := spill prior old active ip
    have sp := fixedRsp (Pid1FdSources.parts_of_src old) active (congrArg BitVec.toNat ip)
      (value := 0x4479d0) (by decide +kernel)
    have loaded : e.after.regValue .rdi = memLoad e.before.external (e.before.regValue .rsp + 0xc8) 64 :=
      (F4011a0P07.row402ef4.step prior.endpoint.refined.machine active ip
        (KfSigkill.SessionRbxParts.anchor_step inv cut dec)).1.writes
    rw [sp] at loaded
    have kept : s.regValue .rdi = e.after.regValue .rdi := regs .rdi (by decide)
    exact kept.trans (loaded.trans word)
  · cases bad

end ProvableZdr.Gate.Proof.Sub.Pid1Table

import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActiveClose

/-! # The truncate wrapper closes the descriptor returned by its current open -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def EarlierLow (h : List Edge) : Prop :=
  ∀ {pre e rest v}, h = pre ++ e :: rest → Invariant installed pre e.before v → SourceFacts pre e.before →
    Activated pre → (pid1FdLedger pre 0).isSome = true ∧ (pid1FdLedger pre 1).isSome = true

theorem EarlierLow.prefix {h g e rest} (low : EarlierLow h) (cut : h = g ++ e :: rest) : EarlierLow g := by
  intro pre x tail v sp
  exact low (rest := tail ++ e :: rest) (by simp [cut,sp])

private theorem truncate_return_bound_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4003e8)
    (act : Activated h) (earlier : EarlierLow h) : 2 ≤ ((s.regValue .rax).setWidth 32).toNat := by
  obtain ⟨g,x,rest,entry,v,_,cut,prior,quiet,old,_,_,cap,row,back,_,_,_,_,_,_,effect⟩ :=
    return_effect_since_of_agreement agree inv src on (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)
  have start : Activated g := by
    obtain ⟨y,mem,⟨i,dy⟩,sel,ip⟩ := act
    rw [cut,List.mem_append] at mem
    rcases mem with before | later
    · exact ⟨y,before,⟨i,dy⟩,sel,ip⟩
    · exact (quiet y later ⟨i,dy,sel⟩).elim
  obtain ⟨zero,one⟩ := earlier cut prior old start
  rw [pc] at back
  change _ + 2 = 0x4003e8 at back
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003e6 := by omega
  rw [ip] at row
  have allocated := effect.opened (row_number row (m := 2) (by decide +kernel))
  have value : s.regValue .rax = v := (congrArg (fun ctx : ThreadContext => ctx.get .rax) cap).trans (complete_rax ..)
  rw [value]
  rcases allocated with ⟨_,negative,_⟩ | ⟨fd,f,value,free,_,held,_⟩
  · by_cases first : v.setWidth 32 = 0
    · rw [first] at negative; contradiction
    by_cases second : v.setWidth 32 = 1
    · rw [second] at negative; contradiction
    have neq0 : (v.setWidth 32).toNat ≠ 0 := fun eq => first (BitVec.eq_of_toNat_eq eq)
    have neq1 : (v.setWidth 32).toNat ≠ 1 := fun eq => second (BitVec.eq_of_toNat_eq eq)
    omega
  · obtain ⟨_,_,_,_,_,_,_,_,high⟩ := src.machine.fds.1
    have small : fd < 8 := Nat.lt_of_not_ge fun ge => by
      rw [ledgerNone_of_descriptor (agree inv src) (high fd ge)] at held; cases held
    have low : 2 ≤ fd := by
      by_cases z : fd = 0
      · rw [z] at free; simp [free] at zero
      by_cases o : fd = 1
      · rw [o] at free; simp [free] at one
      omega
    rw [value]
    change 2 ≤ (fd % 2^64) % 2^32
    omega

private def afterReturn : Row where
  anchors := [Span.at 0x4003e8]
  live := [⟨0x4008ce,0x4008d3,[]⟩,⟨0x400905,0x400908,[]⟩]
  regs := [.rax]

private def afterMove : Row where
  anchors := [Span.at 0x4008d3]
  live := [Span.at 0x4008d6,⟨0x400220,0x400232,[0x4008d6]⟩]
  regs := [.rdi]

private theorem return_closed : afterReturn.closed = true := by kept_closed afterReturn
private theorem move_closed : afterMove.closed = true := by kept_closed afterMove

theorem truncate_close_bound_of_agreement (agree : SourceAgreement) {h s w ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (act : Activated h) (earlier : EarlierLow h) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x400232) (chain : [0x4008d6] <+: callSites h) : 2 ≤ ((ctx.get .rdi).setWidth 32).toNat := by
  obtain ⟨pre,e,_,_,_,cut,prior,old,active,on,move,step,regs⟩ :=
    activated_regs_at move_closed rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) (by decide) inv src act here
      ⟨⟨0x400220,0x400232,[0x4008d6]⟩,by decide,by change 0x400220 ≤ ctx.RIP.toNat; omega,
        Nat.le_of_eq pc,chain⟩
  have hand : e.after.regValue .rdi = e.before.regValue .rax :=
    (F4005f0.row4008d3.step prior.endpoint.refined.machine on (BitVec.eq_of_toNat_eq move) step).1.writes
  obtain ⟨g,x,_,_,_,sp,prev,sx,actx,sel,ret,run,rax⟩ :=
    activated_regs_at return_closed rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) (by decide) prior old active (here_capture on)
      ⟨⟨0x4008ce,0x4008d3,[]⟩,by decide,by change 0x4008ce ≤ e.before.RIP.toNat; omega,
        Nat.le_of_eq move,List.nil_prefix⟩
  have same : e.before.regValue .rax = x.after.regValue .rax := rax .rax (by decide)
  rw [regs .rdi (by decide),hand,same,reg_kept (pc := 0x4003e8) (reg := .rax) (by decide +kernel) prev sel ret run]
  exact truncate_return_bound_of_agreement agree prev sx sel (BitVec.eq_of_toNat_eq ret) actx (EarlierLow.prefix (EarlierLow.prefix earlier cut) sp)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources

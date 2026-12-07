import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillFork
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepPipes

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Sub.Pid1FdSources Census

set_option maxRecDepth 16384

/-- The whole user context at a unique fall-through, across possible parked intervals. -/
theorem previous {p q : Nat} (incoming : incomingOnly p [q] = true)
    (ordinary : Coverage.syscallRows.all (fun r => r.1 + 2 != p) = true)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = p) :
    ∃ pre, ∃ x : Edge, ∃ v j, Invariant installed pre x.before v ∧ SourceFacts pre x.before ∧
      Control.selected x.before ∧ x.before.RIP.toNat = q ∧
      Engine.step P x.before (.run j) = .next x.after x.events ∧
      ThreadContext.capture x.after = ThreadContext.capture s := by
  obtain ⟨pre,x,post,j,v,_,before,facts,_,on,from_,step,shown,_⟩ :=
    own_back inv src sel (ip ▸ incoming) (ip ▸ ordinary)
  have after := Sub.MTruncate.own_selected before on step shown
  exact ⟨pre,x,v,j,before,facts,on,List.mem_singleton.mp from_,step,
    Option.some.inj ((Control.activeContext after.1 after.2).symm.trans shown)⟩

private theorem test_flags {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x4037ad) :
    (StatusFlags.ofRFLAGS s.RFLAGS).SF = (s.regValue .rax).msb ∧
    (StatusFlags.ofRFLAGS s.RFLAGS).ZF = (s.regValue .rax == 0) := by
  obtain ⟨_,x,_,_,prior,_,on,from_,run,cap⟩ :=
    previous (q := 0x4037aa) (by decide +kernel) (by decide) inv src sel ip
  have held := (F4011a0P09.row4037aa.step prior.endpoint.refined.machine on (BitVec.eq_of_toNat_eq from_) run).1
  obtain ⟨sf,zf,_⟩ := Launch.testFlags_self_s_z_o held.flags
  have ra : x.after.regValue .rax = x.before.regValue .rax :=
    held.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  have flags : x.after.RFLAGS = s.RFLAGS := congrArg ThreadContext.RFLAGS cap
  have reg : x.after.regValue .rax = s.regValue .rax := congrArg (fun ctx : ThreadContext => ctx.get .rax) cap
  rw [← flags, ← reg, ra]
  exact ⟨sf,zf⟩

private theorem nonnegative {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x4037b3) :
    (s.regValue .rax).msb = false ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = (s.regValue .rax == 0) := by
  obtain ⟨_,x,_,_,prior,facts,on,from_,run,cap⟩ :=
    previous (q := 0x4037ad) (by decide +kernel) (by decide) inv src sel ip
  obtain ⟨sf,zf⟩ := test_flags prior facts on from_
  obtain ⟨_,gpr,flags,dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x4037ad) (T := 0x403a61)
    (F := 0x4037b3) (cc := 8) (d := 0x2ae) prior.endpoint.refined.machine on (BitVec.eq_of_toNat_eq from_)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) run
  have landed : x.after.RIP.toNat = 0x4037b3 := (congrArg (fun ctx : ThreadContext => ctx.RIP.toNat) cap).trans ip
  have untaken : (StatusFlags.ofRFLAGS x.before.RFLAGS).SF = false := by
    cases f : (StatusFlags.ofRFLAGS x.before.RFLAGS).SF
    · rfl
    · have cond : condHolds 8 (StatusFlags.ofRFLAGS x.before.RFLAGS) = true := f
      simp only [cond, ↓reduceIte] at dest
      rw [dest] at landed
      contradiction
  have reg : x.after.regValue .rax = s.regValue .rax := congrArg (fun ctx : ThreadContext => ctx.get .rax) cap
  have fl : x.after.RFLAGS = s.RFLAGS := congrArg ThreadContext.RFLAGS cap
  rw [← reg, Sub.MTruncate.reg_of_gpr gpr, ← fl, flags]
  exact ⟨sf.symm.trans untaken,zf⟩

/-- The sign and zero branches on the measured fork result both fell through. -/
theorem fork_move_positive {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x4037b9) : 0 < (s.regValue .rax).toInt := by
  obtain ⟨_,x,_,_,prior,facts,on,from_,run,cap⟩ :=
    previous (q := 0x4037b3) (by decide +kernel) (by decide) inv src sel ip
  obtain ⟨sign,zf⟩ := nonnegative prior facts on from_
  obtain ⟨_,gpr,_,dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x4037b3) (T := 0x404444)
    (F := 0x4037b9) (cc := 4) (d := 0xc8b) prior.endpoint.refined.machine on (BitVec.eq_of_toNat_eq from_)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) run
  have landed : x.after.RIP.toNat = 0x4037b9 := (congrArg (fun ctx : ThreadContext => ctx.RIP.toNat) cap).trans ip
  have nz : x.before.regValue .rax ≠ 0 := by
    intro zero
    have cond : condHolds 4 (StatusFlags.ofRFLAGS x.before.RFLAGS) = true := zf.trans (by rw [zero]; rfl)
    simp only [cond, ↓reduceIte] at dest
    rw [dest] at landed
    contradiction
  have reg : x.after.regValue .rax = s.regValue .rax := congrArg (fun ctx : ThreadContext => ctx.get .rax) cap
  rw [← reg, Sub.MTruncate.reg_of_gpr gpr]
  have pos := BitVec.toInt_nonneg_of_msb_false sign
  have ne : (x.before.regValue .rax).toInt ≠ 0 := fun eq =>
    nz (BitVec.toInt_inj.mp (eq : (x.before.regValue .rax).toInt = (0 : BitVec 64).toInt))
  omega

end ProvableZdr.Gate.Proof.QuietRest.ParentKill

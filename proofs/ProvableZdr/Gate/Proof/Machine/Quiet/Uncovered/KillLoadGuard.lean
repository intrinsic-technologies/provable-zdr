import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillCollect
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillForkBranch
import ProvableZdr.Gate.Proof.Sub.Kept.SessionErrCore
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.RequestPointer

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources

inductive SlotLane where
  | request | cleanup | failure

namespace SlotLane

def load : SlotLane → Nat | .request => 0x40040e | .cleanup => 0x400614 | .failure => 0x40398d
def test : SlotLane → Nat | .request => 0x400412 | .cleanup => 0x40061b | .failure => 0x403994
def branch : SlotLane → Nat | .request => 0x400415 | .cleanup => 0x40061e | .failure => 0x403997
def move : SlotLane → Nat | .request => 0x400417 | .cleanup => 0x400620 | .failure => 0x403999
def skipPC : SlotLane → Nat | .request => 0x40045d | .cleanup => 0x400648 | .failure => 0x4039c7
def disp : SlotLane → BitVec 8 | .request => 0x46 | .cleanup => 0x28 | .failure => 0x2e
def reg : SlotLane → X86.Syntax.Reg | .request => .r14 | .cleanup => .rbx | .failure => .r15

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem tested (l : SlotLane) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP.toNat = l.test) (run : Engine.step P s (.run i) = .next u es) :
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue l.reg == 0) := by
  cases l with
  | request => exact (Launch.testFlags_self_s_z_o (F400400.row400412.step inv.endpoint.refined.machine sel
      (BitVec.eq_of_toNat_eq pc) run).1.flags).2.1
  | cleanup => exact (Launch.testFlags_self_s_z_o (F4005f0.row40061b.step inv.endpoint.refined.machine sel
      (BitVec.eq_of_toNat_eq pc) run).1.flags).2.1
  | failure => exact (Launch.testFlags_self_s_z_o (F4011a0P10.row403994.step inv.endpoint.refined.machine sel
      (BitVec.eq_of_toNat_eq pc) run).1.flags).2.1

/-- Each slot-based kill move falls through a JE after testing the register loaded from the slot. -/
theorem nonzero (l : SlotLane) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = l.move) : s.regValue l.reg ≠ 0 := by
  obtain ⟨_,x,_,_,atJ,facts,on,atBranch,ran,same⟩ := previous (q := l.branch)
    (by cases l <;> decide +kernel) (by cases l <;> decide) inv src sel pc
  obtain ⟨_,y,_,_,atTest,_,active,atT,run,cap⟩ := previous (q := l.test)
    (by cases l <;> decide +kernel) (by cases l <;> decide) atJ facts on atBranch
  have flags := l.tested atTest active atT run
  have kept := reg_kept (reg := l.reg) (by cases l <;> decide +kernel) atTest active atT run
  obtain ⟨_,gpr,_,dst⟩ := Sub.MTruncate.jcc8_exec (p := l.branch) (T := l.skipPC)
    (F := l.move) (cc := 4) (d := l.disp) atJ.endpoint.refined.machine on
    (BitVec.eq_of_toNat_eq (atBranch.trans (by cases l <;> rfl)))
    (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)
    (by cases l <;> decide +kernel) (by cases l <;> decide) (by cases l <;> decide) ran
  have argX : x.after.regValue l.reg = s.regValue l.reg := congrArg (fun ctx : ThreadContext => ctx.get l.reg) same
  have argY : y.after.regValue l.reg = x.before.regValue l.reg := congrArg (fun ctx : ThreadContext => ctx.get l.reg) cap
  have fl : y.after.RFLAGS = x.before.RFLAGS := congrArg ThreadContext.RFLAGS cap
  have addr : x.after.RIP.toNat = l.move := (congrArg (fun ctx : ThreadContext => ctx.RIP.toNat) same).trans pc
  rw [← argX, Sub.MTruncate.reg_of_gpr gpr, ← argY, kept]
  intro zero
  rw [fl,zero] at flags
  have takes : condHolds 4 (StatusFlags.ofRFLAGS x.before.RFLAGS) = true := flags
  rw [takes] at dst
  simp only [↓reduceIte] at dst
  rw [dst] at addr
  exact (show (BitVec.ofNat 64 l.skipPC).toNat ≠ l.move by cases l <;> decide) addr

private def loadRow (l : SlotLane) : Row where
  anchors := [Span.at l.load]
  live := [⟨l.test,l.move,[]⟩]
  regs := [l.reg]

private theorem loadClosed (l : SlotLane) : l.loadRow.closed = true := by cases l <;> kept_closed loadRow

private theorem loads (l : SlotLane) {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = l.load) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue l.reg = memLoad s.external 0x451098 64 := by
  cases l with
  | request =>
    have ip : s.RIP = 0x40040e := BitVec.eq_of_toNat_eq pc
    have eq : u.regValue .r14 = memLoad s.external (s.regValue .rdi + 0x18) 64 :=
      (F400400.row40040e.step inv.endpoint.refined.machine sel ip run).1.writes
    rw [Sub.ChildReadEnds.RequestPointer.request_at_load inv src sel ip] at eq
    exact eq
  | cleanup => exact (F4005f0.row400614.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) run).1.writes
  | failure =>
    have eq : u.regValue .r15 = memLoad s.external (s.regValue .rbx + 0x3058) 64 :=
      (F4011a0P10.row40398d.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) run).1.writes
    have base : s.regValue .rbx = 0x44e040 := Session.rbx_err_src inv src (here_capture sel)
      ⟨⟨0x40398d,0x4039a1,[]⟩,by decide, Nat.le_of_eq pc.symm,
        by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
    rw [base] at eq
    exact eq

/-- The actual predecessor load, its register value, and the absence of intervening PID-1 syscalls. -/
theorem load_source (l : SlotLane) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = l.move) :
    ∃ pre e post v i, h = pre ++ e :: post ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.decision = .run i ∧ e.before.RIP.toNat = l.load ∧
      s.regValue l.reg = memLoad e.before.external 0x451098 64 ∧
      ∀ y ∈ post, ∀ c, y.call = some c → c.tid ≠ pid1 := by
  obtain ⟨pre,e,v,post,i,split,prior,dec,sel,anchor,regs,_,stays,_⟩ := l.loadRow.holds_regs_src
    (loadClosed l) (by simp [loadRow]) rfl (by simp [loadRow]) inv src _ (here_capture on)
    ⟨⟨l.test,l.move,[]⟩,by simp [loadRow],by change l.test ≤ s.RIP.toNat; rw [pc]; cases l <;> decide,
      Nat.le_of_eq pc,List.nil_prefix⟩
  have ip : e.before.RIP.toNat = l.load := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,empty,_⟩
    · cases List.mem_singleton.mp mem; exact Nat.le_antisymm hi lo
    · cases empty
  have word := l.loads prior (src_at src split) sel ip (dec ▸ step_at inv split)
  refine ⟨pre,e,post,v,i,split,prior,sel,dec,ip,(regs _ (by simp [loadRow])).trans word,?_⟩
  intro y mem c call who
  exact List.not_mem_nil (calls_on_spans (allowed := []) src split stays
    (by cases l <;> decide +kernel) y mem c call who)

end SlotLane
end ProvableZdr.Gate.Proof.QuietRest.ParentKill

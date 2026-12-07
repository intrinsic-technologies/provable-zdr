import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderStoreRows
import ProvableZdr.Gate.Proof.Pid1Prov.PointerCaller
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax CallSetup Census Census.Prov Sub.Kept AttestEnc
open X86 X86.Helpers X86.UserProcess X86Proofs
namespace HeaderArm

def Inputs : Prop := ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
  (s.RIP = 0x4063c6 ∨ s.RIP = 0x406536) →
  ∃ n : BitVec 64, n.toNat ≤ 0x80 ∧ AttestWord s 0x447a50 0x447bb0 ∧
    AttestWord s 0x447a60 n ∧ s.regValue .rdi = 0x447a50

abbrev CoversPC (r : Row) (pc : Nat) := ∃ p ∈ r.live, p.lo ≤ pc ∧ pc ≤ p.hi ∧ p.chain = []

private theorem atPC {r : Row} {s : KernelState} {h} (cover : CoversPC r s.RIP.toNat) :
    ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p := by
  obtain ⟨p,mem,lo,hi,chain⟩ := cover
  exact ⟨p,mem,lo,hi,chain ▸ List.nil_prefix⟩

private theorem descriptorAt (inputs : Inputs) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (cover : CoversPC descriptor s.RIP.toNat) :
    ∃ n : BitVec 64, n.toNat ≤ 0x80 ∧ AttestWord s 0x447a50 0x447bb0 ∧
      AttestWord s 0x447a60 n ∧ s.regValue .rdi = 0x447a50 := by
  obtain ⟨pre,e,v,rest,j,cut,prior,dec,on,anch,regs,bytes,_,_⟩ :=
    descriptor.holds_src descriptorClosed.1 (by intro a mem; cases mem)
      (fun p mem => by
        have quiet := List.all_eq_true.mp descriptorClosed.2 p mem
        simp only [Bool.and_eq_true] at quiet
        exact PhaseSrc.calls_quiet quiet.1 quiet.2)
      (by intro a mem; cases mem) inv src _ (here_capture sel) (atPC cover)
  have pc : e.before.RIP = 0x4063c6 ∨ e.before.RIP = 0x406536 := by
    rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,mem,_⟩
    · simp only [descriptor,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact .inl (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo))
      · exact .inr (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo))
    · cases mem
  have old := src_prefix src cut
  obtain ⟨n,bound,ptr,cur,di⟩ := inputs prior old on pc
  have range := Sub.Pid1Stack.rsp_in_of_selected old.extra.pid1Frames.2.1 on
  have point : Sub.Pid1Stack.rspIn e.before.RIP.toNat = (0x4479a0,0x4479a0) := by
    rcases pc with h | h <;> rw [h] <;> decide
  rw [point] at range
  have sp : e.before.regValue .rsp = 0x4479a0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm range.2 range.1)
  obtain ⟨_,_,_,_,keep,frame⟩ := gate_call_direct_mem (target := 0x406410)
    prior.endpoint.refined.machine on (by rcases pc with h | h <;> rw [h] <;> decide +kernel)
    (by rcases pc with h | h <;> rw [h] <;> decide +kernel) (PhaseSrc.anchor_step inv cut dec) (by rw [sp]; decide)
  rw [sp] at frame
  have word {a : Nat} {v : BitVec 64} (lo : 0x447a50 ≤ a) (hi : a+8 ≤ 0x447a68)
      (w : AttestWord e.before a v) : AttestWord s a v := by
    intro k hk
    exact (bytes _ ⟨(0x447a50,0x447a68),List.mem_singleton_self _,by dsimp; omega,by dsimp; omega⟩).trans
      ((frame _ (.inr (by change 0x4479a0 ≤ a+k; omega))).trans (w k hk))
  exact ⟨n,bound,word (by decide) (by decide) ptr, word (by decide) (by decide) cur,
    (regs .rdi (by simp [descriptor])).trans ((keep .rdi (by decide)).trans di)⟩

/-- Recover register values produced at a single measured anchor. -/
theorem fromAnchor {r : Row} {pc : Nat} (checked : r.closed = true) (anchors : r.anchors = [Span.at pc])
    (hand : r.byHand = []) (nb : r.bytes = []) (dead : r.dead = []) (ret : r.returns = []) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (cover : CoversPC r s.RIP.toNat) :
    ∃ (pre : List Edge) (e : Edge) (v : Cursor) (i : StepInputs), Invariant installed pre e.before v ∧ SourceFacts pre e.before ∧
      Control.selected e.before ∧ e.before.RIP.toNat = pc ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      ∀ reg ∈ r.regs, s.regValue reg = e.after.regValue reg := by
  obtain ⟨pre,e,v,rest,i,cut,old,dec,on,anch,regs,_⟩ :=
    r.holds_regs_src checked (by intro n mem; simp [hand] at mem) nb (by intro p mem; simp [dead] at mem) inv src _
      (here_capture sel) (atPC cover)
  refine ⟨pre,e,v,i,old,src_prefix src cut,on,?_,PhaseSrc.anchor_step inv cut dec,regs⟩
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,mem,_⟩
  · rw [anchors] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.le_antisymm hi lo
  · simp [ret] at mem

private theorem loadCursor (arm : HeaderArm) (inputs : Inputs) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP.toNat = arm.cursorLoad) (step : Engine.step P s (.run i) = .next u es) :
    (u.regValue arm.indexReg).toNat ≤ 0x80 := by
  have live : CoversPC descriptor arm.cursorLoad := by cases arm <;> decide
  obtain ⟨n,bound,_,cur,di⟩ := descriptorAt inputs inv src sel (pc ▸ live)
  have read : u.regValue arm.indexReg = memLoad s.external (s.regValue .rdi + 16) 64 := by
    cases arm <;> first
      | exact (F406410.row40641a.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
      | exact (F406410.row406430.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
      | exact (F406410.row406461.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
      | exact (F406410.row4064ab.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
      | exact (F406410.row4064d9.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
  rw [di] at read
  exact (read.trans (AttestWord.memLoad_eq inv.endpoint.refined.machine sel cur (by decide) (by decide))) ▸ bound

theorem cursorAt (arm : HeaderArm) (inputs : Inputs) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (live : CoversPC arm.cursorRow s.RIP.toNat) :
    (s.regValue arm.indexReg).toNat ≤ 0x80 := by
  obtain ⟨_,e,_,_,old,sf,on,pc,run,regs⟩ := fromAnchor (closed arm).1 rfl rfl rfl rfl rfl inv src sel live
  rw [regs _ (List.mem_singleton_self _)]
  exact arm.loadCursor inputs old sf on pc run

theorem baseStep (arm : HeaderArm) (inputs : Inputs) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP.toNat = arm.baseLoad)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue arm.baseReg = 0x447bb0 := by
  have live : CoversPC descriptor arm.baseLoad := by cases arm <;> decide
  obtain ⟨_,_,ptr,_,di⟩ := descriptorAt inputs inv src sel (pc ▸ live)
  have read : u.regValue arm.baseReg = memLoad s.external (s.regValue .rdi + 0) 64 := by
    cases arm <;> first
      | exact (F406410.row406491.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
      | exact (F406410.row40644a.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
      | exact (F406410.row40647f.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
      | exact (F406410.row4064c7.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
      | exact (F406410.row4064ed.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
  rw [di] at read
  exact read.trans (AttestWord.memLoad_eq inv.endpoint.refined.machine sel ptr (by decide) (by decide))

end HeaderArm
end ProvableZdr.Gate.Proof.Pid1Prov

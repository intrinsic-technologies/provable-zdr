import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelSocketReturn
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.BootRows
import ProvableZdr.Gate.Census.Rows.F400510
import ProvableZdr.Gate.Census.Rows.F400560
import ProvableZdr.Gate.Census.Rows.F400980P0

/-! The five boot register rows carry the low 32 bits of the socket return
through connect and into the heartbeat. The final two instructions set the
write's descriptor and buffer. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86 X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources

private abbrev OutsideModel (pc : Nat) (reg : X86.Syntax.Reg) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = pc → ((s.regValue reg).setWidth 32).toNat ≠ 2

private theorem kept_copy (r : Row) {q pc lo hi : Nat} {source dest : X86.Syntax.Reg}
    (closed : r.closed = true) (reg : dest ∈ r.regs) (atAnchor : r.anchors = [⟨q,q,[]⟩])
    (live : ⟨lo,hi,[]⟩ ∈ r.live) (lower : lo ≤ pc) (upper : pc ≤ hi)
    (bytes : r.bytes = []) (hand : r.byHand = []) (dead : r.dead = []) (returns : r.returns = [])
    (copy : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = q →
      Engine.step P s (.run i) = .next u es → u.regValue dest = s.regValue source)
    (prior : OutsideModel q source) : OutsideModel pc dest := by
  intro h s w inv src sel ip
  have holds := Row.holds_regs_src r closed (by simp [hand]) bytes (by simp [dead]) inv src
  have on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,live,ip ▸ lower,ip ▸ upper,List.nil_prefix⟩
  obtain ⟨pre,e,v,tail,i,split,inv0,dec,active,anchor,regs,_⟩ := holds _ (here_capture sel) on
  rcases anchor with ⟨_,p,pm,low,high,_⟩ | ⟨p,pm,_⟩
  · rw [atAnchor] at pm
    cases List.mem_singleton.mp pm
    have atQ : e.before.RIP.toNat = q := Nat.le_antisymm high low
    have run := step_at inv split
    rw [dec] at run
    have value : s.regValue dest = e.before.regValue source := (regs dest reg).trans (copy inv0 active atQ run)
    rw [value]
    exact prior inv0 (src.earlier split) active atQ
  · simp [returns] at pm

private theorem connect_rax : OutsideModel 0x40051d .rax :=
  kept_copy bootR4 (q := 0x4001dc) (pc := 0x40051d) (source := .rax) (dest := .rax)
    bootR4_closed (by decide) rfl (lo := 0x40051d) (hi := 0x40051d)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (reg_kept (reg := .rax) (pc := 0x4001dc) (by decide +kernel)) socket_ret_ne_two

private theorem connect_rbx : OutsideModel 0x400552 .rbx :=
  kept_copy bootE1 (q := 0x40051d) (pc := 0x400552) (source := .rax) (dest := .rbx)
    bootE1_closed (by decide) rfl (lo := 0x400520) (hi := 0x400552)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun inv sel ip run => (F400510.row40051d.step inv.endpoint.refined.machine sel
      (BitVec.eq_of_toNat_eq ip) run).1.writes) connect_rax

private theorem connect_rdx : OutsideModel 0x400ab4 .rdx :=
  kept_copy bootE2 (q := 0x400552) (pc := 0x400ab4) (source := .rbx) (dest := .rdx)
    bootE2_closed (by decide) rfl (lo := 0x400aac) (hi := 0x400ab4)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun inv sel ip run => (F400510.row400552.step inv.endpoint.refined.machine sel
      (BitVec.eq_of_toNat_eq ip) run).1.writes) connect_rbx

private theorem heartbeat_rdi : OutsideModel 0x400564 .rdi :=
  kept_copy bootE3 (q := 0x400ab4) (pc := 0x400564) (source := .rdx) (dest := .rdi)
    bootE3_closed (by decide) rfl (lo := 0x400560) (hi := 0x400564)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun inv sel ip run => (F400980P0.row400ab4.step inv.endpoint.refined.machine sel
      (BitVec.eq_of_toNat_eq ip) run).1.writes) connect_rdx

private theorem heartbeat_rbx : OutsideModel 0x400575 .rbx :=
  kept_copy bootE4 (q := 0x400564) (pc := 0x400575) (source := .rdi) (dest := .rbx)
    bootE4_closed (by decide) rfl (lo := 0x400567) (hi := 0x4005c8)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun inv sel ip run => (F400560.row400564.step inv.endpoint.refined.machine sel
      (BitVec.eq_of_toNat_eq ip) run).1.writes) heartbeat_rdi

/-- At the heartbeat CALL, PID 1's first write argument cannot name slot 2. -/
theorem heartbeat_fd {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40057f) : ((s.regValue .rdi).setWidth 32).toNat ≠ 2 := by
  obtain ⟨_,b,_,_,pB,srcB,selB,ipB,runB,ctxB⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous)
      (q := 0x400578) inv src sel pc (by decide +kernel) (by decide +kernel)
  obtain ⟨_,a,_,_,pA,srcA,selA,ipA,runA,ctxA⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous)
      (q := 0x400575) pB srcB selB ipB (by decide +kernel) (by decide +kernel)
  have eqB : s.regValue .rdi = b.after.regValue .rdi := congrArg (·.get .rdi) ctxB
  have eqA : b.before.regValue .rdi = a.after.regValue .rdi := congrArg (·.get .rdi) ctxA
  have copy : a.after.regValue .rdi = a.before.regValue .rbx :=
    (F400560.row400575.step pA.endpoint.refined.machine selA (BitVec.eq_of_toNat_eq ipA) runA).1.writes
  rw [eqB,reg_kept (reg := .rdi) (pc := 0x400578) (by decide +kernel) pB selB ipB runB,eqA,copy]
  exact heartbeat_rbx pA srcA selA ipA

end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile

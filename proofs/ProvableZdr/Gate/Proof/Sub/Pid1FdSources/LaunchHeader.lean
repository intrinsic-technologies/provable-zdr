import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P00

/-! # The descriptor ledger from the REP record header to the launch arm

The six callers enter the same dispatcher. At the REP branch its comparison
selected tag 0x82. Only the REP caller loads that tag, and its path from the
header through the dispatcher contains no descriptor reply.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine X86 X86Proofs
open Sub.Kept Sub.Pid1OpenSites CallSetup Census

set_option maxRecDepth 100000
set_option maxHeartbeats 600000

private theorem previous {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (from_ : BitVec 64)
    (ok : incomingOnly s.RIP.toNat [from_.toNat] = true)
    (notSys : Coverage.syscallRows.all (fun r => r.1 + 2 != s.RIP.toNat) = true) :
    ∃ g, ∃ x : Edge, ∃ v i, Invariant installed g x.before v ∧ SourceFacts g x.before ∧ Control.selected x.before ∧
      x.before.RIP = from_ ∧ Engine.step P x.before (.run i) = .next x.after x.events ∧
      (Control.selected x.after → ThreadContext.capture x.after = ThreadContext.capture s) ∧
      pid1FdLedger h = pid1FdLedger g := by
  obtain ⟨g,x,_,i,v,_,before,old,_,on,ip,ran,cap,eq⟩ := own_back inv src sel ok notSys
  exact ⟨g,x,v,i,before,old,on,BitVec.eq_of_toNat_eq (List.mem_singleton.mp ip),ran,
    fun on' => Option.some.inj ((Control.activeContext on'.1 on'.2).symm.trans cap),eq⟩

private theorem request_tag {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP = 0x400e89) : (s.regValue .r12).setWidth 32 ≠ 0x82 := by
  obtain ⟨_,a,_,_,ia,sa,oa,pa,ra,ca,_⟩ := previous inv src sel 0x400e83
    (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel)
  obtain ⟨_,ext,_,_⟩ := Receive.jumpForm_step_exact (.jcc32 5 0x1d3) ia.endpoint.refined.machine oa
    (by rw [pa]; decide) (by rw [pa]; decide) (by rw [pa]; decide +kernel) ra
  have ac := ca (Receive.selected_of_tables oa (by unfold CryptoBridge.KernelTables; rw [ext]))
  have fall := (congrArg ThreadContext.RIP ac).trans ip
  obtain ⟨az,ar⟩ := (privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
    ProvableZdr.Gate.Proof.Receive.step_400e83_fallthrough) ia.endpoint.refined.machine oa pa ra fall
  obtain ⟨_,b,_,_,ib,sb,ob,pb,rb,cb,_⟩ := previous ia sa oa 0x400e80
    (by rw [pa]; decide +kernel) (by rw [pa]; decide +kernel)
  have be := (F400980P1.row400e80.step ib.endpoint.refined.machine ob pb rb).1
  have bc := cb (Receive.selected_of_tables ob (CryptoBridge.kernelTables_of_effect be))
  have bz : (StatusFlags.ofRFLAGS b.after.RFLAGS).ZF = (cmpSpec ((b.before.regValue .rax).setWidth 32) 6).ZF :=
    be.flags.2.2.2.1
  have br := reg_kept (pc := 0x400e80) (reg := .r12) (by decide +kernel) ib ob (congrArg BitVec.toNat pb) rb
  obtain ⟨_,c,_,_,ic,sc,oc,pc,rc,cc,_⟩ := previous ib sb ob 0x400e7d
    (by rw [pb]; decide +kernel) (by rw [pb]; decide +kernel)
  have ce := (F400980P1.row400e7d.step ic.endpoint.refined.machine oc pc rc).1
  have cx : c.after.regValue .rax = (((c.before.regValue .rax).setWidth 32 ||| 4).setWidth 64) := ce.writes
  have cr := reg_kept (pc := 0x400e7d) (reg := .r12) (by decide +kernel) ic oc (congrArg BitVec.toNat pc) rc
  have cc := cc (Receive.selected_of_tables oc (CryptoBridge.kernelTables_of_effect ce))
  obtain ⟨_,d,_,_,id,_,od,pd,rd,cd,_⟩ := previous ic sc oc 0x400e7a
    (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)
  have de := (F400980P1.row400e7a.step id.endpoint.refined.machine od pd rd).1
  have dx : d.after.regValue .rax = ((d.before.regValue .r12).setWidth 32).setWidth 64 := de.writes
  have dr := reg_kept (pc := 0x400e7a) (reg := .r12) (by decide +kernel) id od (congrArg BitVec.toNat pd) rd
  have cd := cd (Receive.selected_of_tables od (CryptoBridge.kernelTables_of_effect de))
  have capReg {u v : KernelState} (same : ThreadContext.capture u = ThreadContext.capture v) (r) :
      u.regValue r = v.regValue r := congrArg (fun ctx : ThreadContext => ctx.get r) same
  have last : s.regValue .r12 = d.before.regValue .r12 := by
    rw [←capReg ac,ar,←capReg bc,br,←capReg cc,cr,←capReg cd,dr]
  have flags : b.after.RFLAGS = a.before.RFLAGS := congrArg ThreadContext.RFLAGS bc
  rw [← flags,bz,cmpSpec_zf'] at az
  intro eq
  rw [last] at eq
  rw [←capReg cc,cx,←capReg cd,dx,eq] at az
  contradiction

private def reqTagMove : Row where
  anchors := [Span.at 0x400e89]
  live := [⟨0x400e90,0x400e97,[]⟩]
  regs := [.r12]

private theorem moveClosed : reqTagMove.closed = true := by kept_closed reqTagMove

private def phaseTag : Row where
  anchors := [Span.at 0x400d40,Span.at 0x400db6,Span.at 0x400e3e,
    Span.at 0x400e97,Span.at 0x400ec3,Span.at 0x400fc6]
  live := [⟨0x400d45,0x400d48,[]⟩,⟨0x400dbb,0x400dbe,[]⟩,⟨0x400e43,0x400e45,[]⟩,
    ⟨0x400e9a,0x400e9d,[]⟩,⟨0x400ec8,0x400eca,[]⟩,⟨0x400fcb,0x400fce,[]⟩,
    ⟨0x400014,0x400020,[]⟩,⟨0x4011a0,0x4011ba,[]⟩,Span.at 0x4012ad]
  regs := [.rdx]

private theorem phaseClosed : phaseTag.closed = true := by kept_closed phaseTag

private def repHeader : Row where
  anchors := [Span.at 0x400eb5]
  live := [⟨0x400ebc,0x400ec3,[]⟩]

private theorem repClosed : repHeader.closed = true := by kept_closed repHeader

private theorem r12_at_move {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP = 0x400e97) : (s.regValue .r12).setWidth 32 ≠ 0x82 := by
  have live : ∃ p ∈ reqTagMove.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e90,0x400e97,[]⟩,by decide,by change 0x400e90 ≤ s.RIP.toNat; rw [ip]; decide,
      by change s.RIP.toNat ≤ 0x400e97; rw [ip]; decide,List.nil_prefix⟩
  obtain ⟨_,e,_,_,_,_,before,old,on,step,⟨p,mem,lo,hi,_⟩,regs,_,_⟩ :=
    ledgerRow_anchor moveClosed (by decide +kernel) ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture sel) live
  obtain rfl : p = Span.at 0x400e89 := List.mem_singleton.mp mem
  have atEntry : e.before.RIP = 0x400e89 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  have kept : s.regValue .r12 = e.after.regValue .r12 := regs .r12 (by decide)
  rw [kept,reg_kept (pc := 0x400e89) (reg := .r12) (by decide +kernel) before on
    (congrArg BitVec.toNat atEntry) step]
  exact request_tag before old on atEntry

/-- The REP discriminator compared EDX with 0x82 and took its equal branch.
The ledger is still the pre-comparison ledger. -/
private theorem repComparison {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP = 0x402bdf) :
    ∃ g t v, Invariant installed g t v ∧ SourceFacts g t ∧ Control.selected t ∧
      t.RIP = 0x4012ad ∧ (t.regValue .rdx).setWidth 32 = 0x82 ∧ pid1FdLedger h = pid1FdLedger g := by
  obtain ⟨_,a,_,_,ia,sa,oa,pa,ra,ca,first⟩ := previous inv src sel 0x4012b3
    (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel)
  obtain ⟨_,ext,_,jump⟩ := Receive.jumpForm_step_exact (.jcc32 4 0x1926) ia.endpoint.refined.machine oa
    (by rw [pa]; decide) (by rw [pa]; decide) (by rw [pa]; decide +kernel) ra
  have ac := ca (Receive.selected_of_tables oa (by unfold CryptoBridge.KernelTables; rw [ext]))
  have dest : a.after.RIP = 0x402bdf := (congrArg ThreadContext.RIP ac).trans ip
  change a.after.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS a.before.RFLAGS)
    then (JumpForm.jcc32 4 0x1926).target a.before.RIP else BitVec.add a.before.RIP (BitVec.ofNat 64 6)) at jump
  have z : (StatusFlags.ofRFLAGS a.before.RFLAGS).ZF = true := by
    cases eq : (StatusFlags.ofRFLAGS a.before.RFLAGS).ZF with
    | true => rfl
    | false => rw [condHolds_4,eq,pa,dest] at jump; contradiction
  obtain ⟨g,b,v,_,ib,sb,ob,pb,rb,cb,last⟩ := previous ia sa oa 0x4012ad
    (by rw [pa]; decide +kernel) (by rw [pa]; decide +kernel)
  have eff := (F4011a0P00.row4012ad.step ib.endpoint.refined.machine ob pb rb).1
  have cap := cb (Receive.selected_of_tables ob (CryptoBridge.kernelTables_of_effect eff))
  have bz : (StatusFlags.ofRFLAGS b.after.RFLAGS).ZF = (cmpSpec ((b.before.regValue .rdx).setWidth 32) 0x82).ZF :=
    eff.flags.2.2.2.1
  have flags : b.after.RFLAGS = a.before.RFLAGS := congrArg ThreadContext.RFLAGS cap
  rw [← flags,bz,cmpSpec_zf'] at z
  exact ⟨g,b.before,v,ib,sb,ob,pb,beq_iff_eq.mp z,first.trans last⟩

/-- The ledger at the first instruction of the launch arm comes from the REP
record header. Every other main caller has a tag different from 0x82. -/
theorem launch_ledger_at_header {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x402bdf) :
    ∃ g t v, Invariant installed g t v ∧ SourceFacts g t ∧ Control.selected t ∧
      t.RIP.toNat = 0x400eb5 ∧ pid1FdLedger h = pid1FdLedger g := by
  obtain ⟨g,t,_,prior,facts,active,ip,tag,atCmp⟩ := repComparison inv src sel (BitVec.eq_of_toNat_eq pc)
  have live : ∃ p ∈ phaseTag.live, onSpan g (ThreadContext.capture t) p :=
    ⟨Span.at 0x4012ad,by decide,by change 0x4012ad ≤ t.RIP.toNat; rw [ip]; decide,
      by change t.RIP.toNat ≤ 0x4012ad; rw [ip]; decide,List.nil_prefix⟩
  obtain ⟨k,e,_,_,_,_,before,old,on,step,⟨p,mem,lo,hi,_⟩,regs,equal,_⟩ :=
    ledgerRow_anchor phaseClosed (by decide +kernel) ⟨rfl,rfl,rfl,rfl⟩ prior facts (here_capture active) live
  have rdx : t.regValue .rdx = e.after.regValue .rdx := regs .rdx (by decide)
  rw [rdx] at tag
  have issued : e.before.RIP = 0x400ec3 := by
    simp only [phaseTag,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have rid {n : Nat} (le : e.before.RIP.toNat ≤ n) (ge : n ≤ e.before.RIP.toNat) :
        e.before.RIP = BitVec.ofNat 64 n := by rw [← Nat.le_antisymm le ge]; simp
    all_goals have rip := rid hi lo
    · have write : e.after.regValue .rdx = 1 := (F400980P1.row400d40.step before.endpoint.refined.machine on rip step).1.writes
      rw [write] at tag; contradiction
    · have write : e.after.regValue .rdx = 3 := (F400980P1.row400db6.step before.endpoint.refined.machine on rip step).1.writes
      rw [write] at tag; contradiction
    · have write : e.after.regValue .rdx = 0x85 := (F400980P1.row400e3e.step before.endpoint.refined.machine on rip step).1.writes
      rw [write] at tag; contradiction
    · have write : e.after.regValue .rdx = ((e.before.regValue .r12).setWidth 32).setWidth 64 :=
        (F400980P1.row400e97.step before.endpoint.refined.machine on rip step).1.writes
      apply False.elim (r12_at_move before old on rip _)
      simpa [write] using tag
    · exact rip
    · have write : e.after.regValue .rdx = 4 := (F400980P2.row400fc6.step before.endpoint.refined.machine on rip step).1.writes
      rw [write] at tag; contradiction
  have mainLive : ∃ p ∈ repHeader.live, onSpan k (ThreadContext.capture e.before) p :=
    ⟨⟨0x400ebc,0x400ec3,[]⟩,by decide,by change 0x400ebc ≤ e.before.RIP.toNat; rw [issued]; decide,
      by change e.before.RIP.toNat ≤ 0x400ec3; rw [issued]; decide,List.nil_prefix⟩
  obtain ⟨k',b,v,ib,sb,ob,pb,_,back⟩ := ledger_at_anchor (pc := 0x400eb5) (chain := [])
    repClosed (by decide +kernel) rfl rfl rfl rfl rfl before old (here_capture on) mainLive
  exact ⟨k',b,v,ib,sb,ob,pb,atCmp.trans (equal.trans back)⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots

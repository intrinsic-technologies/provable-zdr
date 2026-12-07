import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteFrame
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! The two unsigned length checks before AES-GCM constrain RCX. The kept-since
rows carry that length through the argument moves and the callee-saved R15. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86 X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources

namespace Length
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def upper : Row where
  anchors := [Span.at 0x401347]
  live := [⟨0x40134d,0x401383,[]⟩]
  regs := [.rcx]

private def lower : Row where
  anchors := [Span.at 0x40136d]
  live := [⟨0x401374,0x401383,[]⟩]
  regs := [.rcx]

private def nine : Row where
  anchors := [Span.at 0x401383]
  live := [⟨0x401386,0x401395,[]⟩]
  regs := [.r9]

private def fifteen : Row where
  anchors := [Span.at 0x401395]
  live := [⟨0x401398,0x4013a2,[]⟩]
  regs := [.r15]

private theorem upper_ok : upper.closed = true := by kept_closed upper
private theorem lower_ok : lower.closed = true := by kept_closed lower
private theorem nine_ok : nine.closed = true := by kept_closed nine
private theorem fifteen_ok : fifteen.closed = true := by kept_closed fifteen

/-- Copy a register property at an anchor to any unqualified live PC of the row. -/
private theorem copyAt (r : Row) (q pc lo hi : Nat) (dst fromReg : X86.Syntax.Reg) (Q : BitVec 64 → Prop)
    (closed : r.closed = true) (mem : dst ∈ r.regs) (anchors : r.anchors = [Span.at q])
    (live : ⟨lo,hi,[]⟩ ∈ r.live) (loPC : lo ≤ pc) (hiPC : pc ≤ hi)
    (hand : r.byHand = []) (bytes : r.bytes = []) (dead : r.dead = []) (returns : r.returns = [])
    (copy : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = q →
      Engine.step P s (.run i) = .next u es → u.regValue dst = s.regValue fromReg)
    (prior : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      s.RIP.toNat = q → Q (s.regValue fromReg))
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (atPC : s.RIP.toNat = pc) : Q (s.regValue dst) := by
  have on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,live,atPC ▸ loPC,atPC ▸ hiPC,List.nil_prefix⟩
  obtain ⟨pre,e,v,tail,i,split,p,dec,active,anch,regs,_⟩ :=
    Row.holds_regs_src r closed (by simp [hand]) bytes (by simp [dead]) inv src _ (here_capture sel) on
  rcases anch with ⟨_,a,memA,l,u,_⟩ | ⟨a,memA,_⟩
  · rw [anchors] at memA
    cases List.mem_singleton.mp memA
    have ip : e.before.RIP.toNat = q := Nat.le_antisymm u l
    have val : s.regValue dst = e.before.regValue fromReg :=
      (regs dst mem).trans (copy p active ip (Phase.anchor_step inv split dec))
    rw [val]
    exact prior p (src.earlier split) active ip
  · simp [returns] at memA

/-- At the fallthrough of an unsigned comparison and Jcc, the two registers
in the comparison still have their operand values. -/
theorem checked_compare (cmp jcc fall : Nat) (cc : BitVec 4) (disp : BitVec 32)
    (Q : (X86.Syntax.Reg → BitVec 64) → Bool)
    (incJ : incomingOnly fall [jcc] = true) (incC : incomingOnly jcc [cmp] = true)
    (notJ : Coverage.syscallRows.all (fun r => r.1 + 2 != fall) = true)
    (notC : Coverage.syscallRows.all (fun r => r.1 + 2 != jcc) = true)
    (jump : (BitVec.ofNat 64 jcc, JumpForm.jcc32 cc disp) ∈ Receive.weightsJumps)
    (outside : ((JumpForm.jcc32 cc disp).target (BitVec.ofNat 64 jcc)).toNat ≠ fall)
    (small : jcc < 2^64)
    (checked : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = cmp →
      Engine.step P s (.run i) = .next u es →
      condHolds cc (StatusFlags.ofRFLAGS u.RFLAGS) = Q u.regValue)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP.toNat = fall) : Q s.regValue = false := by
  let prev := fun {h s w} {pc q : Nat} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = pc) =>
      (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous)
        (q := q) inv src sel ip
  obtain ⟨_,b,_,_,pB,sB,aB,bPC,rB,ctxB⟩ := prev inv src sel pc incJ notJ
  obtain ⟨_,c,_,_,pC,_,aC,cPC,rC,ctxC⟩ := prev pB sB aB bPC incC notC
  have bIP : b.before.RIP = BitVec.ofNat 64 jcc := BitVec.eq_of_toNat_eq
    (bPC.trans (Nat.mod_eq_of_lt small).symm)
  obtain ⟨_,_,bRegs,_,dest⟩ := Receive.weights_jcc_exact jump pB.endpoint.refined.machine aB bIP rB
  have same : s.regValue = c.after.regValue := by
    funext reg
    exact (congrArg (·.get reg) ctxB).trans
      ((show b.after.regValue reg = b.before.regValue reg by simp only [X86.State.regValue,bRegs]).trans
        (congrArg (·.get reg) ctxC))
  rw [same, ← checked pC aC cPC rC]
  have flags : b.before.RFLAGS = c.after.RFLAGS := congrArg ThreadContext.RFLAGS ctxC
  rw [← flags]
  cases taken : condHolds cc (StatusFlags.ofRFLAGS b.before.RFLAGS) with
  | false => rfl
  | true =>
    simp only [taken, ↓reduceIte] at dest
    exact (outside ((congrArg BitVec.toNat dest).symm.trans
      ((congrArg (fun x : ThreadContext => x.RIP.toNat) ctxB).symm.trans pc))).elim

private theorem upper_start {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x401347) : (s.regValue .rcx).toNat < 0x100011 := by
  have reject := checked_compare 0x40133a 0x401341 0x401347 3 0x43de
    (fun v => !decide ((v .rcx).toNat < 0x100011)) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by decide) (by decide) ?_ inv src sel pc
  · simpa using reject
  · intro h s w i u es inv sel ip run
    have flags := (Phase.effectAt F4011a0P00.row40133a inv sel run (BitVec.eq_of_toNat_eq ip)).flags.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .rcx).toNat < 0x100011) at flags
    change (!(StatusFlags.ofRFLAGS u.RFLAGS).CF) = !decide ((u.regValue .rcx).toNat < 0x100011)
    rw [flags, reg_kept (reg := .rcx) (pc := 0x40133a) (by decide +kernel) inv sel ip run]

private theorem lower_start {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40136d) : 16 ≤ (s.regValue .rcx).toNat := by
  have reject := checked_compare 0x401363 0x401367 0x40136d 2 0x4470
    (fun v => decide ((v .rcx).toNat < 16)) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by decide) (by decide) ?_ inv src sel pc
  · simpa using reject
  · intro h s w i u es inv sel ip run
    have flags := (Phase.effectAt F4011a0P00.row401363 inv sel run (BitVec.eq_of_toNat_eq ip)).flags.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .rcx).toNat < 16) at flags
    change (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .rcx).toNat < 16)
    rw [flags, reg_kept (reg := .rcx) (pc := 0x401363) (by decide +kernel) inv sel ip run]

private abbrev ChunkWithTag (v : BitVec 64) := 16 ≤ v.toNat ∧ v.toNat < 0x100011

private theorem input_rcx {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x401383) : ChunkWithTag (s.regValue .rcx) := by
  constructor
  · exact copyAt lower _ _ 0x401374 0x401383 .rcx .rcx (fun v => 16 ≤ v.toNat) lower_ok (by decide) rfl
      (by decide) (by decide) (by decide) rfl rfl rfl rfl
      (reg_kept (reg := .rcx) (pc := 0x40136d) (by decide +kernel)) lower_start inv src sel pc
  · exact copyAt upper _ _ 0x40134d 0x401383 .rcx .rcx (fun v => v.toNat < 0x100011) upper_ok (by decide) rfl
      (by decide) (by decide) (by decide) rfl rfl rfl rfl
      (reg_kept (reg := .rcx) (pc := 0x401347) (by decide +kernel)) upper_start inv src sel pc

private theorem input_nine {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x401395) : ChunkWithTag (s.regValue .r9) :=
  copyAt nine _ _ 0x401386 0x401395 .r9 .rcx ChunkWithTag nine_ok (by decide) rfl
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun p a q t => (Phase.effectAt F4011a0P00.row401383 p a t (BitVec.eq_of_toNat_eq q)).writes)
    input_rcx inv src sel pc

private theorem before_branch {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x4013a2) : ChunkWithTag (s.regValue .r15) :=
  copyAt fifteen _ _ 0x401398 0x4013a2 .r15 .r9 ChunkWithTag fifteen_ok (by decide) rfl
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (fun p a q t => (Phase.effectAt F4011a0P00.row401395 p a t (BitVec.eq_of_toNat_eq q)).writes)
    input_nine inv src sel pc

theorem before_strip {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x403111) : ChunkWithTag (s.regValue .r15) := by
  obtain ⟨_,e,_,_,p,srcP,selP,ip,run,ctx⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous)
      (q := 0x4013a2) inv src sel pc (by decide +kernel) (by decide)
  have eq : s.regValue .r15 = e.before.regValue .r15 := (congrArg (·.get .r15) ctx).trans
    (reg_kept (pc := 0x4013a2) (reg := .r15) (by decide +kernel) p selP ip run)
  rw [eq]
  exact before_branch p srcP selP ip

end Length
end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile

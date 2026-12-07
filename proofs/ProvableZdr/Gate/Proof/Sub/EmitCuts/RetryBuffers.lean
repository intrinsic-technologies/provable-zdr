import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Quiet
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.OpenArgs
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Census Kept

private abbrev Past (h : List Edge) := ∀ {g : List Edge} {e : Edge} {xs : List Edge}, h = g ++ e :: xs → Parts g e.before

private def pointerRow (anchor : Span) (live : List Span) (r : X86.Syntax.Reg) : Row where
  anchors := [anchor]
  live := live
  regs := [r]

private theorem pointer_at {h s w pc chain live reg ctx}
    (inv : Invariant installed h s w) (now : Parts h s) (past : Past h)
    (here : Here s ctx) (on : ∃ p ∈ live, onSpan h ctx p)
    (closed : (pointerRow (.at pc chain) live reg).closed = true)
    (setAt : ∀ {g t v i u es}, Invariant installed g t v → Parts g t → Past g → Control.selected t →
      t.RIP.toNat = pc → chain <+: callSites g → Engine.step P t (.run i) = .next u es →
      u.regValue reg = 0x44dfc8) : ctx.get reg = 0x44dfc8 := by
  obtain ⟨g,e,_,rest,i,cut,prior,dec,sel,anchor,regs,_⟩ := Row.holds_of_regs _ closed
    (by simp [pointerRow]) rfl (by simp [pointerRow]) inv now past _ here on
  rcases anchor with ⟨_,p,mem,lo,hi,chain'⟩ | ⟨p,mem,_⟩
  · cases List.mem_singleton.mp mem
    apply (regs _ List.mem_cons_self).trans (setAt prior (past cut) ?_ sel (Nat.le_antisymm hi lo)
      chain' (PhaseSrc.anchor_step inv cut dec))
    intro k x post split
    exact past (g := k) (xs := post ++ e :: rest) (by simp [cut,split])
  · simp [pointerRow] at mem

private abbrev chain : List Nat := [0x400951]
private abbrev wrapper : Span := ⟨0x400330,0x400349,chain⟩
private abbrev r14Live : List Span :=
  [⟨0x4008f0,0x40090e,[]⟩,⟨0x400920,0x400970,[]⟩,⟨0x4003d0,0x4003e8,[0x400900]⟩,
   ⟨0x400330,0x40034b,chain⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r14_closed : (pointerRow (.at 0x4008eb) r14Live .r14).closed = true := by
  refine Row.closed_of_live (by decide +kernel) (by decide +kernel) ?_
  change r14Live.all (liveOK _) = true
  kept_spans

private theorem caller_pointer {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Past h) (sel : Control.selected s) (pc : s.RIP.toNat = 0x40094e) : s.regValue .r14 = 0x44dfc8 := by
  apply pointer_at inv parts past (here_capture sel)
    ⟨⟨0x400920,0x400970,[]⟩,by decide,(by change 0x400920 ≤ s.RIP.toNat; omega),
      (by change s.RIP.toNat ≤ 0x400970; omega),List.nil_prefix⟩ r14_closed
  intro g t v i u es old pts _ on ip _ step
  have write := (F4005f0.row4008eb.step old.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip) step).1.writes
  change u.regValue .r14 = t.regValue .rsp + 24 at write
  have sp := PhaseSrc.rsp_in pts.frames.2.1 on
  rw [ip,show Pid1Stack.rspIn 0x4008eb = (0x44dfb0,0x44dfb0) by decide +kernel] at sp
  rw [write,show t.regValue .rsp = 0x44dfb0 from BitVec.eq_of_toNat_eq (Nat.le_antisymm sp.2 sp.1)]
  rfl

set_option maxRecDepth 100000 in
private theorem wrapper_pointer {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Past h) (sel : Control.selected s) (pc : s.RIP.toNat = 0x400330) (frame : chain <+: callSites h) :
    s.regValue .rdx = 0x44dfc8 := by
  let live : List Span := [.at 0x400951,.at 0x400330 chain]
  apply pointer_at (pc := 0x40094e) (chain := []) (live := live) inv parts past (here_capture sel)
    ⟨.at 0x400330 chain,by decide,(by change 0x400330 ≤ s.RIP.toNat; omega),
      (by change s.RIP.toNat ≤ 0x400330; omega),frame⟩ (by decide +kernel)
  intro g t v i u es old pts archive on ip _ step
  have write : u.regValue .rdx = t.regValue .r14 :=
    (F4005f0.row40094e.step old.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip) step).1.writes
  exact write.trans (caller_pointer old pts archive on ip)

set_option maxRecDepth 100000 in
private theorem copyout {h s w t en} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : Past h) (found : s.external.task? pid1 = some t) (carry : Coverage.Carries t.phase en)
    (on : onSpan h (Pid1Prov.savedIssueContext en) wrapper) :
    (Engine.syscallNumber en.context).toNat = 230 ∧ (Engine.syscallArguments en.context).arg4 = 0x44dfc8 := by
  have only : ∀ r ∈ Coverage.syscallRows, wrapper.lo ≤ r.1 → r.1 ≤ wrapper.hi →
      r.1 = 0x400349 ∧ r.2 = 230 := by decide +kernel
  obtain ⟨pc,nr⟩ := only _ (PhaseSrc.saved_row parts.machine found carry) on.1 on.2.1
  refine ⟨nr,?_⟩
  let ctx := Pid1Prov.savedIssueContext en
  change ctx.get .r10 = _
  apply pointer_at (pc := 0x400330) (chain := chain) (live := [⟨0x400333,0x400349,chain⟩])
    inv parts past (.inr ⟨_,_,found,carry,rfl⟩)
    ⟨_,List.mem_cons_self,(by change 0x400333 ≤ ctx.RIP.toNat; change ctx.RIP.toNat = _ at pc; omega),
      (by change ctx.RIP.toNat ≤ 0x400349; change ctx.RIP.toNat = _ at pc; omega),on.2.2⟩ (by decide +kernel)
  intro g t v i u es old pts archive sel ip frame step
  have write : u.regValue .r10 = t.regValue .rdx :=
    (F400330.row400330.step old.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq ip) step).1.writes
  exact write.trans (wrapper_pointer old pts archive sel ip frame)

/-- Pending and blocked sleep handlers can write only the sixteen-byte remainder, starting
immediately after the request. All bytes strictly below that address survive both handlers. -/
theorem retry_calls_miss {r : Row} (below : ∀ a, r.Q a → a < 0x44dfc8) : CallMissesP r wrapper := by
  have bounds : ∀ {h s w task entry}, Invariant installed h s w → Parts h s → Past h →
      s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
      onSpan h (Pid1Prov.savedIssueContext entry) wrapper →
      AvoidRel.SyscallWriteDisjoint r.Q s.external (Engine.syscallNumber entry.context)
        (Engine.syscallArguments entry.context) := by
    intro h s w t en inv parts past found carry on
    obtain ⟨nr,ptr⟩ := copyout inv parts past found carry on
    simp only [AvoidRel.SyscallWriteDisjoint,nr]
    refine .inr (.inr ?_)
    intro j _ q
    have lt := below _ q
    rw [ptr] at lt
    change 0x44dfc8 + j < 0x44dfc8 at lt
    omega
  constructor
  · intro h s w inv parts past call on
    obtain ⟨_,found,ph⟩ := pendingSyscall_lookup call
    exact bounds inv parts past found (.inl ph) on
  · intro h s w inv parts past task entry wait found ph on
    exact (parts.stop.pid1WaitArgs found ph).writeDisjoint
      (bounds inv parts past found (.inr (.inl ⟨_,ph⟩)) on)
  · intro h w im e ret _ _ _ call on
    exact (PhaseSrc.crypto_off (p := wrapper) (by decide +kernel) call on).elim

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn

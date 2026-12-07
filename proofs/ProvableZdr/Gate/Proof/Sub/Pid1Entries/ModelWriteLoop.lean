import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteLength
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4011a0P08

/-! The write loop retains R15 across the header check and EINTR. A positive
short write subtracts RAX only after checking RAX ≤ R15. The header comparison
saves R15 at 0x4479b8 while it uses the register. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.Length
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86 X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def remaining : Row where
  anchors := [Span.at 0x403111, Span.at 0x403209, Span.at 0x4067ec [0x4031bd]]
  live := [⟨0x403115,0x403206,[]⟩, Span.at 0x40320c,
    ⟨0x4066d0,0x406714,[0x40313f]⟩, ⟨0x406720,0x406724,[0x4031bd]⟩,
    ⟨0x4067ee,0x4067ef,[0x4031bd]⟩, ⟨0x400160,0x400170,[0x4031e9]⟩]
  regs := [.r15]

private def saved : Row where
  anchors := [Span.at 0x406724 [0x4031bd]]
  live := [⟨0x406726,0x4067ec,[0x4031bd]⟩, ⟨0x406820,0x40698e,[0x406789,0x4031bd]⟩]
  bytes := [(0x4479b8,0x4479c0)]

private theorem remaining_ok : remaining.closed = true := by kept_closed remaining
private theorem saved_ok : saved.closed = true := by kept_closed saved

private theorem strip {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x403111)
    (step : Engine.step P s (.run i) = .next u es) : (u.regValue .r15).toNat ≤ 0x100000 := by
  obtain ⟨lo,hi⟩ := before_strip inv src sel pc
  have wr := (F4011a0P07.row403111.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) step).1.writes
  change u.regValue .r15 = s.regValue .r15 + 0xfffffffffffffff0 at wr
  rw [wr,BitVec.toNat_add]
  change ((s.regValue .r15).toNat + 18446744073709551600) % 18446744073709551616 ≤ 1048576
  omega

private theorem sub_guard {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x403206) :
    (s.regValue .rax).toNat ≤ (s.regValue .r15).toNat := by
  have reject := checked_compare 0x4031fd 0x403200 0x403206 2 0x25d7
    (fun v => decide ((v .r15).toNat < (v .rax).toNat)) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by decide) (by decide) ?_ inv src sel pc
  · simpa using reject
  · intro h s w i u es inv sel ip run
    have flags := (F4011a0P08.row4031fd.step inv.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq ip) run).1.flags.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .r15).toNat < (s.regValue .rax).toNat) at flags
    change (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((u.regValue .r15).toNat < (u.regValue .rax).toNat)
    rw [flags, reg_kept (reg := .rax) (pc := 0x4031fd) (by decide +kernel) inv sel ip run,
      reg_kept (reg := .r15) (pc := 0x4031fd) (by decide +kernel) inv sel ip run]

/-- POP restores the value saved on the same invocation of memcmp. -/
private theorem pop_origin {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x4067ec) (chain : [0x4031bd] <+: callSites h)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ pre e tail v, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ onSpan pre (ThreadContext.capture e.before) ⟨0x406720,0x406724,[0x4031bd]⟩ ∧
      u.regValue .r15 = e.before.regValue .r15 := by
  have calls (p) (member : p ∈ saved.live) : CallMisses saved p := by
    rcases List.mem_cons.mp member with rfl | mem
    · exact Phase.calls_quiet (by decide +kernel) (by decide +kernel)
    · cases List.mem_singleton.mp mem
      exact Phase.calls_quiet (by decide +kernel) (by decide +kernel)
  have on : ∃ p ∈ saved.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x406726,0x4067ec,[0x4031bd]⟩,by decide,pc ▸ (by decide : 0x406726 ≤ 0x4067ec),Nat.le_of_eq pc,chain⟩
  obtain ⟨pre,e,v,tail,j,split,p,dec,active,anch,_,bytes,_⟩ :=
    Row.holds_src saved saved_ok (by simp [saved]) calls (by simp [saved]) inv src _ (here_capture sel) on
  rcases anch with ⟨_,a,mem,lo,hi,ch⟩ | ⟨a,mem,_⟩
  · cases List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = 0x406724 := Nat.le_antisymm hi lo
    have run := Phase.anchor_step inv split dec
    have rsp (n : Nat) {hh ss} (sc : SourceFacts hh ss) (active : Control.selected ss)
        (range : Sub.Pid1Stack.rspIn ss.RIP.toNat = (n,n)) : ss.regValue .rsp = BitVec.ofNat 64 n := by
      have bound := Phase.rsp_in (Sub.Kept.parts_of_src sc).frames.2.1 active
      rw [range] at bound
      have eq : (ss.regValue .rsp).toNat = n := Nat.le_antisymm bound.2 bound.1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, ← eq, Nat.mod_eq_of_lt (ss.regValue .rsp).isLt]
    have popRsp := rsp 0x4479b8 src sel (by rw [pc]; decide +kernel)
    have pushRsp := rsp 0x4479c0 (src.earlier split) active (by rw [ip]; decide +kernel)
    have val := (Phase.effectAt F406720.row4067ec inv sel step (BitVec.eq_of_toNat_eq pc)).writes.1
    have put := (Phase.effectAt F406720.row406724 p active run (BitVec.eq_of_toNat_eq ip)).writes.2
    change u.regValue .r15 = memLoad s.external (s.regValue .rsp) 64 at val
    change memLoad e.after.external (e.before.regValue .rsp - 8) 64 = e.before.regValue .r15 at put
    rw [popRsp] at val
    rw [pushRsp] at put
    obtain ⟨_,after⟩ := Phase.after_inv inv split
    have activeAfter := Phase.selected_after F406720.row406724 p active run (BitVec.eq_of_toNat_eq ip)
    have keep : memLoad s.external 0x4479b8 64 = memLoad e.after.external 0x4479b8 64 :=
      Receive.memLoad_of_gateByte_eq after.endpoint.refined.machine activeAfter inv.endpoint.refined.machine sel
        (by decide) (by decide) (by decide) (fun j lt => bytes _ ⟨(0x4479b8,0x4479c0),by decide,
          by change 0x4479b8 ≤ 0x4479b8 + j; omega,by change 0x4479b8+j < 0x4479c0; simp at lt; omega⟩)
    exact ⟨pre,e,tail,v,split,p,active,⟨ip ▸ (by decide : 0x406720 ≤ 0x406724),Nat.le_of_eq ip,ch⟩,val.trans (keep.trans put)⟩
  · simp [saved] at mem

private theorem remaining_bound : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w →
    SourceFacts h s → ∀ ctx, Here s ctx → (∃ p ∈ remaining.live, onSpan h ctx p) →
      (ctx.get .r15).toNat ≤ 0x100000 := by
  intro n
  induction n with
  | zero =>
    intro h s w hl inv src ctx here on
    obtain ⟨pre,e,v,tail,j,split,_⟩ := Row.holds_regs_src remaining remaining_ok
      (by simp [remaining]) rfl (by simp [remaining]) inv src _ here on
    simp [split] at hl
  | succ n ih =>
    intro h s w hl inv src ctx here on
    obtain ⟨pre,e,v,tail,j,split,p,dec,sel,anchor,regs,_⟩ := Row.holds_regs_src remaining remaining_ok
      (by simp [remaining]) rfl (by simp [remaining]) inv src _ here on
    rw [regs .r15 (by decide)]
    have srcP := src.earlier split
    have run := Phase.anchor_step inv split dec
    have bound : pre.length ≤ n := by simp [split] at hl; omega
    rcases anchor with ⟨_,a,mem,lo,hi,chain⟩ | ⟨a,mem,_⟩
    · simp only [remaining,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact strip p srcP sel (Nat.le_antisymm hi lo) run
      · have ip : e.before.RIP.toNat = 0x403209 := Nat.le_antisymm hi lo
        obtain ⟨preA,a,_,i,_,cut,pA,srcA,_,selA,listed,runA,visible,_⟩ :=
          own_back (Q := [0x403206]) p srcP sel (ip ▸ (by decide +kernel : incomingOnly 0x403209 [0x403206] = true))
            (ip ▸ (by decide))
        have ipA : a.before.RIP.toNat = 0x403206 := List.mem_singleton.mp listed
        have active := Sub.MTruncate.own_selected pA selA runA visible
        have kept (r : X86.Syntax.Reg) (chk : (regsAt 0x403206).any (fun l => decide (r ∉ l)) = true) :
            e.before.regValue r = a.before.regValue r :=
          (congrArg (·.get r) (Option.some.inj (visible.symm.trans (Control.activeContext active.1 active.2)))).trans
            (reg_kept chk pA selA ipA runA)
        have fits := sub_guard pA srcA selA ipA
        have small := ih (h := preA) (by simp [cut] at bound; omega) pA srcA _ (here_capture selA)
          ⟨⟨0x403115,0x403206,[]⟩, by decide, ipA ▸ (by decide : 0x403115 ≤ 0x403206),Nat.le_of_eq ipA,List.nil_prefix⟩
        have wr := (F4011a0P08.row403209.step p.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq ip) run).1.writes
        change e.after.regValue .r15 = e.before.regValue .r15 - e.before.regValue .rax at wr
        rw [wr,kept .r15 (by decide +kernel),kept .rax (by decide +kernel),BitVec.toNat_sub]
        change (a.before.regValue .r15).toNat ≤ 1048576 at small
        omega
      · obtain ⟨p0,edge,rest,_,cut,p0inv,sel0,on0,val⟩ :=
          pop_origin p srcP sel (Nat.le_antisymm hi lo) chain run
        rw [val]
        exact ih (h := p0) (by simp [cut] at bound; omega) p0inv (srcP.earlier cut) _ (here_capture sel0)
          ⟨_,by decide +kernel,on0⟩
    · simp [remaining] at mem

/-- The measured unsigned comparisons, header verification, and short-write subtraction
bound the count on every invocation, including reissued calls. -/
theorem request_at_call {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x4031e9) : (s.regValue .rdx).toNat ≤ 0x100000 := by
  obtain ⟨pre,e,_,_,p,srcP,selP,ip,run,ctx⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.previous)
      (q := 0x4031e6) inv src sel pc (by decide +kernel) (by decide)
  have copy : e.after.regValue .rdx = e.before.regValue .r15 :=
    (F4011a0P08.row4031e6.step p.endpoint.refined.machine selP (BitVec.eq_of_toNat_eq ip) run).1.writes
  have eq : s.regValue .rdx = e.before.regValue .r15 := (congrArg (·.get .rdx) ctx).trans copy
  rw [eq]
  exact remaining_bound pre.length (Nat.le_refl _) p srcP _ (here_capture selP) ⟨⟨0x403115,0x403206,[]⟩,
    by decide,ip ▸ (by decide : 0x403115 ≤ 0x4031e6),ip ▸ (by decide : 0x4031e6 ≤ 0x403206),List.nil_prefix⟩

theorem pending_request {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 1)
    {f : OpenFile} (fd : descriptorFile? s pid1 ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some f)
    (target : f.target = .file 7) : (Engine.syscallArguments call.entry.context).arg3.toNat ≤ 0x100000 := by
  obtain ⟨fr,head,_,site,_,_,arg⟩ := weights_write_frame inv src call nr fd target
  obtain ⟨member,_,_,sel,_⟩ := callStack_origin (List.mem_of_head? head)
  obtain ⟨pre,tail,split⟩ := List.append_of_mem member
  obtain ⟨_,p⟩ := inv_at inv split
  rw [arg]
  exact request_at_call p (src.earlier split) sel site

end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.Length

import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P09
import ProvableZdr.Gate.Census.Prov.RegionTable

/-! # The three descriptor words PID 1 clears after the fork -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs LinuxUserProofs.Bridge
open CallSetup Census Census.Prov CryptoBridge Sub.Kept Sub.Pid1OpenSites

inductive ParentClose where
  | input | output | status

namespace ParentClose

def load : ParentClose → Nat
  | .input => 0x4037c3 | .output => 0x4037e7 | .status => 0x40380b
def reset : ParentClose → Nat
  | .input => 0x4037ca | .output => 0x4037ee | .status => 0x403812
def testPC : ParentClose → Nat
  | .input => 0x4037d4 | .output => 0x4037f8 | .status => 0x40381c
def caller : ParentClose → Nat
  | .input => 0x4037d9 | .output => 0x4037fd | .status => 0x403821
def next : ParentClose → Nat
  | .input => 0x4037e7 | .output => 0x40380b | .status => 0x40382f
def addr : ParentClose → Nat
  | .input => 0x451080 | .output => 0x45108c | .status => 0x451094
def fd : ParentClose → Nat
  | .input => 2 | .output => 5 | .status => 7

def AtLoad (c : ParentClose) (claim : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP.toNat = c.load →
    claim h s ∧ WordAt s c.addr c.fd

/-- The claim only uses words outside the reset and pipe descriptions outside the closed slot. -/
def Survives (c : ParentClose) (claim : List Edge → KernelState → Prop) : Prop :=
  ∀ {g h t s}, claim g t →
    (∀ {a v : Nat}, 0x451080 ≤ a ∧ a + 4 ≤ 0x451098 →
      (a + 4 ≤ c.addr ∨ c.addr + 4 ≤ a) → WordAt t a v → WordAt s a v) →
    Same (· = c.fd) (pid1FdLedger g) (pid1FdLedger h) → claim h s

theorem Survives.copy {c claim} (survives : Survives c claim) : CopyFdClaim claim := by
  intro g h t s old table bytes
  exact survives old (fun range _ => wordAt_of_eq (fd_pipes range.1 range.2) bytes)
    (table ▸ fun _ _ => ⟨id,fun f found => ⟨f,found,rfl,TargetKept.refl _⟩⟩)

private def issue (c : ParentClose) : Row where
  anchors := [Span.at c.reset]
  live := [⟨c.testPC,c.caller,[]⟩,⟨0x400220,0x400232,[c.caller]⟩]
  regs := [.rdi]

private def tailRow (c : ParentClose) : Row where
  anchors := [Span.at c.reset,Span.at 0x400234 [c.caller]]
  live := [⟨c.testPC,c.caller-2,[]⟩,⟨c.caller+5,c.next,[]⟩]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem issueClosed (c : ParentClose) : (issue c).closed = true := by cases c <;> kept_closed issue
private theorem tailClosed (c : ParentClose) : (tailRow c).closed = true := by cases c <;> kept_closed tailRow

private theorem sessionBase (c : ParentClose) {h s} (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = c.load ∨ s.RIP.toNat = c.reset) : s.regValue .rbx = 0x44e040 := by
  have mem : s.RIP.toNat ∈ sessionIngress := by rcases pc with eq | eq <;> rw [eq] <;> cases c <;> decide +kernel
  have reached : ReleasePC.reached s.RIP.toNat = true := by rcases pc with eq | eq <;> rw [eq] <;> cases c <;> decide +kernel
  exact sessionIngressBase_of_table mem ((parts_of_src src).table.1 on (by simp [gateTable,ThreadContext.capture,reached]))

private theorem loaded (c : ParentClose) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = c.load)
    (step : Engine.step P s (.run i) = .next u es) (word : WordAt s c.addr c.fd) :
    Control.selected u ∧ u.regValue .rdi = BitVec.ofNat 64 c.fd := by
  have base := sessionBase c src on (.inl pc)
  have bounds : (BitVec.ofNat 64 c.addr).toNat + 4 ≤ 2^64 := by cases c <;> decide
  have fits : c.fd < 2^32 := by cases c <;> decide
  have address : (BitVec.ofNat 64 c.addr).toNat = c.addr := by cases c <;> rfl
  have read := WordAt.load32 (addr := BitVec.ofNat 64 c.addr) on bounds fits (by rw [address]; exact word)
  cases c with
  | input =>
    have eff := (F4011a0P09.row4037c3.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) step).1
    refine ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),?_⟩
    have eq : u.regValue .rdi = (memLoad s.external (s.regValue .rbx + 0x3040) 32).signExtend 64 := eff.writes
    rw [base] at eq
    exact eq.trans (congrArg (fun x : BitVec 32 => x.signExtend 64) read)
  | output =>
    have eff := (F4011a0P09.row4037e7.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) step).1
    refine ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),?_⟩
    have eq : u.regValue .rdi = (memLoad s.external (s.regValue .rbx + 0x304c) 32).signExtend 64 := eff.writes
    rw [base] at eq
    exact eq.trans (congrArg (fun x : BitVec 32 => x.signExtend 64) read)
  | status =>
    have eff := (F4011a0P09.row40380b.step inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq pc) step).1
    refine ⟨Receive.selected_of_tables on (kernelTables_of_effect eff),?_⟩
    have eq : u.regValue .rdi = (memLoad s.external (s.regValue .rbx + 0x3054) 32).signExtend 64 := eff.writes
    rw [base] at eq
    exact eq.trans (congrArg (fun x : BitVec 32 => x.signExtend 64) read)

private theorem at_reset (bss : BssFdStepSrc) {c claim} (copy : CopyFdClaim claim) (start : AtLoad c claim)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = c.reset) : claim h s ∧ s.regValue .rdi = BitVec.ofNat 64 c.fd := by
  obtain ⟨g,e,post,_,cut,ran,selected,mem,set,idle⟩ := setter_own inv src on (Q := [c.load])
    (by rw [pc]; cases c <;> decide +kernel) (by rw [pc]; cases c <;> decide +kernel)
  have ip := List.mem_singleton.mp mem
  obtain ⟨_,prev⟩ := inv_at inv cut
  have past := src_at src cut
  have step := ran ▸ step_at inv cut
  obtain ⟨old,word⟩ := start prev past selected ip
  obtain ⟨on',di⟩ := c.loaded prev past selected ip step word
  have shown := Control.activeContext on.1 on.2
  have ledger := idle_ledger inv src cut idle shown
  rw [pid1FdLedger_snoc_other (by simp [fdReply,ran])] at ledger
  have loadPC : e.before.RIP = BitVec.ofNat 64 c.load := BitVec.eq_of_toNat_eq (by rw [ip]; cases c <;> rfl)
  have clean : e.before.RIP ∉ bssFdWriterPCs := by rw [loadPC]; cases c <;> decide
  have bytes a tag := (idle_words bss inv src cut idle shown a tag).trans
    (bss prev past step (fun _ _ _ => clean) (fun _ _ eq => by cases eq) a tag)
  have ctx := Option.some.inj (set.symm.trans (Control.activeContext on'.1 on'.2))
  exact ⟨copy old ledger bytes,(congrArg (fun x : ThreadContext => x.get .rdi) ctx).trans di⟩

private def disp : ParentClose → BitVec 64
  | .input => 0x3040 | .output => 0x304c | .status => 0x3054

private theorem resetSpec (c : ParentClose) : WriteCensus.WriteSpec (BitVec.ofNat 64 c.reset) (.regDisp 3 c.disp 4) := by
  cases c with
  | input => exact WriteCensus.W4011a0P09.write4037ca
  | output => exact WriteCensus.W4011a0P09.write4037ee
  | status => exact WriteCensus.W4011a0P09.write403812

/-- The reset is a four-byte store, so every other descriptor word keeps its value. -/
private theorem after_reset {c claim} (survives : Survives c claim) (bss : BssFdStepSrc) (start : AtLoad c claim)
    {h s} {ctx : ThreadContext} {g : List Edge} {e : Edge} {v i} (before : Invariant installed g e.before v)
    (src : SourceFacts g e.before) (on : Control.selected e.before) (pc : e.before.RIP.toNat = c.reset)
    (step : Engine.step P e.before (.run i) = .next e.after e.events)
    (ledger : pid1FdLedger h = pid1FdLedger g)
    (bytes : ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte e.after a)
    (reg : ctx.get .rdi = e.after.regValue .rdi) :
    claim h s ∧ ctx.get .rdi = BitVec.ofNat 64 c.fd := by
  obtain ⟨old,di⟩ := at_reset bss survives.copy start before src on pc
  have ip : e.before.RIP = BitVec.ofNat 64 c.reset := BitVec.eq_of_toNat_eq (by rw [pc]; cases c <;> rfl)
  have writes := (c.resetSpec before on ip step).1
  have base : WriteCensus.gpr64 e.before 3 = 0x44e040 := sessionBase c src on (.inr pc)
  have pos : (0x44e040 : BitVec 64) + c.disp = BitVec.ofNat 64 c.addr := by cases c <;> rfl
  have bounded : c.addr + 4 < 2^64 := by cases c <;> decide
  have kept {a n : Nat} (range : 0x451080 ≤ a ∧ a + 4 ≤ 0x451098)
      (apart : a + 4 ≤ c.addr ∨ c.addr + 4 ≤ a) (word : WordAt e.before a n) : WordAt s a n := by
    intro j lt
    have small : j < 4 := by simpa only [leBytes_length] using lt
    change Control.gateByte s _ = _
    rw [bytes _ (fd_pipes range.1 range.2 j small),writes]
    · exact word j lt
    · rintro ⟨k,hk,hit⟩
      rw [base,pos,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show c.addr < 2^64 by omega),Nat.mod_eq_of_lt (show k < 2^64 by omega),
        Nat.mod_eq_of_lt (by omega)] at hit
      omega
  have rdi := reg_kept (reg := .rdi) (by cases c <;> decide +kernel) before on pc step
  exact ⟨survives old kept (ledger ▸ fun _ _ => ⟨id,fun f hit => ⟨f,hit,rfl,TargetKept.refl _⟩⟩),
    reg.trans (rdi.trans di)⟩

private theorem at_issue (bss : BssFdStepSrc) {c claim} (survives : Survives c claim) (start : AtLoad c claim)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x400232) (stack : [c.caller] <+: callSites h) :
    claim h s ∧ ((ctx.get .rdi).setWidth 32).toNat = c.fd := by
  have live : ∃ p ∈ c.issue.live, onSpan h ctx p :=
    ⟨⟨0x400220,0x400232,[c.caller]⟩,by simp [issue],by change 0x400220 ≤ ctx.RIP.toNat; omega,
      Nat.le_of_eq pc,stack⟩
  obtain ⟨g,e,_,_,prev,past,_,on,step,⟨p,mem,lo,hi,_⟩,regs,ledger,words⟩ :=
    wordRow_anchor bss (issueClosed c) (by cases c <;> decide +kernel) (by cases c <;> decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src here live
  obtain rfl : p = Span.at c.reset := List.mem_singleton.mp mem
  obtain ⟨mat,di⟩ := after_reset survives bss start prev past on (Nat.le_antisymm hi lo) step ledger words
    (regs .rdi (by simp [issue]))
  exact ⟨mat,by rw [di]; cases c <;> decide⟩

theorem at_next_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {c claim}
    (survives : Survives c claim) (start : AtLoad c claim) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = c.next) :
    claim h s := by
  have live : ∃ p ∈ c.tailRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨c.caller+5,c.next,[]⟩,by simp [tailRow],by change c.caller+5 ≤ s.RIP.toNat; rw [pc]; cases c <;> decide,
      Nat.le_of_eq pc,List.nil_prefix⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,stack⟩,_,ledger,words⟩ :=
    wordRow_anchor bss (tailClosed c) (by cases c <;> decide +kernel) (by cases c <;> decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  rcases List.mem_cons.mp mem with rfl | last
  · exact (after_reset (ctx := ThreadContext.capture e.after) survives bss start prev past selected
      (Nat.le_antisymm hi lo) step ledger words rfl).1
  · obtain rfl : p = Span.at 0x400234 [c.caller] := List.mem_singleton.mp last
    have ip : e.before.RIP = 0x400234 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have old := after_close_return_of_agreement agree bss (at_issue bss survives start) (fun old table bytes =>
      survives old (fun range _ => wordAt_of_eq (fd_pipes range.1 range.2) bytes) table)
      prev past selected ip stack
    apply survives.copy old ledger
    intro a tag
    exact (words a tag).trans (bss prev past step (fun _ _ _ => ip ▸ (by decide))
      (fun _ _ eq => by cases eq) a tag)

/-- `at_next_of_agreement` with the ledger agreement from the archived history. -/
theorem at_next_of_history (bss : BssFdStepSrc) {c claim}
    (survives : Survives c claim) (start : AtLoad c claim) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = c.next) :
    claim h s :=
  at_next_of_agreement (fun i facts => Sub.Pid1Table.ledgerAgrees_of_history i facts.prefixMachine)
    bss survives start inv src on pc

/-- Compatibility entry point for callers carrying the global descriptor frame. -/
theorem at_next (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {c claim}
    (survives : Survives c claim) (start : AtLoad c claim) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = c.next) :
    claim h s :=
  at_next_of_history bss survives start inv src on pc

/-- At the close instruction the reset has changed only the word in memory.
The ledger still contains the description that was present at the load. -/
theorem held_at_issue (bss : BssFdStepSrc) {c : ParentClose}
    (start : AtLoad c (fun h _ => ∃ f, pid1FdLedger h c.fd = some f))
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x400232) (stack : [c.caller] <+: callSites h) :
    ∃ f, pid1FdLedger h ((ctx.get .rdi).setWidth 32).toNat = some f := by
  have live : ∃ p ∈ c.issue.live, onSpan h ctx p :=
    ⟨⟨0x400220,0x400232,[c.caller]⟩,by simp [issue],by change 0x400220 ≤ ctx.RIP.toNat; omega,
      Nat.le_of_eq pc,stack⟩
  obtain ⟨_,e,_,_,before,past,_,on,step,⟨p,mem,lo,hi,_⟩,regs,ledger,_⟩ :=
    wordRow_anchor bss (issueClosed c) (by cases c <;> decide +kernel) (by cases c <;> decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src here live
  obtain rfl : p = Span.at c.reset := List.mem_singleton.mp mem
  have reset : e.before.RIP.toNat = c.reset := Nat.le_antisymm hi lo
  obtain ⟨⟨file,held⟩,rdi⟩ := at_reset bss (fun old table _ => table ▸ old) start before past on reset
  have reg := (regs .rdi (by simp [issue])).trans ((reg_kept (reg := .rdi)
    (by cases c <;> decide +kernel) before on reset step).trans rdi)
  have arg : ((ctx.get .rdi).setWidth 32).toNat = c.fd := by rw [reg]; cases c <;> decide
  exact ⟨file,by rw [arg,ledger]; exact held⟩

end ParentClose
end ProvableZdr.Gate.Proof.Sub.Pid1FdSources

import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineWordStores
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsIssue
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Sub.Kept Plain Pid1Entries.Phase
set_option maxRecDepth 100000

def WordCalls (r : Row) : Prop := ∀ p ∈ r.live, ∀ q ∈ Coverage.syscallRows, p.has q.1 = true →
  q.2 = 3 ∨ q.2 = 62 ∨
  (q = (0x4000ce,0) ∧ (p.chain = [0x4038d7] ∨ p.chain = [0x403954] ∨ p.chain = [0x405781])) ∨
  (q = (0x400270,61) ∧ ([0x400446] <+: p.chain ∨ p.chain = [0x403895])) ∨
  (q = (0x400349,230) ∧ p.chain = [0x403849])

private theorem outputBounds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (spill : SlotCalls.OutputSpill) (sel : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : [0x405781] <+: callSites h) :
    let a := Engine.syscallArguments (ThreadContext.capture s)
    0x447bb0 ≤ a.arg2.toNat ∧ a.arg2.toNat + a.arg3.toNat ≤ 2^64 := by
  obtain ⟨f,head,_,ptr,len⟩ := Pid1Prov.readArguments_at_issue inv src.extra.transfers src.prefixMachine sel pc
  have site := (privconst% ProvableZdr.Gate.Proof.Sub.SealSite.PlainRecordOperands
    ProvableZdr.Gate.Proof.Sub.SealSite.Plain.top_at) head caller
  obtain ⟨_,_,prior,before,active⟩ := Pid1Prov.atTopCaller inv src head
  have bounds := Pid1Prov.outputReadExtent_of_spill spill prior before (Control.activeContext active.1 active.2) site
  rw [site] at ptr len
  change _ = f.edge.before.regValue .rbp at ptr
  change _ = f.edge.before.regValue .r13 at len
  change Pid1Prov.OutputExtent (f.edge.before.regValue .rbp) (f.edge.before.regValue .r13) at bounds
  dsimp only
  rw [ptr,len]
  rcases bounds with ⟨p,n⟩ | ⟨lo,hi⟩
  · rw [p,n]; decide
  · omega

private theorem wordBounds {r : Row} (bounds : StackWord r) (calls : WordCalls r)
    (source : ReachedSource) (spill : SlotCalls.OutputSpill) {h s w task en p}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some task)
    (saved : Pid1OpenSites.Launch.Saved task.phase en) (mem : p ∈ r.live)
    (on : onSpan h (Pid1Prov.savedIssueContext en) p) : Extra.CallWriteBounds r.Q s en := by
  have src := source inv
  have carries : Coverage.Carries task.phase en := saved.elim Or.inl (fun b => .inr (.inl b))
  have row := saved_row src.machine found carries
  have cases := calls p mem _ row (Span.has_iff.mpr ⟨on.1,on.2.1⟩)
  dsimp only at cases
  obtain ⟨pre,t,v,ia,sel,ip,stack,args⟩ := savedIssueForRow inv src ⟨task,found,saved⟩
  have chain : p.chain <+: callSites pre := stack ▸ on.2.2
  unfold Extra.CallWriteBounds AvoidRel.SyscallWriteDisjoint
  rcases cases with close | kill | ⟨read,ch⟩ | ⟨wait,ch⟩ | ⟨sleep,ch⟩
  · rw [close]; trivial
  · rw [kill]; trivial
  · obtain ⟨site,num⟩ := Prod.mk.inj read
    have where_ := ip.trans (BitVec.eq_of_toNat_eq site : (Pid1Prov.savedIssueContext en).RIP = 0x4000ce)
    let a := Engine.syscallArguments (ThreadContext.capture t)
    have span : 0x447bb0 ≤ a.arg2.toNat ∧ a.arg2.toNat + a.arg3.toNat ≤ 2^64 := by
      rcases ch with marker | scratch | output
      · obtain ⟨ptr,len⟩ := scratchReadOperands ia (source ia) sel where_ (.inl (marker ▸ chain))
        dsimp only [a]; rw [ptr]; exact ⟨by decide,by change 0x447bb0 + _ ≤ 2^64; omega⟩
      · obtain ⟨ptr,len⟩ := scratchReadOperands ia (source ia) sel where_ (.inr (scratch ▸ chain))
        dsimp only [a]; rw [ptr]; exact ⟨by decide,by change 0x447bb0 + _ ≤ 2^64; omega⟩
      · exact outputBounds ia (source ia) spill sel where_ (output ▸ chain)
    rw [num,args]
    change a.arg2.toNat + min a.arg3.toNat _ ≤ 2^64 ∧ _
    refine ⟨by have := Nat.min_le_left a.arg3.toNat Syscalls.Files.maxRwCount; omega,?_⟩
    intro i hi q
    have := (bounds _ q).2
    change a.arg2.toNat + i < 0x447ba8 at this
    omega
  · obtain ⟨site,num⟩ := Prod.mk.inj wait
    have where_ := ip.trans (BitVec.eq_of_toNat_eq site : (Pid1Prov.savedIssueContext en).RIP = 0x400270)
    have usage := ((Sub.Pid1Stack.measured_of_carries src.machine found carries).choose_spec.2.1.wait num).2
    rw [num]
    refine ⟨.inr ?_,.inl usage⟩
    intro i small q
    rcases ch with clean | child
    · have addr : (Engine.syscallArguments en.context).arg2 = 0x447994 :=
        (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSavedParts ProvableZdr.Gate.Proof.KfSigkill.SealRestore.statusAddress)
          (ctx := Pid1Prov.savedIssueContext en) inv (parts_of_inv inv) (fun split => parts_of_inv (inv_split inv split).choose_spec)
          (.inr ⟨task,en,found,carries,rfl⟩) site (clean.trans on.2.2)
      have lower := (bounds _ q).1
      rw [addr] at lower
      change 0x4479a0 ≤ 0x447994 + i at lower
      omega
    · have addr := childWaitOperand ia (source ia) sel where_ (child ▸ chain)
      have upper := (bounds _ q).2
      rw [args,addr] at upper
      change 0x447bb0 + i < 0x447ba8 at upper
      omega
  · obtain ⟨site,num⟩ := Prod.mk.inj sleep
    have where_ := ip.trans (BitVec.eq_of_toNat_eq site : (Pid1Prov.savedIssueContext en).RIP = 0x400349)
    rw [num]
    exact Or.inr (.inl (args ▸ childSleepRemainder ia (source ia) sel where_ (ch ▸ chain)))

theorem wordCallMisses {r : Row} (bounds : StackWord r) (calls : WordCalls r)
    (noC : r.live.all noCrypto = true) (source : ReachedSource) (spill : SlotCalls.OutputSpill) :
    ∀ p ∈ r.live, CallMisses r p := by
  intro p member
  refine ⟨?_,?_,fun _ _ call on => (crypto_off (List.all_eq_true.mp noC p member) call on).elim⟩
  · intro h s w inv parts call on
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact wordBounds bounds calls source spill inv found (.inl phase) member on
  · intro h s w inv parts task en wait found phase on
    exact parts.stop.pid1_blocked_write_disjoint found phase
      (wordBounds bounds calls source spill inv found (.inr ⟨wait,phase⟩) member on)

theorem stackedR12_holds (source : ReachedSource) (spill : SlotCalls.OutputSpill) : KeptHolds stackedR12 := by
  intro h s w inv
  apply Row.holds_src stackedR12 stackedR12_closed _ (wordCallMisses stackedR12_word (by unfold WordCalls; decide +kernel) (by decide +kernel) source spill)
    (by simp [stackedR12]) inv (source inv)
  intro pc mem; cases List.mem_singleton.mp mem; exact cleanupStore stackedR12_word

theorem stackedHigh_holds (source : ReachedSource) (spill : SlotCalls.OutputSpill) : KeptHolds stackedHigh := by
  intro h s w inv
  apply Row.holds_src stackedHigh stackedHigh_closed _ (wordCallMisses stackedHigh_word (by unfold WordCalls; decide +kernel) (by decide +kernel) source spill)
    (by simp [stackedHigh]) inv (source inv)
  intro pc mem; cases List.mem_singleton.mp mem; exact cleanupStore stackedHigh_word

theorem spilledHigh_holds (source : ReachedSource) (spill : SlotCalls.OutputSpill) : KeptHolds spilledHigh := fun inv =>
  Row.holds_src spilledHigh spilledHigh_closed (spilledHigh_stores source)
    (wordCallMisses spilledHigh_word (by unfold WordCalls; decide +kernel) (by decide +kernel) source spill)
    (by simp [spilledHigh]) inv (source inv)

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof

import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkSuffix
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ReaderWords
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08

/-! # The input writer's descriptor is 3 throughout its close wrapper -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs LinuxUserProofs.Bridge
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

/-- The descriptor words and child ends when the input writer is loaded for close. -/
def InputCloseMaterial : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x4033ef → ForkMaterial h s ∧ WordAt s 0x451084 3

private def toClose : Row where
  anchors := [Span.at 0x4033f6]
  live := [⟨0x403400,0x403409,[]⟩, ⟨0x400220,0x400232,[0x403409]⟩]
  regs := [.rdi]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem closeClosed : toClose.closed = true := by kept_closed toClose

private theorem session_at_close {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4033ef ∨ s.RIP = 0x4033f6) : s.regValue .rbx = 0x44e040 := by
  apply Session.Src.rbx_at _ (Nat.le_refl _) inv src (ThreadContext.capture s) (here_capture on)
  refine ⟨⟨0x4032c7,0x4033f6,[]⟩,by decide,?_,?_,List.nil_prefix⟩
  · change 0x4032c7 ≤ s.RIP.toNat
    rcases pc with eq|eq <;> rw [eq] <;> decide
  · change s.RIP.toNat ≤ 0x4033f6
    rcases pc with eq|eq <;> rw [eq] <;> decide

/-- A claim that survives resetting the input writer's word and closing descriptor 3. -/
def SurvivesInputClose (claim : List Edge → KernelState → Prop) : Prop :=
  ∀ {g h t s}, claim g t →
    (∀ {addr value : Nat}, 0x451080 ≤ addr ∧ addr + 4 ≤ 0x451098 →
      (addr + 4 ≤ 0x451084 ∨ 0x451088 ≤ addr) → WordAt t addr value → WordAt s addr value) →
    Same (· = 3) (pid1FdLedger g) (pid1FdLedger h) → claim h s

def AtInputLoad (claim : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x4033ef → claim h s ∧ WordAt s 0x451084 3

private theorem sameLedger {L L' : Ledger} (eq : L' = L) : Same (· = 3) L L' :=
  eq ▸ fun _ _ => ⟨id,fun g held => ⟨g,held,rfl,TargetKept.refl _⟩⟩

private theorem SurvivesInputClose.transport {claim} (keep : SurvivesInputClose claim)
    {g h t s} (old : claim g t) (ledger : pid1FdLedger h = pid1FdLedger g)
    (bytes : ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte t a) : claim h s :=
  keep old (fun range _ => wordAt_of_eq (fd_pipes range.1 range.2) bytes) (sameLedger ledger)

private theorem material_at_reset (bss : BssFdStepSrc) {claim} (carry : SurvivesInputClose claim) (load : AtInputLoad claim)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4033f6) : claim h s ∧ s.regValue .rdi = 3 := by
  obtain ⟨g,e,post,i,cut,ran,selected,mem,set,idle⟩ := setter_own inv src on (Q := [0x4033ef])
    (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)
  have ip : e.before.RIP = 0x4033ef := BitVec.toNat_inj.mp (List.mem_singleton.mp mem)
  obtain ⟨_,before⟩ := inv_at inv cut
  have earlier := src_at src cut
  have step := ran ▸ step_at inv cut
  have shown := Control.activeContext on.1 on.2
  have ledger := idle_ledger inv src cut idle shown
  rw [pid1FdLedger_snoc_other (by simp [fdReply,ran])] at ledger
  have kept := idle_words bss inv src cut idle shown
  obtain ⟨mat,fd⟩ := load before earlier selected ip
  have bytes a tag := (kept a tag).trans (bss before earlier step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by cases eq) a tag)
  have rb := session_at_close before earlier selected (.inl ip)
  obtain ⟨eff,_,_⟩ := F4011a0P08.row4033ef.step before.endpoint.refined.machine selected ip step
  have reg : e.after.regValue .rdi =
      (memLoad e.before.external (e.before.regValue .rbx + (0x3044 : BitVec 32).signExtend 64) 32).signExtend 64 :=
    eff.writes
  rw [rb, show (0x44e040 : BitVec 64) + (0x3044 : BitVec 32).signExtend 64 = 0x451084 from rfl,
    WordAt.load32 (addr := 0x451084) selected (by decide) (by decide : 3 < 2^32) fd] at reg
  have active : Control.selected e.after := Receive.selected_of_tables selected (CryptoBridge.kernelTables_of_effect eff)
  have ctx := Option.some.inj (set.symm.trans (Control.activeContext active.1 active.2))
  exact ⟨carry.transport mat ledger bytes,(congrArg (fun c : ThreadContext => c.get .rdi) ctx).trans reg⟩

/-- At the input close SYSCALL the saved argument names only slot 3. The preceding
store of -1 covers the input writer's word and preserves both child words. -/
private theorem claim_at_input_close (bss : BssFdStepSrc) {claim} (carry : SurvivesInputClose claim) (load : AtInputLoad claim)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400232) (chain : [0x403409] <+: callSites h) :
    claim h s ∧ ctx.get .rdi = 3 := by
  have live : ∃ p ∈ toClose.live, onSpan h ctx p :=
    ⟨⟨0x400220,0x400232,[0x403409]⟩, by decide, ⟨by change 0x400220 ≤ ctx.RIP.toNat; omega,
      Nat.le_of_eq pc,chain⟩⟩
  obtain ⟨g,e,_,_,before,earlier,_,selected,step,⟨p,mem,lo,hi,_⟩,regs,ledger,kept⟩ :=
    wordRow_anchor bss closeClosed (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src here live
  obtain rfl : p = Span.at 0x4033f6 := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x4033f6 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  obtain ⟨mat,fd⟩ := material_at_reset bss carry load before earlier selected ip
  have rb : WriteCensus.gpr64 e.before 3 = 0x44e040 := session_at_close before earlier selected (.inr ip)
  have writes := (WriteCensus.W4011a0P08.write4033f6 before selected ip step).1
  have same {addr value : Nat} (range : 0x451080 ≤ addr ∧ addr + 4 ≤ 0x451098)
      (apart : addr + 4 ≤ 0x451084 ∨ 0x451088 ≤ addr) (old : WordAt e.before addr value) :
      WordAt s addr value := by
    intro j small
    have lt : j < 4 := by simpa only [leBytes_length] using small
    change Control.gateByte s _ = _
    rw [kept _ (fd_pipes range.1 range.2 j lt), writes]
    · exact old j small
    · rintro ⟨k, hk, eq⟩
      rw [rb] at eq
      have base : (0x44e040 : BitVec 64) + 0x3044 = 0x451084 := rfl
      rw [base,BitVec.toNat_add,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k < 2^64 by omega)] at eq
      change addr + j = (0x451084 + k) % 2^64 at eq
      rw [Nat.mod_eq_of_lt (by omega)] at eq
      omega
  have di := reg_kept (pc := 0x4033f6) (reg := .rdi) (by decide +kernel) before selected
    (congrArg BitVec.toNat ip) step
  exact ⟨carry mat same (sameLedger ledger), (regs .rdi (by decide)).trans (di.trans fd)⟩

private theorem ForkEnds.same {S : Nat → Prop} {L L' : Ledger} (old : ForkEnds L)
    (keep : Same S L L') (two : ¬ S 2) (five : ¬ S 5) : ForkEnds L' := by
  obtain ⟨f,g,i,o,rd,rt,rs,wr,wt,ws,apart⟩ := old
  obtain ⟨f',rd',rs',rt'⟩ := (keep 2 two).2 f rd
  obtain ⟨g',wr',ws',wt'⟩ := (keep 5 five).2 g wr
  exact ⟨f',g',i,o,rd',(rt'.eq ⟨by rw [rt]; nofun,by rw [rt]; nofun,by rw [rt]; nofun⟩).trans rt,
    rs'.trans rs,wr',(wt'.eq ⟨by rw [wt]; nofun,by rw [wt]; nofun,by rw [wt]; nofun⟩).trans wt,
    ws'.trans ws,apart⟩

private theorem forkMaterial_survives : SurvivesInputClose ForkMaterial :=
  fun old words table => ⟨words (by decide) (by decide) old.input,
    words (by decide) (by decide) old.output,old.ends.same table (by decide) (by decide)⟩

theorem material_at_input_close_of_load (bss : BssFdStepSrc) (load : InputCloseMaterial)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400232) (chain : [0x403409] <+: callSites h) :
    ForkMaterial h s ∧ ctx.get .rdi = 3 :=
  claim_at_input_close bss forkMaterial_survives load inv src here pc chain

/-- The close wrapper preserves every BSS descriptor word and the contents of all
other ledger slots, whether its actual argument was valid or already closed. -/
theorem after_close_return_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {claim : List Edge → KernelState → Prop}
    {caller number : Nat}
    (pending : ∀ {g t v ctx}, Invariant installed g t v → SourceFacts g t → Here t ctx →
      ctx.RIP.toNat = 0x400232 → [caller] <+: callSites g → claim g t ∧ ((ctx.get .rdi).setWidth 32).toNat = number)
    (carry : ∀ {g h t s}, claim g t → Same (· = number) (pid1FdLedger g) (pid1FdLedger h) →
      (∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte t a) → claim h s)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400234) (chain : [caller] <+: callSites h) : claim h s := by
  obtain ⟨g,e,post,t,entry,v,cut,quiet,was,carries,cap,set,idle⟩ := setter_return inv src on (by rw [pc]; decide +kernel)
  obtain ⟨_,before⟩ := inv_at inv cut
  have earlier := src_at src cut
  have step := step_at inv cut
  obtain ⟨row, back⟩ := complete_row earlier.machine was carries v
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400232 := by
    have add : (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat := by rw [← back, ← cap]; rfl
    rw [pc] at add
    change _ + 2 = 0x400234 at add
    omega
  rw [ip] at row
  have num := row_number row (m := 3) (by decide +kernel)
  have nr : Engine.syscallNumber entry.context = 3 := BitVec.toNat_inj.mp num
  have calls := fdCallsAt before earlier
  have member : (Engine.syscallNumber entry.context).toNat ∈ [2,3,41,293] := by rw [num]; decide
  have phase : t.phase = .syscall entry := by
    rcases carries with ph | ⟨wait,ph⟩ | ⟨code,ph⟩
    · exact ph
    · exact (calls.notBlocked t entry wait was ph member).elim
    · exact (earlier.machine.pid1Ctx.not_interrupted was ph).elim
  have same (c : KernelData.PendingSyscall e.before.external pid1) : c.entry = entry := by
    obtain ⟨_,found,ph⟩ := pendingSyscall_lookup c
    cases Option.some.inj (found.symm.trans was)
    exact Task.Phase.syscall.inj (ph.symm.trans phase)
  have stack : callSites h = callSites g := cut ▸ callSites_quiet
    (fun y mem => by rcases List.mem_cons.mp mem with rfl | rest; exact quiet; exact (idle y rest).2)
  have here : Here e.before (Pid1Prov.savedIssueContext entry) := .inr ⟨t,entry,was,.inl phase,rfl⟩
  obtain ⟨mat,rd⟩ := pending before earlier here ip (stack ▸ chain)
  obtain ⟨c, fd⟩ := fdReply_of_complete earlier.machine calls step was carries member set
  obtain ⟨call,_,_,_,_,_,_,_,effect⟩ := fdReply_effect before earlier.machine step fd (agree before earlier)
  rw [same call] at effect
  have arg : ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = number := rd
  have closed := effect.closed num
  rw [arg] at closed
  have table : Same (· = number) (pid1FdLedger g) (pid1FdLedger (g ++ [e])) := by
    rcases closed with ⟨_,_,keep⟩ | ⟨_,_,keep⟩
    · exact fun n _ => keep n not_false
    · exact keep
  have shown := Control.activeContext on.1 on.2
  have bytes a tag := (idle_words bss inv src cut idle shown a tag).trans
    (bss before earlier step (fun i run sel => (quiet ⟨i,run,sel⟩).elim)
      (fun _ call _ _ => by rw [same call,nr]; decide) a tag)
  exact carry mat ((idle_ledger inv src cut idle shown) ▸ table) bytes

private theorem material_at_close_return (agree : SourceAgreement) (bss : BssFdStepSrc) {claim} (carry : SurvivesInputClose claim) (load : AtInputLoad claim)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400234) (chain : [0x403409] <+: callSites h) :
    claim h s := by
  apply after_close_return_of_agreement agree bss (number := 3) _ _ inv src on pc chain
  · intro g t v ctx prev past here ip caller
    obtain ⟨mat,di⟩ := claim_at_input_close bss carry load prev past here ip caller
    exact ⟨mat,by rw [di]; decide⟩
  · intro g h t s before table bytes
    exact carry before (fun range _ => wordAt_of_eq (fd_pipes range.1 range.2) bytes) table

private def afterInputClose : Row where
  anchors := [Span.at 0x400234 [0x403409]]
  live := [⟨0x40340e,0x403415,[]⟩]

private theorem afterClose_closed : afterInputClose.closed = true := by kept_closed afterInputClose

/-- Between the last pipe return and the fork, only the input write end is closed. -/
theorem after_input_close_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc)
    {claim} (carry : SurvivesInputClose claim) (load : AtInputLoad claim) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x403415) :
    claim h s := by
  have live : ∃ p ∈ afterInputClose.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,List.mem_singleton_self _,⟨by change 0x40340e ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x403415; rw [pc]; decide, List.nil_prefix⟩⟩
  obtain ⟨g,e,_,_,before,earlier,_,selected,step,⟨p,mem,lo,hi,chain⟩,_,ledger,kept⟩ :=
    wordRow_anchor bss afterClose_closed (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x400234 [0x403409] := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x400234 := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  apply carry.transport (material_at_close_return agree bss carry load before earlier selected ip chain) ledger
  intro a tag
  exact (kept a tag).trans (bss before earlier step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by cases eq) a tag)

theorem after_input_close_of_load (frame : Pid1FdsFrame) (bss : BssFdStepSrc)
    {claim} (carry : SurvivesInputClose claim) (load : AtInputLoad claim) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x403415) :
    claim h s :=
  after_input_close_of_agreement (agreesAt frame) bss carry load inv src on pc

theorem forkMaterialAtClose_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc)
    (load : InputCloseMaterial) : ForkMaterialAtClose :=
  fun inv src => after_input_close_of_agreement agree bss forkMaterial_survives load inv src

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources

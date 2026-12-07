import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ArmReadLoads
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ReadEndsLedger

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs Sub.Kept Sub.Pid1OpenSites
open Contracts.Attempt Census X86Proofs

set_option maxRecDepth 16000

/-- The selected descriptor lookup at a load that occurs in this history. -/
def ReaderAtPrefix (h : List Edge) (pc addr : BitVec 64) : Prop :=
  ∀ {pre x tail w}, h = pre ++ x :: tail → Invariant installed pre x.before w →
    Control.selected x.before → x.before.RIP = pc →
    ∃ f id, descriptorFile? x.before pid1 (memLoad x.before.external addr 32).toNat = some f ∧
      f.target = .pipe id

theorem ReaderAtPrefix.prefix {h outer : List Edge} {pc addr} (load : ReaderAtPrefix outer pc addr)
    (sub : h <+: outer) : ReaderAtPrefix h pc addr := by
  obtain ⟨suffix, rfl⟩ := sub
  intro pre x tail w cut inv selected rip
  exact load (tail := tail ++ suffix) (by rw [cut]; simp) inv selected rip

private def noFdCalls (r : Row) : Prop :=
  ∀ z ∈ Coverage.syscallRows, z.2 ∈ [2,3,41,293] →
    ∀ p ∈ r.live ++ r.anchors, ¬ (p.lo ≤ z.1 ∧ z.1 ≤ p.hi)

private theorem markerNoFd : noFdCalls markerFdRow := by unfold noFdCalls; decide +kernel
private theorem outputNoFd : noFdCalls outputFdRow := by unfold noFdCalls; decide +kernel
private theorem syscallReached : ∀ z ∈ Coverage.syscallRows, ReleasePC.reached z.1 = true := by decide +kernel

private theorem noReply {r : Row} (disjoint : noFdCalls r) {x : Edge} {pre : List Edge}
    (mi : MachineInv x.before) (stay : ∀ ctx, Here x.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan pre ctx p) : fdReply x = none := by
  cases decision : x.decision <;> try {simp [fdReply, decision]; done}
  simp only [fdReply, decision]
  split
  · cases saved : x.before.external.pendingSyscall? pid1 with
    | none => rfl
    | some call =>
      simp only [Option.bind_some]
      split
      · rename_i member
        obtain ⟨_, found, ph⟩ := pendingSyscall_lookup call
        obtain ⟨pc, rip, regs, _⟩ := Sub.Pid1Stack.measured_of_carries mi found (.inl ph)
        have same : (Pid1Prov.savedIssueContext call.entry).RIP = pc := by
          change call.entry.returnPoint.rip - 2 = pc
          rw [rip]
          exact BitVec.add_sub_cancel pc 2
        let z := (pc.toNat, (Engine.syscallNumber call.entry.context).toNat)
        have row : z ∈ Coverage.syscallRows := regs.row
        have reached : ReleasePC.reached pc.toNat = true := syscallReached z row
        obtain ⟨p, mem, lo, hi, _⟩  := stay (Pid1Prov.savedIssueContext call.entry) (.inr ⟨_,_,found,.inl ph,rfl⟩)
          (by rw [same]; exact reached)
        rw [same] at lo hi
        exact (disjoint z row member p mem ⟨lo,hi⟩).elim
      · rfl
  · rfl

private theorem ledger_skip {pre rest : List Edge} (skip : ∀ x ∈ rest, fdReply x = none) :
    pid1FdLedger (pre ++ rest) = pid1FdLedger pre := by
  induction rest generalizing pre with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (pre := pre ++ [x]) (fun y mem => skip y (by simp [mem]))
    simpa only [List.append_assoc, List.singleton_append] using
      tail.trans (pid1FdLedger_snoc_other (skip x List.mem_cons_self))

private theorem pipe_of_same_ledger {h h' s s' w w' n f id}
    (inv : Invariant installed h s w) (past : ∀ x ∈ h, MachineInv x.before)
    (old : Invariant installed h' s' w') (prefixPast : ∀ x ∈ h', MachineInv x.before)
    (same : pid1FdLedger h = pid1FdLedger h')
    (got : descriptorFile? s' pid1 n = some f) (target : f.target = .pipe id) :
    ∃ g, descriptorFile? s pid1 n = some g ∧ g.target = .pipe id := by
  have before := Sub.Pid1Table.ledgerAgrees_of_history old prefixPast
  have decomp := got
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at decomp
  obtain ⟨_, init, _, table, _, _, _⟩ := decomp
  obtain ⟨slot, held⟩ := before.ledger_of_held init table got
  obtain ⟨f', lookup, _, kept⟩ := before.held n slot held
  cases Option.some.inj (lookup.symm.trans got)
  obtain ⟨g, current, _, stayed⟩ := (Sub.Pid1Table.ledgerAgrees_of_history inv past).held n slot (same ▸ held)
  exact ⟨g, current, Sub.ChildReadEnds.pipe_of_targetKept stayed (Sub.ChildReadEnds.pipe_of_targetKept_back kept target)⟩

private theorem heldSince {h : List Edge} {r : Row} {pc addr : BitVec 64} (load : ReaderAtPrefix h pc addr)
    (disjoint : noFdCalls r) (reg : X86.Syntax.Reg.r15 ∈ r.regs)
    (anchorPc : ∀ {pre e}, r.Anchored pre e → e.before.RIP = pc)
    (pcCases : pc = 0x4038b9 ∨ pc = 0x403910)
    (addrPc : (if pc = 0x4038b9 then (0x451090 : BitVec 64) else 0x451088) = addr)
    {s w} {ctx : ThreadContext} (inv : Invariant installed h s w) (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (since : r.Since h s ctx.get) :
    ∃ f id, descriptorFile? s pid1 ((ctx.get .r15).setWidth 32).toNat = some f ∧ f.target = .pipe id := by
  obtain ⟨pre,e,_,rest,i,split,before,run,sel,anchor,regs,_,stay,_⟩ := since
  have ip := anchorPc anchor
  have earlier : ∀ {p x t}, pre = p ++ x :: t → Parts p x.before := fun {p x t} cut =>
    past (tail := t ++ e :: rest) (by rw [split,cut]; simp)
  obtain ⟨f,id,got,target⟩ := load split before sel ip
  have step := (CallSetup.last_segment (e := e) (split ▸ inv.reached)).1
  rw [run] at step
  have value := readerWord_loaded before (past split) earlier sel (ip ▸ pcCases) step
  rw [ip, addrPc] at value
  rw [regs _ reg, value]
  have skip : ∀ x ∈ e :: rest, fdReply x = none := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tailMem
    · simp [fdReply, run]
    · obtain ⟨p,t,cut⟩ := List.append_of_mem tailMem
      have full : h = (pre ++ e :: p) ++ x :: t := by rw [split,cut]; simp
      exact noReply disjoint (past full).machine (stay p x t cut)
  have machine {hist : List Edge} (facts : ∀ {p x t}, hist = p ++ x :: t → Parts p x.before) :
      ∀ x ∈ hist, MachineInv x.before := by
    intro x mem
    obtain ⟨_,_,cut⟩ := List.append_of_mem mem
    exact (facts cut).machine
  obtain ⟨g,atFd,onPipe⟩ := pipe_of_same_ledger inv (machine past) before (machine earlier)
    (split ▸ ledger_skip skip) got target
  exact ⟨g,id,atFd,onPipe⟩

/-- Between either load and its read syscall, the measured wrapper preserves the loaded
register and PID 1's descriptor ledger. This applies to the saved issuing context. -/
theorem armRead_descriptor_of_archivedLookups {h : List Edge} (marker : ReaderAtPrefix h 0x4038b9 0x451090)
    (output : ReaderAtPrefix h 0x403910 0x451088) {s w} {ctx : ThreadContext} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x4000ce)
    (chain : ∃ caller ∈ [0x4038d7,0x403954,0x405781], [caller] <+: callSites h) :
    ∃ f id, descriptorFile? s pid1 ((ctx.get .rdi).setWidth 32).toNat = some f ∧ f.target = .pipe id := by
  rw [armRead_arg1 inv parts past here pc chain]
  obtain ⟨caller, mem, top⟩ := chain
  have span : onSpan h ctx ⟨0x4000c0,0x4000d0,[caller]⟩ := by
    exact ⟨by change 0x4000c0 ≤ ctx.RIP.toNat; rw [pc]; decide,
      by change ctx.RIP.toNat ≤ 0x4000d0; rw [pc]; decide,top⟩
  have markerPc {pre e} : markerFdRow.Anchored pre e → e.before.RIP = 0x4038b9 := by
    rintro (⟨_,p,mem,lo,hi,_⟩ | ⟨_,mem,_⟩)
    · obtain rfl := List.mem_singleton.mp mem
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · cases mem
  have outputPc {pre e} : outputFdRow.Anchored pre e → e.before.RIP = 0x403910 := by
    rintro (⟨_,p,mem,lo,hi,_⟩ | ⟨_,mem,_⟩)
    · obtain rfl := List.mem_singleton.mp mem
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · cases mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact heldSince marker markerNoFd (by decide) markerPc (.inl rfl) rfl inv past
      (markerFd_since inv parts past ctx here ⟨_, by decide, span⟩)
  all_goals
    exact heldSince output outputNoFd (by decide) outputPc (.inr rfl) rfl inv past
      (outputFd_since inv parts past ctx here ⟨_, by decide, span⟩)

theorem armRead_descriptor_of_prefixLookups {h : List Edge} (frame : Pid1FdsFrame) (marker : ReaderAtPrefix h 0x4038b9 0x451090)
    (output : ReaderAtPrefix h 0x403910 0x451088) {s w} {ctx : ThreadContext} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x4000ce)
    (chain : ∃ caller ∈ [0x4038d7,0x403954,0x405781], [caller] <+: callSites h) :
    ∃ f id, descriptorFile? s pid1 ((ctx.get .rdi).setWidth 32).toNat = some f ∧ f.target = .pipe id :=
  armRead_descriptor_of_archivedLookups marker output inv parts past here pc chain

end ProvableZdr.Gate.Proof.Sub.HandlerWalks

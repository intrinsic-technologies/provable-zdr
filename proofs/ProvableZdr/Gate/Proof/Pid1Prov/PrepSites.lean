import ProvableZdr.Gate.Proof.Pid1Prov.TransferEdges
import ProvableZdr.Gate.Census.Prov.PrepConfigFrame
import ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser CallSetup Census.Prov Launch X86 X86Proofs

private def sites : List Nat :=
  [0x402c02,0x403360,0x4033f6,0x403403,0x4036ab] ++ prepIndexSites 0 ++ prepIndexSites 1 ++ prepIndexSites 13
    ++ formatIndexPairs.map Prod.fst

private inductive PrepSite (h : List Edge) (s : KernelState) : Prop where
  | other (out : s.RIP.toNat ∉ sites)
  | firstPipe (ip : s.RIP = 0x402c02) (base : s.regValue .rbx = 0x44e040)
  | format1 (st : Format1State h s)
  | format2 (st : Format2State h s)
  | wipe (failed : Bool) (st : WipeCloseState failed h s)
  | clock (st : ToClockState h s)

private theorem outsideList {pc : BitVec 64} {pcs : List (BitVec 64)} (mem : pc ∈ pcs)
    (disjoint : ∀ n ∈ pcs.map BitVec.toNat, n ∉ sites) : pc.toNat ∉ sites :=
  disjoint _ (List.mem_map_of_mem mem)

private theorem notSelected {s : KernelState} (on : Control.selected s) (c : KernelData.PendingSyscall s.external pid1) : False := by
  have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have user := on.2
  rw [task] at user
  simp [Cleanup.phase_of_pending c,Task.Phase.isUser] at user

private theorem beyond {pc : BitVec 64} (lo : 0x4066d0 ≤ pc.toNat) : pc.toNat ∉ sites := by
  intro mem
  have hi := (by decide +kernel : ∀ n ∈ sites, n < 0x4066d0) _ mem
  omega

private theorem memsetOff {s : KernelState} {dst count} (m : MemsetStage dst count s) : s.RIP.toNat ∉ sites := by
  apply beyond
  cases m <;> first | (rename_i ip; rw [ip]; decide) | (first | assumption | simp_all)

local macro "off_list " member:term : tactic =>
  `(tactic| exact .other (outsideList $member (by decide +kernel)))

set_option maxRecDepth 8192 in
private theorem atStage {h s} (on : Control.selected s) (prep : PrepStage h s) : PrepSite h s := by
  cases prep with
  | pipes p =>
    cases p with
    | prePipe1 _ _ pcs base _ _ _ _ _ _ =>
      by_cases seen : s.RIP.toNat ∈ sites
      · have eq := (by decide +kernel : ∀ n ∈ ([0x402bdf,0x402be7,0x402bee,0x402bf5,0x402bfa,0x402bfc,
            0x402c02,0x402c0c,0x402c13,0x402c16] : List Nat), n ∈ sites → n = 0x402c02)
          _ (List.mem_map_of_mem (f := BitVec.toNat) pcs) seen
        exact .firstPipe (BitVec.toNat_inj.mp eq) base
      · exact .other seen
    | inMemset1 _ _ st _ _ _ _ _ | inMemset2 _ _ st _ _ _ _ _ => exact .other (memsetOff st)
    | inPipe2Pre _ _ _ st _ _ => off_list st.pc
    | inPipe2Pending _ _ pend _ => obtain ⟨c,_⟩ := pend.call; exact (notSelected on c).elim
    | inPipe2Ret _ _ _ pc _ _ _ _ _ => exact .other (by rw [pc]; decide +kernel)
    | postPipe which _ _ _ _ _ body => cases which <;> off_list body.1
  | format f => cases f with | f1 st => exact .format1 st | f2 st => exact .format2 st
  | writeSetup st => off_list st.inPCs
  | inWritePre _ _ ex => obtain ⟨_,_,_,_,_,_,_,st,_⟩ := ex; off_list st.pc
  | inWritePending _ ex => obtain ⟨_,_,_,_,pend⟩ := ex; obtain ⟨c,_⟩ := pend.call; exact (notSelected on c).elim
  | inWriteRet _ _ _ pc _ _ _ _ _ _ => exact .other (by rw [pc]; decide +kernel)
  | postWrite _ st => off_list st.inPCs
  | wipeClose failed st => exact .wipe failed st
  | inClosePre _ _ ex => obtain ⟨_,_,_,_,_,st,_⟩ := ex; off_list st.pc
  | inClosePending _ ex => obtain ⟨_,_,_,pend⟩ := ex; obtain ⟨c,_⟩ := pend.call; exact (notSelected on c).elim
  | inCloseRet _ _ pc _ _ _ => exact .other (by rw [pc]; decide +kernel)
  | toClock st => exact .clock st

set_option maxRecDepth 8192 in
private theorem atPrep {h s} (on : Control.selected s) (prep : PrepInv h s) : PrepSite h s := by
  have ctx := Control.activeContext on.1 on.2
  cases prep with
  | withChild _ _ _ none =>
    exact .other (fun m => none _ ctx ((by decide +kernel : ∀ n ∈ sites, n ∈ bodyTrackedPCs) _ m))
  | outside _ _ none => exact .other (fun m => none _ ctx ((by decide +kernel : ∀ n ∈ sites, n ∈ allTrackedPCs) _ m))
  | inRbxPre _ _ _ st => exact .other ((by decide +kernel : ∀ n ∈ rbxPrePCs, n ∉ sites) _ st.1)
  | inRbxBody _ st => exact .other ((by decide +kernel : ∀ n ∈ rbxBodyPCs, n ∉ sites) _ st.inPCs)
  | inPrep st => exact atStage on st
  | atClockEntry _ _ pc _ => exact .other (by rw [pc]; decide +kernel)

/-- The load of the stdin writer occurs in the second formatting stage, while
the first pipe's descriptor word and write end still agree. -/
theorem format2_at_stdin_load {h s} (prep : PrepInv h s) (on : Control.selected s)
    (pc : s.RIP = 0x403360) : Format2State h s := by
  cases atPrep on prep with
  | other none => exact (none (by rw [pc]; decide +kernel)).elim
  | firstPipe ip _ => rw [pc] at ip; contradiction
  | format1 st | wipe _ st | clock st =>
    have mem := List.mem_map_of_mem (f := BitVec.toNat) st.inPCs
    rw [pc] at mem; exact ((by decide +kernel : (0x403360 : Nat) ∉ _) mem).elim
  | format2 st => exact st

private theorem atClockRead {h s} (where_ : PrepSite h s) (pc : s.RIP = 0x4036ab) : StartingPost h := by
  cases where_ with
  | other none => exact (none (by rw [pc]; decide +kernel)).elim
  | firstPipe ip _ => rw [pc] at ip; contradiction
  | format1 st | format2 st | wipe _ st =>
    have mem := List.mem_map_of_mem (f := BitVec.toNat) st.inPCs
    rw [pc] at mem; exact ((by decide +kernel : (0x4036ab : Nat) ∉ _) mem).elim
  | clock st => exact st.post

private theorem atCloseBranch {h s} (where_ : PrepSite h s) (pc : s.RIP = 0x403403) :
    (StatusFlags.ofRFLAGS s.RFLAGS).SF = false := by
  cases where_ with
  | other none => exact (none (by rw [pc]; decide +kernel)).elim
  | firstPipe ip _ => rw [pc] at ip; contradiction
  | format1 st | format2 st | clock st =>
    have mem := List.mem_map_of_mem (f := BitVec.toNat) st.inPCs
    rw [pc] at mem; exact ((by decide +kernel : (0x403403 : Nat) ∉ _) mem).elim
  | wipe _ st => exact st.h403 pc

private theorem boundAt {s : KernelState} {pcs : List (BitVec 64)} {i : Fin 16}
    (site : s.RIP ∈ pcs) (unique : ∀ n ∈ pcs.map BitVec.toNat, ∀ r : Fin 16, n ∈ prepIndexSites r.val → r = i)
    (bound : s.RIP.toNat ∈ prepIndexSites i.val → (WriteCensus.gpr64 s i).toNat ≤ 0x3fe) :
    ∀ r : Fin 16, s.RIP.toNat ∈ prepIndexSites r.val → (WriteCensus.gpr64 s r).toNat ≤ 0x3fe := by
  intro r mem
  obtain rfl := unique _ (List.mem_map_of_mem site) r mem
  exact bound mem

private theorem mappedPC {pc : BitVec 64} {pcs : List (BitVec 64)} {sites : List Nat}
    (mem : pc.toNat ∈ sites) (sub : ∀ n ∈ sites, n ∈ pcs.map BitVec.toNat) : pc ∈ pcs := by
  obtain ⟨p,atP,eq⟩ := List.mem_map.mp (sub _ mem)
  exact BitVec.toNat_inj.mp eq ▸ atP

set_option maxRecDepth 8192 in
/-- The actual preparation stage supplies the concrete index at every formatting or
wipe store and the session register at the two descriptor stores. -/
theorem prepStoreInputs_of_table {h s} (prep : PrepInv h s) (on : Control.selected s) : PrepStoreInputs s := by
  cases atPrep on prep with
  | other outside =>
    exact ⟨fun m => (outside ((by decide +kernel : ∀ n ∈ [0x402c02,0x4033f6], n ∈ sites) _ m)).elim,
      fun r m => (outside ((by decide +kernel : ∀ r : Fin 16, ∀ n ∈ prepIndexSites r.val, n ∈ sites) r _ m)).elim⟩
  | firstPipe ip base =>
    have loc : s.RIP.toNat = 0x402c02 := by rw [ip]; rfl
    exact ⟨fun _ => base,fun r m => ((by decide +kernel : ∀ r : Fin 16, 0x402c02 ∉ prepIndexSites r.val) r (loc ▸ m)).elim⟩
  | format1 st =>
    refine ⟨fun _ => st.rbx,boundAt (i := 1) st.inPCs (by decide +kernel) ?_⟩
    intro mem
    have le := (st.hrcxBody (mappedPC mem (by decide +kernel))).1
    change (s.regValue .rcx).toNat ≤ 0x3fe; omega
  | format2 st =>
    refine ⟨fun _ => st.rbx,boundAt (i := 13) st.inPCs (by decide +kernel) ?_⟩
    exact fun mem => Nat.le_of_lt (st.hr13Lt (mappedPC mem (by decide +kernel)))
  | wipe _ st =>
    refine ⟨fun _ => st.rbx,boundAt (i := 0) st.inPCs (by decide +kernel) ?_⟩
    exact fun mem => Nat.le_of_lt (st.hloop (mappedPC mem (by decide +kernel))).1
  | clock st =>
    have here := List.mem_map_of_mem (f := BitVec.toNat) st.inPCs
    constructor
    · intro session
      exact ((show ∀ n ∈ [0x40340e,0x403411,0x403415,0x4036a8,0x4036ab,0x4036b3,0x4036b7,0x4036bb,0x4036c7,0x4036d3],
        n ∉ [0x402c02,0x4033f6] by decide +kernel) _ here session).elim
    · intro r indexed
      exact ((show ∀ n ∈ [0x40340e,0x403411,0x403415,0x4036a8,0x4036ab,0x4036b3,0x4036b7,0x4036bb,0x4036c7,0x4036d3],
        ∀ r : Fin 16, n ∉ prepIndexSites r.val by decide +kernel) _ here r indexed).elim

def formatIndexReg (pc : Nat) : X86.Syntax.Reg :=
  if pc = 0x402cd7 ∨ pc = 0x402d01 then .rcx else .r13

/-- Bounds before the instruction transferring control to a formatting store. -/
theorem formatIndex_of_prep {h s p} (prep : PrepInv h s) (on : Control.selected s)
    (member : p ∈ formatIndexPairs) (ip : s.RIP.toNat = p.1) :
    (s.regValue (formatIndexReg p.2)).toNat ≤ 0x3fe := by
  have inside : s.RIP.toNat ∈ sites := ip ▸ List.mem_append_right _ (List.mem_map_of_mem member)
  have atPC {pcs : List (BitVec 64)} (m : p.1 ∈ pcs.map BitVec.toNat) : s.RIP ∈ pcs := by
    obtain ⟨v, mem, eq⟩ := List.mem_map.mp m
    exact BitVec.toNat_inj.mp (ip.trans eq.symm) ▸ mem
  cases atPrep on prep with
  | other out => exact (out inside).elim
  | firstPipe loc _ =>
    rw [loc] at ip
    exact ((by decide : ∀ q ∈ formatIndexPairs, (0x402c02 : Nat) ≠ q.1) _ member ip).elim
  | wipe failed st | clock st =>
    have pcs := List.mem_map_of_mem (f := BitVec.toNat) st.inPCs
    rw [ip] at pcs
    first
    | exact ((by decide +kernel : ∀ q ∈ formatIndexPairs, q.1 ∉ _) _ member pcs).elim
    | cases failed <;> exact ((by decide +kernel : ∀ q ∈ formatIndexPairs, q.1 ∉ _) _ member pcs).elim
  | format1 st =>
    have pcs := List.mem_map_of_mem (f := BitVec.toNat) st.inPCs
    simp only [formatIndexPairs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp at ip; rw [ip] at pcs
    all_goals try exact ((by decide +kernel : ¬ _) pcs).elim
    · change (s.regValue .r13).toNat ≤ _
      rw [st.hr13Pre (by omega)]; decide
    all_goals
      change (s.regValue .rcx).toNat ≤ _
      have le := (st.hrcxBody (atPC (by decide))).1
      omega
  | format2 st =>
    have pcs := List.mem_map_of_mem (f := BitVec.toNat) st.inPCs
    simp only [formatIndexPairs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp at ip; rw [ip] at pcs
    all_goals try exact ((by decide +kernel : ¬ _) pcs).elim
    all_goals change (s.regValue .r13).toNat ≤ _
    · exact (st.hcb (atPC (by decide))).2
    · exact Nat.le_of_lt (st.hr13Lt (atPC (by decide)))
    · exact st.hr13Le (atPC (by decide))

/-- Each of the 151 listed preparation instructions after the request store preserves both CONFIG words. -/
theorem prepRun_configByte_of_table {h s w i u es} (inv : Invariant installed h s w) (prep : PrepInv h s)
    (on : Control.selected s) (site : s.RIP.toNat ∈ prepPCs) (later : s.RIP.toNat ≠ 0x402bdf)
    (ran : Engine.step P s (.run i) = .next u es) {addr} (watched : configByte addr) :
    Control.gateByte u addr = Control.gateByte s addr :=
  prep_config_gateByte inv on site later (prepStoreInputs_of_table prep on) ran watched

/-- Instructions in either preparation memset, including its RET, preserve the
spilled pointer and the configured offset. -/
theorem prepMemset_configByte_of_table {h s w i u es dst count ret rbx r12 r13 r14 r15}
    (inv : Invariant installed h s w) (solo : CryptoBridge.Solo pid1 s)
    (which : dst = 0x5510f5 ∧ count = 0x361d ∨ dst = 0x447bb0 ∧ count = 0x3fe)
    (stage : MemsetStage dst count s) (regs : MemsetCalleeRegs s rbx r12 r13 r14 r15) (slot : SlotWord s ret)
    (ran : Engine.step P s (.run i) = .next u es) {addr} (watched : configByte addr) :
    Control.gateByte u addr = Control.gateByte s addr := by
  have limits : dst+count < 2^64 ∧ (∀ j < 8, 0x4479c8+j < dst ∨ dst+count ≤ 0x4479c8+j) ∧
      (addr < dst ∨ dst+count ≤ addr) := by
    unfold configByte at watched
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> refine ⟨by decide,?_,by omega⟩ <;> intro j small <;> omega
  rcases memset_run_step inv solo limits.1 limits.2.1 stage regs slot ran with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,frame⟩ | ⟨_,_,_,_,_,_,_,_,same,_⟩
  · exact frame addr limits.2.2
  · simp only [Control.gateByte,same]

/-- The monitor is starting on the visit that reads CONFIG. The preceding sign test
on the loaded writer descriptor cannot jump to the XOR at 0x4036a8. -/
theorem prepJoinChecks_of_table {h s} (prep : PrepInv h s) (on : Control.selected s) :
    (s.RIP = 0x4036ab → StartingPost h) ∧ (s.RIP = 0x403403 → (StatusFlags.ofRFLAGS s.RFLAGS).SF = false) :=
  ⟨atClockRead (atPrep on prep),atCloseBranch (atPrep on prep)⟩

end ProvableZdr.Gate.Proof.Pid1Prov

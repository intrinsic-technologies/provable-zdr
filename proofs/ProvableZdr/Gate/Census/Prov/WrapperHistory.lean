import ProvableZdr.Gate.Census.Prov.WrapperTable
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Contracts.Coverage.StackOwn
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax CallSetup

def wrapperEntryPC (b : Nat × List Instruction) : BitVec 64 :=
  BitVec.ofNat 64 ((b.2[0]?.map Instruction.pc).getD b.1)

private def blockPath (b : Nat × List Instruction) : InstructionPath :=
  ⟨fun j => BitVec.ofNat 64 ((b.2[j]?.map Instruction.pc).getD b.1), b.2.length⟩

def ProtectedSetup (b : Nat × List Instruction) : Prop :=
  ∀ j : Fin b.2.length,
    let p := blockPath b
    pathInteriorClear (p.pc j.val).toNat (p.pc (j.val+1)).toNat = true ∧
    (p.pc (j.val+1)).toNat ∉ ReleasePC.repeatString ∧ (p.pc (j.val+1)).toNat ≠ 0x400000 ∧
    gateKeepsFrames (p.pc j.val).toNat = true

instance (b) : Decidable (ProtectedSetup b) := by unfold ProtectedSetup; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem paths : Wrappers.blocks.all (fun b => decide (ProtectedSetup b)) = true := by decide +kernel

/-- The entrance context was visible either at the current endpoint or at the
source of an actual earlier edge. Its history is available to a caller proof. -/
def WrapperEntrance (h : List Edge) (s : KernelState) (pc : BitVec 64)
    (pre : List Edge) (t : KernelState) (ctx : ThreadContext) : Prop :=
  ((pre = h ∧ t = s) ∨ ∃ e tail, h = pre ++ e :: tail ∧ t = e.before) ∧
    Control.scrubContext t = some ctx ∧ ctx.RIP = pc

private theorem WrapperEntrance.snoc {h pc pre t ctx} {e : Edge}
    (atEntry : WrapperEntrance h e.before pc pre t ctx) :
    WrapperEntrance (h ++ [e]) e.after pc pre t ctx := by
  obtain ⟨now | old, vis, ip⟩ := atEntry
  · obtain ⟨rfl, rfl⟩ := now
    exact ⟨.inr ⟨e, [], rfl, rfl⟩, vis, ip⟩
  · obtain ⟨first, tail, rfl, rfl⟩ := old
    exact ⟨.inr ⟨first, tail ++ [e], by simp, rfl⟩, vis, ip⟩

private def regsAt (b : Nat × List Instruction) (k : Nat) : SymbolicRegs :=
  (b.2.take k).foldl (fun rs op => op.apply rs) OperandValue.input

set_option maxRecDepth 4096 in
/-- Recover every register from the *actual* entrance context of a measured
wrapper. Archived decisions can interleave a child or park PID 1 during the
prefix. A quiet decision preserves the same visible context. -/
private theorem registersAt {b} (good : ProtectedSetup b) (certified : ∀ op ∈ b.2, op.Certified) {h s w}
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) {k : Nat} (bound : k ≤ b.2.length)
    {ctx : ThreadContext} (vis : Control.scrubContext s = some ctx)
    (ip : ctx.RIP = (blockPath b).pc k) :
    ∃ pre t start, WrapperEntrance h s ((blockPath b).pc 0) pre t start ∧ callStack h = callStack pre ∧
      ∀ r, ctx.get r = ((regsAt b k) r).eval start.get := by
  have reach := inv.reached
  induction reach generalizing k ctx w with
  | boot ok loaded =>
    cases k with
    | zero => exact ⟨_, _, ctx, ⟨.inl ⟨rfl,rfl⟩,vis,ip⟩, rfl, fun _ => rfl⟩
    | succ j =>
      have first := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry
        (boot_pid1_process loaded).2 ctx vis
      exact ((good ⟨j,by omega⟩).2.2.1 (congrArg BitVec.toNat (ip.symm.trans first))).elim
  | @snoc h s d u es _ step ih =>
    cases k with
    | zero => exact ⟨_, _, ctx, ⟨.inl ⟨rfl,rfl⟩,vis,ip⟩, rfl, fun _ => rfl⟩
    | succ j =>
      let e : Edge := ⟨s,d,u,es⟩
      let idx : Fin b.2.length := ⟨j,by omega⟩
      obtain ⟨cursor,source⟩ := inv.prefix h.length e (by simp [e])
      have prior : Invariant installed h s cursor := by simpa using source
      have earlier : PriorTransfers h := by
        intro pre a tail eq
        exact past (pre := pre) (post := tail ++ [e]) (by simp [eq,e])
      have archive : ∀ a ∈ h, MachineInv a.before := fun a mem => machines a (List.mem_append_left _ mem)
      have arrival : (blockPath b).arrival e j := by
        apply Classical.byContradiction
        intro bad
        exact past.noExceptional (p := blockPath b) inv (fun j => (good j).1) (fun j => (good j).2.1)
          ⟨h, e, [], cursor, rfl, prior, idx, ⟨ctx,vis,ip⟩, bad⟩
      rcases arrival with ⟨quiet,before,found,pos⟩ | ⟨ran,_⟩
      · have same := idle_keeps_scrub Receive.pid1VisibleKept_closed prior
          (machines e (by simp [e])) step quiet found
        obtain rfl := Option.some.inj (same.symm.trans vis)
        obtain ⟨pre,t,start,entered,stack,values⟩ := ih prior earlier archive bound found pos
        exact ⟨pre,t,start,entered.snoc (e := e),
          by rw [callStack_snoc, Coverage.stackChange_of_peer quiet]; exact stack,values⟩
      · obtain ⟨⟨i,eq⟩,sel,pc⟩ := Receive.parent_run ran
        change d = .run i at eq
        subst d
        have old := Control.activeContext sel.1 sel.2
        obtain ⟨pre,t,start,entered,stack,values⟩ := ih prior earlier archive (k := j) (by omega) old pc
        have small : j < b.2.length := by omega
        let op := b.2[j]'small
        have cert := certified op (List.getElem_mem idx.isLt)
        have pred : s.RIP = BitVec.ofNat 64 op.pc := by
          change s.RIP = (blockPath b).pc j at pc
          simpa only [blockPath, List.getElem?_eq_getElem small, Option.map_some, Option.getD_some, op] using pc
        have row := (cert.2 prior sel pred step).1
        have selected : Control.selected u := ⟨row.current.trans sel.1, row.task ▸ sel.2⟩
        have captured := Option.some.inj ((Control.activeContext selected.1 selected.2).symm.trans vis)
        subst ctx
        have advanced := (op.run cert prior sel pred (rs := regsAt b j) (input := start.get) values step).2
        have kept : gateKeepsFrames s.RIP.toNat = true := pc ▸ (good idx).2.2.2
        refine ⟨pre,t,start,entered.snoc (e := ⟨s,.run i,u,es⟩),
          by rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s,.run i,u,es⟩) kept]; exact stack,?_⟩
        intro r
        change u.regValue r = _
        simpa only [regsAt, List.take_succ_eq_append_getElem small, List.foldl_append,
          List.foldl_cons, List.foldl_nil] using advanced r

/-- Replay a certified argument setup on the actual visible PID-1 context. -/
theorem registersFromSetup {b} (good : ProtectedSetup b) (certified : ∀ op ∈ b.2, op.Certified) {h s w}
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s)
    (pc : s.RIP.toNat = b.1) :
    ∃ pre t start, WrapperEntrance h s (wrapperEntryPC b) pre t start ∧ callStack h = callStack pre ∧
      Matches (b.2.foldl (fun rs op => op.apply rs) OperandValue.input) start.get s := by
  have ip : s.RIP = (blockPath b).pc b.2.length := by simp [blockPath, ← pc]
  obtain ⟨pre,t,start,entered,stack,values⟩ := registersAt good certified inv past machines (Nat.le_refl _)
    (Control.activeContext on.1 on.2) ip
  refine ⟨pre,t,start,entered,stack,fun r => ?_⟩
  have reg : (ThreadContext.capture s).get r = s.regValue r := by cases r <;> rfl
  simpa only [regsAt,List.take_length,reg] using values r

/-- All measured wrappers preserve their call stack and carry the registers
computed from their actual entrance through issue. -/
theorem registersAtIssueWithStack {b} (listed : b ∈ Wrappers.blocks) {h s w}
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s)
    (pc : s.RIP.toNat = b.1) :
    ∃ pre t start, WrapperEntrance h s (wrapperEntryPC b) pre t start ∧ callStack h = callStack pre ∧
      Matches (b.2.foldl (fun rs op => op.apply rs) OperandValue.input) start.get s :=
  registersFromSetup (of_decide_eq_true (List.all_eq_true.mp paths _ listed))
    (Wrappers.certified b listed) inv past machines on pc

theorem registersAtIssue {b} (listed : b ∈ Wrappers.blocks) {h s w}
    (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s)
    (pc : s.RIP.toNat = b.1) :
    ∃ pre t start, WrapperEntrance h s (wrapperEntryPC b) pre t start ∧
      Matches (b.2.foldl (fun rs op => op.apply rs) OperandValue.input) start.get s := by
  obtain ⟨pre,t,start,entered,_,values⟩ := registersAtIssueWithStack listed inv past machines on pc
  exact ⟨pre,t,start,entered,values⟩

end ProvableZdr.Gate.Proof.Census.Prov

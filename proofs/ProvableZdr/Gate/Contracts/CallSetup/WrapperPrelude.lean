import ProvableZdr.Gate.Contracts.CallSetup.ForkPrelude
import ProvableZdr.Gate.Contracts.CallSetup.SyscallTransfers
import ProvableZdr.Gate.Contracts.CallSetup.DirectCallArrival

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess CryptoBridge

/-- The wrapper ends at a measured near RET inside the gate text. -/
def WrapperRetSite (pc : BitVec 64) : Prop :=
  0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) = 0xc3

/-- A wrapper's measured register-only prologue. Each instruction preserves
the stack and kernel data, and the last instruction supplies the syscall number. -/
structure SyscallPrelude where
  entry : BitVec 64
  issue : BitVec 64
  number : BitVec 64
  numberFits : (number.setWidth 32).setWidth 64 = number
  sites : List (BitVec 64)
  begins : entry ∈ sites
  distinct : entry ≠ issue
  measured : issue ∈ syscallPCs
  retSite : WrapperRetSite (issue + 2)
  frame : ∀ p ∈ sites, ∃ next, (next ∈ sites ∨ next = issue) ∧ StackNeutralInstruction p next
  syscallNumber : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP ∈ sites →
    Engine.step P s (.run i) = .next u es → u.RIP = issue → u.regValue .rax = number

private def atPrelude (p : SyscallPrelude) (f : CallFrame) (s : KernelState) : Prop :=
  ∃ ctx, Control.scrubContext s = some ctx ∧ (ctx.RIP ∈ p.sites ∨ ctx.RIP = p.issue) ∧
    ctx.get .rsp = f.slot ∧ SlotSaved s f ∧ (ctx.RIP = p.issue → ctx.get .rax = p.number)

/-- The two observations required on interleaved edges with no PID-1 user
instruction. This permits a child to run and PID 1 to be parked. -/
def WrapperPeer (f : CallFrame) (e : Edge) : Prop :=
  parentInstruction e = none → Control.scrubContext e.after = Control.scrubContext e.before ∧
    (SlotSaved e.before f → SlotSaved e.after f)

private theorem prelude_path {p f s mid t} (path : DispatcherPath s mid t)
    (source : ∀ e ∈ mid, ∃ h, Control.MachineControl h e.before)
    (start : atPrelude p f s) (first : ∀ e ∈ mid, parentInstruction e ≠ some p.issue)
    (peer : ∀ e ∈ mid, WrapperPeer f e) : atPrelude p f t := by
  induction path with
  | nil => exact start
  | @cons s d u es rest t step _ _ ih =>
    let e : Edge := ⟨s,d,u,es⟩
    apply ih (fun e mem => source e (List.mem_cons_of_mem _ mem)) _
      (fun e mem => first e (List.mem_cons_of_mem _ mem)) (fun e mem => peer e (List.mem_cons_of_mem _ mem))
    obtain ⟨ctx,found,here,sp,old,nr⟩ := start
    cases record : parentInstruction e with
    | none =>
      obtain ⟨same,keep⟩ := peer e List.mem_cons_self record
      exact ⟨ctx,same.trans found,here,sp,keep old,nr⟩
    | some addr =>
      cases d <;> try contradiction
      case run i =>
        simp only [e,parentInstruction] at record
        split at record <;> try contradiction
        rename_i yes
        obtain ⟨cur,user⟩ := Bool.and_eq_true_iff.mp yes
        have sel : Control.selected s := ⟨beq_iff_eq.mp cur,user⟩
        cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans found)
        have actual : parentInstruction e = some s.RIP := by simp [e,parentInstruction,yes]
        have hp : s.RIP ∈ p.sites := here.resolve_right (fun eq => first e List.mem_cons_self (eq ▸ actual))
        obtain ⟨next,within,cert⟩ := p.frame _ hp
        obtain ⟨_,mach⟩ := source e List.mem_cons_self
        obtain ⟨ip,rsp,ext⟩ := cert.frame mach sel rfl step
        have selected : Control.selected u := by simpa only [Control.selected,ext] using sel
        refine ⟨_,Control.activeContext selected.1 selected.2,(show u.RIP ∈ p.sites ∨ u.RIP = p.issue from ip ▸ within),rsp.trans sp,?_,p.syscallNumber mach sel hp step⟩
        intro j hj
        simpa only [Control.gateByte,ext] using old j hj

/-- Start at a measured direct CALL and follow a possibly interleaved
register-only wrapper to its first SYSCALL. The saved pending entry records
the wrapper number, continuation PC and original word location. -/
theorem call_to_syscall_context (p : SyscallPrelude) {h s i u mid t w j v es}
    (inv : Invariant installed (h ++ ⟨s,.run i,u,[]⟩ :: mid) t w)
    (sel : Control.selected s) (call : Ordinary pid1 s i u)
    (direct : gateCallLength s.RIP.toNat = some 5) (target : relativeBranchAt s.RIP.toNat = some p.entry)
    (lo : 0x408000 ≤ (pushAddr s).toNat) (hi : (pushAddr s).toNat + 8 ≤ 0x554728)
    (first : ∀ e ∈ mid, parentInstruction e ≠ some p.issue)
    (peer : ∀ e ∈ mid, WrapperPeer ⟨⟨s,.run i,u,[]⟩,5⟩ e)
    (user : Control.selected t) (atIssue : t.RIP = p.issue)
    (issue : Engine.step P t (.run j) = .next v es) :
    let f : CallFrame := ⟨⟨s,.run i,u,[]⟩,5⟩
    ∃ task entry, v.external.current = some pid1 ∧ v.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      entry.context.get .rsp = f.slot ∧ Engine.syscallNumber entry.context = p.number ∧
      entry.returnPoint.rip = p.issue + 2 ∧ SlotSaved v f := by
  let e : Edge := ⟨s,.run i,u,[]⟩
  let f : CallFrame := ⟨e,5⟩
  obtain ⟨_,arch⟩ := inv.prefix h.length e (by simp [e])
  have m : Control.MachineControl h s := by simpa [e] using arch.endpoint.refined.machine
  obtain ⟨row,_,atPC,len⟩ := gateCallSite_of_length direct
  obtain ⟨_,_,tables,_⟩ := row.push m sel atPC call.step
  have selU : Control.selected u := ⟨(tables.project KernelData.current (fun _ _ => rfl)).trans sel.1,
    (tables.project (fun k => k.task? pid1) (fun _ _ => rfl)) ▸ sel.2⟩
  have ctxU := Control.activeContext selU.1 selU.2
  have got := (direct_call_target m sel direct call.step (target := u.RIP) ⟨_,ctxU,rfl⟩).2.2
  have entered := Option.some.inj (got.symm.trans target)
  obtain ⟨_,saved,rsp⟩ := row.live m sel atPC call lo hi
  rw [len] at saved rsp
  have start : atPrelude p f u := ⟨_,ctxU,.inl (show u.RIP ∈ p.sites from entered ▸ p.begins),rsp,saved,fun same =>
    (p.distinct (entered.symm.trans same)).elim⟩
  have sources (edge) (member : edge ∈ mid) : ∃ past, Control.MachineControl past edge.before := by
    obtain ⟨pre,post,split⟩ := List.append_of_mem member
    let before := h ++ e :: pre
    have hist : h ++ e :: mid = before ++ edge :: post := by simp [before,split]
    obtain ⟨_,src⟩ := inv.prefix before.length edge (by change (h ++ e :: mid)[before.length]? = some edge; rw [hist]; simp)
    exact ⟨_,src.endpoint.refined.machine⟩
  obtain ⟨ctx,found,_,stack,old,nr⟩ := prelude_path (last_segment (e := e) inv.reached).2 sources start first peer
  cases Option.some.inj ((Control.activeContext user.1 user.2).symm.trans found)
  obtain ⟨task,entry,cur,look,ph,sp,rax,ret,_,keep⟩ := syscall_issues_context inv.endpoint.refined.machine user (atIssue ▸ p.measured) issue
  refine ⟨task,entry,cur,look,ph,sp.trans stack,?_,?_,keep f old⟩
  · unfold Engine.syscallNumber
    have actual : t.regValue .rax = p.number := nr atIssue
    rw [rax,actual]
    exact p.numberFits
  · rw [ret,atIssue]
    rfl

end ProvableZdr.Gate.Proof.CallSetup

import ProvableZdr.Gate.Contracts.Reply.IssuedWrite
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Contracts.Reply Proof.CallSetup LinuxUser

/-- The actual instruction behind a PID-1 completion belongs to the site
which observes it, even after a blocking reply and interleaved retries.
The row describes the observed call's number and arguments. -/
theorem site_call_origin {h w} {e : Edge} {c : Call}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (call : e.call = some c) (parent : c.tid = pid1)
    (introduced : ∀ {entry pre issue delay}, EntryInterval h entry pre issue delay →
      ∃ pc, parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2) :
    ∃ pre issue delay prior pc, h = pre ++ issue :: delay ∧ Invariant installed pre issue.before prior ∧
      siteAt pre issue.before = siteAt h e.before ∧ parentInstruction issue = some pc ∧
      Control.selected issue.before ∧ issue.before.RIP = pc ∧ Coverage.Pid1CallRegisters pc c.nr c.args := by
  suffices ∃ entry, SavedEntry e.before entry ∧ c.nr = (Engine.syscallNumber entry.context).toNat ∧
      c.args = Engine.syscallArguments entry.context by
    obtain ⟨entry,held,num,args⟩ := this
    obtain ⟨pre,issue,delay,span⟩ := entry_interval inv.reached held
    obtain ⟨cursor,arch⟩ := inv.prefix pre.length issue (by simp [span.split])
    have source : Invariant installed pre issue.before cursor := by simpa [span.split] using arch
    obtain ⟨pc,instr,ret⟩ := introduced span
    obtain ⟨_,_,active,ip⟩ := parentInstruction_source instr
    have measured : Coverage.MeasuredEntry entry := by
      obtain ⟨task,lookup,pending | ⟨wait,blocked⟩⟩ := held
      · first | exact mi.pid1Ctx.pending lookup pending
              | simpa only [pending] using mi.pid1Ctx task lookup
      · first | exact mi.pid1Ctx.blocked lookup blocked
              | simpa only [blocked] using mi.pid1Ctx task lookup
    obtain ⟨other,ret',registers,_⟩ := measured
    have same : pc = other := by
      have eq := congrArg (fun x : BitVec 64 => x - 2) (ret.symm.trans ret')
      change pc + 2 - 2 = other + 2 - 2 at eq
      simpa only [BitVec.add_sub_cancel] using eq
    rw [← same,← num,← args] at registers
    exact ⟨pre,issue,delay,cursor,pc,span.split,source,(span.site_while_saved held).symm,
      instr,active,ip,registers⟩
  cases dec : e.decision with
  | reply a =>
    obtain ⟨ref,_,num,args,_⟩ := Contracts.Attempt.call_reply dec call
    obtain ⟨found,ph,_⟩ := Contracts.Attempt.ref_task ref
    exact ⟨_,⟨ref.task,parent ▸ found,.inl ph⟩,num,args⟩
  | resume tid a =>
    obtain ⟨who,t,entry,wait,found,ph,num,args,_⟩ := Contracts.Attempt.call_resume dec call
    exact ⟨_,⟨t,(who.symm.trans parent) ▸ found,.inr ⟨wait,ph⟩⟩,num,args⟩
  | _ => simp [Edge.call,dec] at call

end ProvableZdr.Gate.Contracts.Wire

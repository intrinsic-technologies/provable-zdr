import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open LinuxUserProofs.Bridge Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The shift by six defines ZF. It is the only flag read by either block-count branch. -/
def sizeFlag : StatusFlag → Prop | .ZF => True | _ => False

theorem sizeBranch {e : Edge} {h ret state initial args tick pc f g n m len off}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    {cc : BitVec 4} (reads : ∀ flag ∈ (AesGcm.DirectBranch.conditional cc).flags, sizeFlag flag)
    (base : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick pc sizeFlag)
    (row : GuardOp.Registered HkdfBody.table pc (.branch (.conditional cc) len off)) :
    PairedPrefix HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) sizeFlag := by
  have bound : (branchTarget pc len off).toNat < 2^32 := row.operands.1
  obtain ⟨row,found,rules,rg,kg,raw,kern,safe,sz⟩ := row.row
  apply PairedPrefix.extend src base.paired (Nat.le_succ _)
  intro j r p k here lo hi ready i
  obtain rfl : j = tick := by omega
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  let op := AesGcm.DirectBranch.conditional cc
  have ip := cur.fullCPU.rip.symm.trans (base.rip here)
  obtain ⟨rgR,kgK⟩ := op.pre (cur.fullCPU.rip.trans ip) ip bound i
  have rgP := (op.pre (cur.smallCPU.rip.trans ip) ip bound i).1
  have project {a : RamState} (same : SameFlags sizeFlag a k) :
      ProjectedEffects sizeFlag a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    rw [raw,kern]
    exact op.projected pc len off (fun flag mem => same flag (reads flag mem)) same i
  have empty : (row.ramEffect r).writes = [] := by rw [raw]; rfl
  obtain ⟨t,q,u,owned,big,small⟩ := here.ordinaryRow (w := .expand) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src (ip ▸ found) rules safe sz ready.ram ready.shadow ready.kernel
    i (rg ▸ rgR) (rg ▸ rgP) (kg ▸ kgK) (project ready.flags) (project ready.shadowFlags)
    (fun _ mem => (List.not_mem_nil (empty ▸ mem)).elim) (fun _ mem => (List.not_mem_nil (empty ▸ mem)).elim)
  exact ⟨t,q,u,owned,⟨big.ramReady,small.ramReady,big.kernelReady,big.flags,small.flags⟩⟩

/-- With an aligned input the three register assignments compute the nonzero number of full blocks. -/
theorem alignedBlockCount {e : Edge} {h ret state initial args tick s t}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (base : Covered v tick s)
    (pc : s.RIP = 0x2000f7f5) (run : Advances (returnBoundary initial) 4 s t) :
    Advances (returnBoundary initial) (tick+4) initial t ∧ PairedPrefix HkdfBody.table (callFrame .expand e)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after (tick+4) sizeFlag := by
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  have code : RegisterEffect.Sequence HkdfBody.table 3 0x2000f7f5 GuardOp.live 0x2000f7ff sizeFlag := by
    apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f7f8) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f7fb) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    exact .cons (action := .write sizeFlag) (by check_register_row) (fun _ h => h) .stop
  have divided := code.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint src (base.atPC pc)
  have branch : GuardOp.Registered HkdfBody.table 0x2000f7ff (.branch (.conditional 5) 2 0xffffffffffffff95) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  exact ⟨base.1.trans run,sizeBranch (cc := 5) v facts src (by intro flag h; obtain rfl : flag = .ZF := List.mem_singleton.mp h; trivial) divided branch⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand

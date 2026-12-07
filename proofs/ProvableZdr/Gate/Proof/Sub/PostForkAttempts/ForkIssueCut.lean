import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingLive
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseHistory
import ProvableZdr.Gate.Contracts.Launch.WaitCallRegisters
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CallSetup Census
open Pid1OpenSites.Launch

abbrev NoForkResult (xs : List Edge) : Prop := ∀ x ∈ xs, ∀ c n, x.call = some c →
  c.tid = pid1 → c.nr = 57 → c.result = some n → False

private theorem pendingForkAtEnd {h s w pre a tail task en} (inv : Invariant installed h s w)
    (cut : h = pre ++ tail) (path : DispatcherPath a tail s)
    (current : a.external.current = some pid1) (found : a.external.task? pid1 = some task)
    (ph : task.phase = .syscall en) (nr : Engine.syscallNumber en.context = 57)
    (quiet : NoForkResult tail) : s.external.task? pid1 = some task := by
  induction path generalizing pre with
  | nil => exact found
  | @cons a d b es rest z step _ path ih =>
    let x : Edge := ⟨a,d,b,es⟩
    have split : h = pre ++ x :: rest := cut
    obtain ⟨_,_,before,_⟩ := cutInv inv split
    have silent : ∀ ans, d ≠ .reply ans := by
      rintro ans rfl
      obtain ⟨ref,pending,_,entry⟩ := pendingSyscall?_of current found ph
      obtain ⟨v,_,_,_,seen,_⟩ := Extra.ChildTrack.fork_return_state before before.machineInv pending (entry ▸ nr) step
      exact quiet x List.mem_cons_self _ _ seen rfl rfl rfl
    obtain ⟨cur,row,_⟩ := pending_nonreply_frame current found ph silent step
    exact ih inv (pre := pre ++ [x]) (by simpa [x] using cut) cur row
      (fun e mem => quiet e (List.mem_cons_of_mem _ mem))

/-- If no later fork result occurs before a saved read, an instruction in that
interval cannot be the fork syscall. An issued fork remains pending until the
reply which records its signed return value. -/
theorem noLaterForkIssue {h s w pre x tail task entry} (inv : Invariant installed h s w)
    (cut : h = pre ++ x :: tail) (quiet : NoForkResult tail)
    (found : s.external.task? pid1 = some task) (saved : Saved task.phase entry)
    (read : (Engine.syscallNumber entry.context).toNat = 0)
    {i} (dec : x.decision = .run i) (sel : Control.selected x.before) (ip : x.before.RIP = 0x400214) : False := by
  obtain ⟨_,_,before,after⟩ := cutInv inv cut
  obtain ⟨step,path⟩ := last_segment (e := x) (cut ▸ inv.reached)
  obtain ⟨t,en,atT,ph,issued,_⟩ := stepSpec_of_syscall (pc := 0x400214) (by decide +kernel)
    before sel ip (dec ▸ step)
  have cur := (KfFields.TaskPhases.of_source after after.sourceFacts).pending pid1 t en atT ph
  obtain ⟨site,ret,regs,_⟩ := after.machineInv.pid1Ctx.pending atT ph
  have siteEq : site = 0x400214 := ((BitVec.add_left_inj (2 : BitVec 64)).mp
    (ret.symm.trans issued.ret)).trans ip
  have number : (Engine.syscallNumber en.context).toNat = 57 :=
    (by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.1 = 0x400214 → x.2 = 57)
      _ regs.row (by rw [siteEq]; rfl)
  have last := pendingForkAtEnd inv (pre := pre ++ [x]) (by simpa using cut) path cur atT ph
    (BitVec.eq_of_toNat_eq number) quiet
  cases Option.some.inj (found.symm.trans last)
  rcases saved with pending | ⟨_,block⟩
  · cases Task.Phase.syscall.inj (ph.symm.trans pending)
    omega
  · rw [ph] at block; cases block

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts

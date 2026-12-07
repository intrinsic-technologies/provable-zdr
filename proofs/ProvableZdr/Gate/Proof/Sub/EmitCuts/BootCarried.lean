import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootLedgerSource
import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Boot

/-- A carried socket call can only expose its measured return PC on an accepted
reply or retry. The call therefore leaves PID 1 inside the boot site. -/
theorem socketCarried {h s w d u es task entry} (inv : Invariant installed h s w)
    (parts : Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Kept.Parts pre x.before)
    (transfers : PriorTransfers h) (target : MachineInv u) (st : BootState h s)
    (site : siteAt h s = .boot) (step : Engine.step P s d = .next u es)
    (notRun : ∀ i, d ≠ .run i) (found : s.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry)
    (nr : (Engine.syscallNumber entry.context).toNat ∈ socketNumbers) :
    Carried h s w d u es task entry := by
  have notOwn (i) (eq : d = .run i) : ¬Control.selected s := fun _ => notRun i eq
  refine ⟨inv,parts,past,target,st,site,enterSite_none ?_,step,notOwn,found,carries,transfers⟩
  by_cases user : gateUser u
  · right
    have visible := (Census.nonPid1Frame_step Pid1Stack.handlers inv parts.machine step notOwn).1.visible
      _ (Control.activeContext user.1 user.2)
    rcases visible with old | ⟨prior,saved,v,row,held,ctx⟩
    · rw [scrub_none_of_carries found carries] at old
      contradiction
    · obtain rfl := Option.some.inj (row.symm.trans found)
      obtain rfl := Carries.unique held carries
      have ip : u.RIP = (saved.complete v).RIP := congrArg Machine.ThreadContext.RIP ctx
      rw [ip,Census.syscallComplete_rip]
      exact measured_return (Pid1Stack.measured_of_carries parts.machine row held) nr
  · exact .inl user

/-- The source row selects the two connect wrappers, the heartbeat write, or
the heartbeat read by the carried entry's measured syscall number. -/
theorem transferChain {h s w d u es task entry mode}
    (k : Carried h s w d u es task entry)
    (row : bootRow h s mode (Pid1Prov.savedIssueContext entry))
    (started : 0 < (socketHistory installed (history h)).creations) :
    let n := (Engine.syscallNumber entry.context).toNat
    (n = 42 → callers h = [0x400542,0x400aa7,0x40000a] ∨ callers h = [0x400542,0x400ac9,0x40000a]) ∧
    (n = 1 → callers h = [0x40057f,0x400ab7,0x40000a]) ∧
    (n = 0 → callers h = [0x4005ab,0x400ab7,0x40000a]) := by
  rcases carried_chain k.inv k.parts k.found k.carries row with marker | sockets
  · have fresh := (K2a.row_fresh marker row).1
    rw [fresh] at started
    cases started
  have wr := (bootRow_socket sockets).mp row
  have measured := (K2d.saved_site k.parts.machine k.found k.carries).1
  simp only [Coverage.syscallRows,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at measured
  simp only [socketChains,List.mem_cons,List.not_mem_nil,or_false] at sockets
  rcases sockets with c | c | c | c | c | c | c <;> rw [c] at wr ⊢
  all_goals simp only [wrapperRow] at wr
  all_goals first
    | obtain ⟨_,lo,hi,_,_⟩ := wr
    | obtain ⟨lo,hi,_⟩ := wr
  all_goals dsimp only
  all_goals refine ⟨fun n => ?_,fun n => ?_,fun n => ?_⟩ <;> first | rfl | exact .inl rfl | exact .inr rfl | omega

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn

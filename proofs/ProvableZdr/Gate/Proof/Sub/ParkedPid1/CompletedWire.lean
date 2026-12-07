import ProvableZdr.Gate.Proof.Sub.ParkedPid1.WireInterval
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.SwitchBackSchedule
import ProvableZdr.Gate.Contracts.CallSetup.SyscallTransfers
import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkCalm

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- Of the 26 possible completed entries, only read and write can return at a wire cut.
All the loop, issue, wrapper and in-record cuts require another user instruction first. -/
private abbrev ReturnCuts (n : Nat) :=
  n ∉ [ReleasePC.headerLoop, ReleasePC.headerRead, ReleasePC.bodyLoop, ReleasePC.bodyRead] ∧
  n ∉ ReleasePC.frameWrites ∧ n ∉ ReleasePC.readWrapper ∧ n ∉ ReleasePC.writeWrapper ∧
  n ∉ ReleasePC.readChecks ∧ n ∉ ReleasePC.writeChecks ∧ n < ReleasePC.recordScrub

private theorem returnCuts (pc : BitVec 64) (row : pc ∈ syscallPCs) : ReturnCuts (BitVec.add pc 2).toNat :=
  of_decide_eq_true (List.all_eq_true.mp
    (show syscallPCs.all (fun q => decide (ReturnCuts (BitVec.add q 2).toNat)) = true by decide +kernel) pc row)

/-- A measured syscall return cannot open a new release site. -/
theorem completed_no_site {u : KernelState} {pc : BitVec 64}
    (row : pc ∈ syscallPCs) (ip : u.RIP = BitVec.add pc 2) : enterSite u = none := by
  apply Pid1Entries.enterSite_none_of_quiet
  rw [ip]
  exact List.all_eq_true.mp
    (show syscallPCs.all (fun q => Pid1Entries.quietPC (BitVec.add q 2).toNat) = true by decide +kernel) pc row

/-- The final scheduling edge preserves PID 1's observed memory. The target lookup uses
the installed task, independent of whether the previous processor was idle or occupied. -/
private theorem schedule_bytes {s u : KernelState} {tid es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) {task}
    (found : u.external.task? pid1 = some task) (a : Nat) (data : ByteArray) :
    bytesAt u a data ↔ bytesAt s a data := by
  have frame := KernelFrame.schedule mi step
  obtain ⟨old, was, kept⟩ := frame.tasks.tasks pid1 task found
  simp only [bytesAt, memory, found, was, Option.bind_eq_bind, Option.bind_some, kept.1,
    KernelData.space?, frame.stored.spaces, frame.stored.backing]

/-- A completed resume carries the suspended syscall's historical read/write result. Every
other wire clause follows directly from the measured continuation or the final scheduler edge. -/
theorem completed_wire {h s w u es pc} (inv : Invariant installed h s w) (mi : MachineInv s)
    (hist : h ≠ []) (step : Engine.step P s (.schedule pid1) = .next u es)
    (quiet : NoEmission h s (.schedule pid1) u es) (active : gateUser u)
    (row : pc ∈ syscallPCs) (ip : u.RIP = BitVec.add pc 2)
    (read : siteAt h s = .readFrame → u.RIP.toNat = ReleasePC.readRet →
      ReturnedRead installed (h ++ [⟨s,.schedule pid1,u,es⟩]) u)
    (write : (siteAt h s).writes → u.RIP.toNat = ReleasePC.writeRet →
      ∃ finish ret f next, ReturnedSend installed (h ++ [⟨s,.schedule pid1,u,es⟩]) u w finish ret f next) :
    WireRefinement installed (h ++ [⟨s,.schedule pid1,u,es⟩]) u w := by
  have owner : siteAt (h ++ [⟨s,.schedule pid1,u,es⟩]) u = siteAt h s := by
    simp [siteAt, List.foldl_append, completed_no_site row ip]
  obtain ⟨loops, prepared, rwrap, wwrap, rcheck, wcheck, below⟩ := returnCuts pc row
  rw [← ip] at loops prepared rwrap wwrap rcheck wcheck below
  constructor
  · intro header _ cut
    have inList : u.RIP.toNat ∈ [ReleasePC.headerLoop, ReleasePC.headerRead, ReleasePC.bodyLoop, ReleasePC.bodyRead] := by
      cases header <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at cut ⊢ <;> grind
    exact (loops inList).elim
  · intro d v events c _ _ call tid _
    exact (Successor.user_no_call active call tid).elim
  · intro _ cut
    exact (prepared cut).elim
  · intro d v events c _ _ call tid _
    exact (Successor.user_no_call active call tid).elim
  · exact fun _ _ cut => (rwrap cut).elim
  · exact fun _ _ cut => (wwrap cut).elim
  · intro _ site cut
    exact read (owner ▸ site) ((List.mem_cons.mp cut).resolve_right rcheck)
  · intro _ site cut
    exact write (owner ▸ site) ((List.mem_cons.mp cut).resolve_right wcheck)
  · intro _ lo _
    exact (Nat.not_le_of_lt below lo).elim
  · intro key site phase
    obtain ⟨_, _, inputs, _, mon⟩ := quiet
    rw [mon] at phase
    have cert := (inv.endpoint.refined.wire hist).attested key (owner ▸ site) phase
    obtain ⟨pre,z,post,raw,doc,split,seen,found,secret⟩ := cert.atResponse
    obtain ⟨task, hit⟩ : ∃ task, u.external.task? pid1 = some task := by
      cases hit : u.external.task? pid1 with
      | none => have user := active.2; simp [hit] at user
      | some task => exact ⟨task, rfl⟩
    exact ⟨⟨pre,z,post ++ [⟨s,.schedule pid1,u,es⟩],raw,doc,by simp [split],seen,found,secret⟩,
      inputs ▸ cert.derived,cert.scalarSize,(schedule_bytes mi step hit _ _).mpr cert.scalar⟩

end ProvableZdr.Gate.Proof.Sub.ParkedPid1

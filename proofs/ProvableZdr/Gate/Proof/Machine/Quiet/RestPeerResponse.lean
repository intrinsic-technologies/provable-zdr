import ProvableZdr.Gate.Proof.Machine.Quiet.RestAttempt
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPeerWire
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.SwitchInChildReads
import ProvableZdr.Gate.Proof.Sub.ReadParts.WireReadBytes

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A reply or resume for another task preserves every readable byte of PID 1,
including when its last user context is hidden in the kernel. -/
theorem bytes_peer_response {h s w d u es a bs} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (kind : (∃ ans, d = .reply ans) ∨ ∃ tid ans, d = .resume tid ans)
    (peer : PeerDecision s d) (old : bytesAt s a bs) : bytesAt u a bs := by
  let e : Edge := ⟨s,d,u,es⟩
  have mi := src.machine
  have pk := src.extra.prefixData mi
  have child : ChildDecision e := by
    rcases kind with ⟨ans,rfl⟩ | ⟨tid,ans,rfl⟩
    · cases cur : s.external.current with
      | none =>
        obtain ⟨_, procs⟩ := mi.procs
        exact (reply_without_current cur procs.noNotification step).elim
      | some tid => exact ⟨tid,cur,fun eq => peer (eq ▸ cur)⟩
    · exact peer
  have bss {addr} (inside : Pid1BssAddress addr) :
      Control.gateByte u addr = Control.gateByte s addr := by
    cases shown : Control.scrubContext s with
    | none => exact Sub.PhaseWindows.hidden_bss_byte (e := e) inv mi pk src.extra.noKvmDevice step shown child inside
    | some ctx =>
      apply KernelFrame.peer_bss_byte (e := e) inv mi pk src.extra.noKvmDevice step shown _ inside
      rcases kind with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
  obtain ⟨parent, found, _⟩ := mi.pid1.pid1Process.task
  apply ReadParts.bytesAt_keep old
  · refine ⟨0x408000, ?_⟩
    rw [bss (by decide)]
    exact inv.endpoint.refined.machine.images.gateBssReadable found (by decide) (by decide)
  · intro j bound
    by_cases inside : Pid1BssAddress (a+j)
    · exact bss inside
    obtain ⟨space, vm⟩ : ∃ sp, s.external.space? parent.space = some sp := by
      cases vm : s.external.space? parent.space with
      | none => simp [bytesAt,memory,found,vm] at old
      | some sp => exact ⟨sp,rfl⟩
    let i : Fin bs.data.toList.length := ⟨j, by simpa only [Array.length_toList,ByteArray.size_data] using bound⟩
    have read := Receive.observed_bytes_of_bytesAt found vm old i
    change Control.gateByte s (a+j) = some _ at read
    rw [read]
    have iso := src.extra.parentIsolation.readonly (a+j)
    rcases kind with ⟨ans,rfl⟩ | ⟨tid,ans,rfl⟩
    · exact Sub.PhaseWindows.hidden_reply_readable inv mi pk step peer read (fun _ => iso)
        (KernelFrame.HandlerRead.of_remaining inv mi read
          (KernelFrame.HandlerReadOn.of_io_mmap_exec_exit inv mi pk read iso
            (Sub.ParkedPid1.switchIn_childReads inv src read)))
    · exact Sub.PhaseWindows.hidden_resume_readable_byte inv mi pk step peer read iso

/-- While PID 1 is off the CPU its pending wire observations can only come
from a blocked read at the read-frame site or a blocked write at a sending site. -/
def BlockedWire (h : List Edge) (s : KernelState) : Prop :=
  ∃ task entry wait, s.external.task? pid1 = some task ∧ task.phase = .blocked entry wait ∧
    ((siteAt h s = .readFrame ∧ (Engine.syscallNumber entry.context).toNat = 0) ∨
     ((siteAt h s).writes ∧ (Engine.syscallNumber entry.context).toNat = 1))

theorem wire_peer_response_off {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (step : Engine.step P s d = .next u es)
    (quiet : NoEmission h s d u es) (kind : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a)
    (peer : PeerDecision s d) (off : u.external.current ≠ some pid1)
    (noWire : ¬BlockedWire (h ++ [⟨s,d,u,es⟩]) u) :
    WireRefinement installed (h ++ [⟨s,d,u,es⟩]) u w := by
  let e : Edge := ⟨s,d,u,es⟩
  have idle : ¬gateUser u := fun active => off active.1
  have none : enterSite u = none := by simp [enterSite, off]
  have site : siteAt (h ++ [e]) u = siteAt h s := by
    simp only [siteAt,List.foldl_append,List.foldl_cons,List.foldl_nil,none,e,Option.getD_none]
  have skipped {next v events c} (call : (Edge.mk u next v events).call = some c) (pid : c.tid = pid1) :
      ∃ task entry wait, u.external.task? pid1 = some task ∧ task.phase = .blocked entry wait ∧
        c.nr = (Engine.syscallNumber entry.context).toNat := by
    rcases Contracts.Attempt.call_cases call with ⟨_,_,cur⟩ | ⟨answers,resume⟩
    · exact (off (pid ▸ cur)).elim
    · obtain ⟨_,task,entry,wait,found,blocked,nr,_⟩ := Contracts.Attempt.call_resume resume call
      exact ⟨task,entry,wait,pid ▸ found,blocked,nr⟩
  constructor
  · intro _ user; exact (idle user).elim
  · intro next v events c edge atRead call pid nr
    obtain ⟨task,entry,wait,found,blocked,num⟩ := skipped call pid
    exact (noWire ⟨task,entry,wait,found,blocked,.inl ⟨atRead,num.symm.trans nr⟩⟩).elim
  · intro user; exact (idle user).elim
  · intro next v events c edge atWrite call pid nr
    obtain ⟨task,entry,wait,found,blocked,num⟩ := skipped call pid
    exact (noWire ⟨task,entry,wait,found,blocked,.inr ⟨atWrite,num.symm.trans nr⟩⟩).elim
  · intro user; exact (idle user).elim
  · intro user; exact (idle user).elim
  · intro user; exact (idle user).elim
  · intro user; exact (idle user).elim
  · intro user; exact (idle user).elim
  · intro key owner phase
    rw [quiet.2.2.2.2] at phase
    have keyAt := (inv.endpoint.refined.wire hist).attested key (site ▸ owner) phase
    obtain ⟨pre,z,post,doc,parsed,split,seen,found,secret⟩ := keyAt.atResponse
    refine ⟨⟨pre,z,post ++ [e],doc,parsed,by simp [split,e],seen,found,secret⟩,?_,keyAt.scalarSize,
      bytes_peer_response inv src step kind peer keyAt.scalar⟩
    rw [quiet.2.2.1]
    exact keyAt.derived

end ProvableZdr.Gate.Proof.QuietRest

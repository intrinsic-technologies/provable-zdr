import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkMmapPacket

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap.FileMap
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.VM

theorem execute {k t sp table desc} (current : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (files : k.currentFileTable? = some table) (lookup : Lookup k table desc) (no : NoKvm k) (answers : List Answer) :
    Syscalls.execute k Mmap.number raw answers profileCpu =
      match packet k t sp desc answers with
      | .error err => .error err
      | .ok (act,rest) => if rest = [] then .ok ⟨.returns act.value,act.kernel k t.space,[]⟩
        else .error (.input .extra) := by
  have ran := body current space files lookup answers
  let op := Outcome.returns <$> Mmap.execute args
  cases choice : packet k t sp desc answers with
  | error err =>
    rw [choice] at ran
    exact runOutcome_release_error _ _ op _ (by rw [StateT.run_map,ran]; rfl)
  | ok chosen =>
    obtain ⟨act,rest⟩ := chosen
    rw [choice] at ran
    obtain ⟨selected,rows,descriptions,kvm⟩ := act.rows k t.space
    have free : NoKvm (act.kernel k t.space) := ⟨by rw [descriptions]; exact no.files,by rw [kvm]; exact no.vms⟩
    have present : (act.kernel k t.space).currentTask? = some t := by
      have taskEq : (act.kernel k t.space).task? = k.task? := by
        funext tid; simp only [KernelData.task?,rows]
      simpa only [KernelData.currentTask?,selected,taskEq] using current
    exact runOutcome_release_rest _ _ answers rest op _ (by rw [StateT.run_map,ran]; rfl)
      free.allKvmReferenced (Option.isSome_of_eq_some present)

theorem reply {h s u tid t e id event log sp answers finish events}
    (src : SourceFacts h s) (engine : EngineAt s tid)
    (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (mapped : s.external.currentSpace? = some sp) (same : u.external.currentSpace? = some sp)
    (net : Engine.step P s (.network id event) = .next u log)
    (number : e.context.get .rax &&& 0xffffffff = Mmap.number)
    (shape : Engine.syscallArguments e.context = raw)
    (actual : Engine.step P u (.reply answers) = .next finish events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  obtain ⟨table,desc,st,ut,sl,ul⟩ := sites src engine before net
  have taskAt {k : KernelState} (site : StartupCall.Pending k tid t e) : k.external.currentTask? = some t := by
    simp [KernelData.currentTask?,site.current,site.found]
  have left := execute (taskAt after) same ut ul after.kvm answers
  have right := execute (taskAt before) mapped st sl before.kvm answers
  rw [packet_eq net t sp desc answers] at left
  let entry : PendingEntry u tid t e := ⟨after.current,after.found,after.phase,after.filters⟩
  obtain ⟨r,ran,_⟩ := entry.accepted actual
  rw [number,shape] at ran
  cases choice : packet s.external t sp desc answers with
  | error err => rw [left,choice] at ran; contradiction
  | ok chosen =>
    obtain ⟨act,rest⟩ := chosen
    rw [choice] at left right
    by_cases empty : rest = []
    · simp only [empty,ite_true] at left right
      obtain ⟨cur,rows,_,_⟩ := act.rows s.external t.space
      rw [← shape,← number] at left right
      exact returning before after src.machine.childCalls.rseq left right (cur.trans before.current)
        (by simpa only [KernelData.task?,rows] using before.found) actual
    · rw [left] at ran
      dsimp only at ran
      rw [ite_eq_right empty] at ran
      contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap.FileMap

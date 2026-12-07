import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkEngine
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkSpill
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildOutside
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowth
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReplyPath
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.LiveArchive
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.LimitReturn

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack CallSetup Sub.ChildExecPath

/-- Each of the five child limit setters reads its pair from the child's mapped
BSS and requests no old-limit output. The kernel updates only the process row. -/
theorem parked_limit_storage {h s w tid answers r} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 302)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.spaces = s.external.spaces ∧ r.kernel.backing = s.external.backing := by
  have mi := src.machine
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have allowed := (mi.childCalls.engine.pending tid child call engine).1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  obtain ⟨_, found, pending⟩ := pendingSyscall_lookup call
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain child found
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call (n := 302) nr (by decide) (by decide) gate
  have dup := dupNumber_of_other_pending call (mi.childCalls.gate.pending tid child call gate) (by rw [nr]; decide)
  obtain ⟨_,ip,_⟩ := pending_post .limit rfl walk.last dup call (by rw [nr]; rfl)
  have afterIp : call.entry.returnPoint.rip.toNat = 0x400138 := ip
  obtain ⟨⟨_,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have bytes := birth_bytes_src Sub.SealSite.ChildGate.forkSpill Sub.SealSite.ChildGate.forkEngine before facts birth
    (last_segment (cut ▸ inv.reached)).1
  have exec : PathState.ExecReplyPath := Sub.ExecIsolation.ExecReplyPathProof.execReplyPath_of Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth
  rcases PathState.live_setup_path_of_bytes inv src child exec Sub.SealSite.ChildGate.outsideKept cut birth live bytes walk with out | path
  · rcases out call.task found with engine | ⟨work, exited⟩
    · exact (gate engine).elim
    · cases pending.symm.trans exited
  let saved : Extra.Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have shown : taskResume? s tid = some saved :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  let args := Syscalls.Prlimit64.Arguments.decode (Engine.syscallArguments call.entry.context)
  have pair : args.newLimit = 0x447bb0 := (path.limits saved shown).pair (.inr ⟨rfl,afterIp⟩)
  have zero : args.oldLimit = 0 := (path.limits saved shown).output (.inr ⟨rfl,afterIp⟩)
  have access := limit_pair_readable path.storage.memory call
  have setter := nr ▸ ran
  obtain ⟨_,_,frame,_,_⟩ := limit_dispatch mi zero (fun _ => by rw [pair]; exact access) setter
  exact ⟨frame.spaces,frame.backing⟩

end ProvableZdr.Gate.Proof.QuietRest

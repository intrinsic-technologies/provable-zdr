import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsTrace
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.ChildTrack Sub.ExecIsolation

/-- The pending exec uses the complete credential row installed by the last successful
setter in this child's setup, including the capability fields and supplementary groups. -/
theorem seedCredentialsRow {h s w u es answers tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (call : KernelData.PendingSyscall s.external tid) :
    call.task.credentials = SeedCreds.dropIds.install .user (SeedCreds.beforeDrop .user) := by
  obtain ⟨ref,_,nr,other,_⟩ := pending_at_exec src.machine hit
  obtain ⟨pre,f,tail,p,cut,birth,live,walk,_,_,_⟩ := channels_at_exec inv src.machine src.extra.childTrack hit accepted
  obtain ⟨⟨_,atFork⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have words := SeedCreds.CredentialConfig.ids_at_birth atFork facts birth (CallSetup.last_segment (cut ▸ inv.reached)).1
  have sequence := SeedCreds.dropSequence inv src other cut birth live walk ref nr (by
    intro kind
    cases kind
    · exact words.2
    · exact words.1)
  have row := SeedCreds.credentials_at_exec inv src cut birth sequence
  simpa only [SeedCreds.credentialRow,(pendingSyscall_lookup call).2.1,Option.map_some,Option.some.injEq] using row

theorem seedCredentialsOfSource {h s w u es answers tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (call : KernelData.PendingSyscall s.external tid)
    (lim : ResourceLimits) (root : RootImage) (sys user : List UInt8) :
    execCredentials call.task.credentials = (Llama2c.deployment lim root sys user).credentials := by
  rw [seedCredentialsRow inv src accepted hit call]
  exact SeedCreds.credentials_after_drops lim root sys user

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

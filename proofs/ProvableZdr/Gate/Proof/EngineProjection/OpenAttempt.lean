import ProvableZdr.Gate.Proof.EngineProjection.OpenLookupPacket
import ProvableZdr.Gate.Proof.EngineProjection.OpenPathCopy
import ProvableZdr.Gate.Proof.EngineProjection.ReadRegularEffect

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.EngineOpen
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.ChildTrack Extra.KernelStop

private theorem choice {s : KernelState} {addr mode t tid e} (r : Open.Resources)
    (row : s.external.currentTask? = some t) (cur : s.external.current = some tid)
    (ft : s.external.currentFileTable? = some r.fileTable) (tab : r.fileTableId = t.fileTable)
    (cap : r.descriptorLimit = Llama2c.nofileLimit) (no : VM.NoKvm s.external)
    (ready : Musl.OpenNoGap s.external r (readRequest addr mode))
    (target : Musl.OpenNoKvm s.external r (readRequest addr mode)) :
    ReadFile.Attempt s.external (fun v => ReadResult tid t e (.returns v))
      (do let ch ← Open.Choice.read s.external r (readRequest addr mode)
          applyEffect (Open.effect s.external r (readRequest addr mode) ch)) := by
  rintro ⟨k,ans,events,failed,cpu⟩ rfl scope
  let q := readRequest addr mode
  have bound {fd} (low : r.fileTable.LowestFree r.descriptorLimit 0 fd) : fd < 2^31 := by
    simp only [FileTable.LowestFree,FileTable.lowestFree,Bool.and_eq_true,decide_eq_true_eq,cap] at low
    have lt : fd < 5 := low.1.1.2
    exact Nat.lt_trans lt (by decide)
  have never (dev : Bool) : q.truncates dev = false := by
    change (readRequest 0 0).truncates dev = false
    cases dev <;> decide +kernel
  obtain ⟨err,ng,ran⟩ | ⟨ch,rest,ran⟩ := VM.open_choice_every_truncation (growths := failed) (cpu := cpu)
    _ r q ready.1 ready.2.1 ready.2.2.1 ready.2.2.2.1 ready.2.2.2.2 ans events
  · rw [StateT.run_bind,ran]
    exact ⟨⟨.input _,fun _ _ _ _ eq => (ng _ _ _ _ (Stop.input.inj eq)).elim⟩,
      fun _ _ _ _ eq => (ng _ _ _ _ (Stop.input.inj eq)).elim⟩
  · have eff := ((privconst% LinuxUserProofs.Musl.Open.Proof LinuxUserProofs.Musl.choiceEffects)
      0 q row ft no r tab (VM.OpenTruncateTargets.of_no_truncate never) target (fun _ _ => bound) ch).1
    rw [StateT.run_bind,ran]
    exact ⟨eff.current.trans cur,eff.kvm,eff.task.trans row,Musl.open_effect_restart (fun res => bound res.lowest) ch⟩

theorem attempt {h s w k addr mode t tid e n sp table fs proc} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (tree : k.fileSystem = s.external.fileSystem) (host : k.hostFacts = s.external.hostFacts)
    (eof : fileEndFacts s.external 7 = (false,some n)) (path : Llama2c.OpenPathOk {s with external := k} addr)
    (row : k.currentTask? = some t) (cur : k.current = some tid) (process : k.currentProcess? = some proc)
    (limit : (Open.nofileLimit proc).toOption = some Llama2c.nofileLimit) (vm : k.currentSpace? = some sp)
    (tbl : k.currentFileTable? = some table) (root : k.currentFsContext? = some fs) (no : VM.NoKvm k) :
    ReadFile.Attempt k (fun v => ReadResult tid t e (.returns v)) (readRequest addr mode).execute := by
  let r : Open.Resources := ⟨sp,table,fs,t.credentials,t.fileTable,Llama2c.nofileLimit,k.descriptorCeilingNat⟩
  let q := readRequest addr mode
  have ready := choiceNoGap (mode := mode) inv src tree host eof r vm path
  have target : Musl.OpenNoKvm k r q := by
    intro p prepared file md found target k' ok o
    have regular := (engine_open_lookup inv tree (prepared_path path vm prepared) found).2
    have ok' : (.file file,k) = (target,k') := by
      simpa only [Open.openTarget,show q.pathOnly = false by change (readRequest 0 0).pathOnly = false; decide +kernel,
        Bool.false_eq_true,ite_false,regular,Except.ok.injEq] using ok
    cases ok'; nofun
  have tail := choice (s := {s with external := k}) (e := e) r row cur tbl rfl rfl no ready target
  have run := ReadFile.afterRead (Q := fun v => ReadResult tid t e (.returns v)) (pathCopy path)
    (fun _ => tail)
  rintro ⟨k',ans,events,failed,cpu⟩ rfl scope
  have resource := VM.open_resources_read _ _ _ _ _ _ _ row process limit vm tbl root (cpu := cpu)
    (growths := failed) ans events
  have yes : ((readRequest addr mode).flagsValid && !(readRequest addr mode).hasUnmodeledFlags) = true := by
    change ((readRequest 0 0).flagsValid && !(readRequest 0 0).hasUnmodeledFlags) = true
    decide +kernel
  simp only [Open.Request.execute,StateT.run_bind,StateT.run_get,pure_bind,resource]
  dsimp only [bind,Except.bind]
  rw [ite_eq_left yes]
  exact run _ rfl scope

end ProvableZdr.Gate.Proof.EngineProjectionCases.EngineOpen

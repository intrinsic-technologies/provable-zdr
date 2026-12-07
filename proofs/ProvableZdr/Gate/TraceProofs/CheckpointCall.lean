import ProvableZdr.Gate.LinuxLemmas.Mmap
import ProvableZdr.Gate.LinuxLemmas.CheckpointChoice
import LinuxUserProofs.Process.CheckpointChoice
import LinuxUserProofs.VM.KvmRelease
import ProvableZdr.Gate.TraceProofs.MmapReply

/-! The release's successful checkpoint installation as a numbered LinuxUser syscall. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open LinuxUserProofs.Generated
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.EngineProjection

private abbrev CheckpointChoice {k : KernelData} {raw : RawArguments} {file : FileId}
    (site : MmapRegularSite k (Mmap.Arguments.decode raw) file) :=
  Mmap.Choice (LinuxUserProofs.Memory.space k) k.placementFloor (Mmap.Arguments.decode raw) site.form

/-- A completed regular-file reply returns the choice's effect if and only if it has
consumed every answer. This also covers errno effects. -/
theorem checkpoint_choice_return {k raw cpu file} (site : MmapRegularSite k (Mmap.Arguments.decode raw) file)
    (flags : raw.arg4 = Llama2c.MAP_PRIVATE) (readOnly : raw.arg3 = 1) (offset : raw.arg6 = 0)
    (choice : CheckpointChoice site) {eff : Effect} (chosen : site.choiceEffect choice = .ok eff)
    (rest : List Answer) (noKvm : VM.NoKvm eff.kernel) (present : eff.kernel.currentTask?.isSome = true) :
    Syscalls.execute k Mmap.number raw (choice.toAnswers ++ rest) cpu =
      if rest = [] then .ok eff.toResult else .error (.input .extra) := by
  let args := Mmap.Arguments.decode raw
  have ran : (Outcome.returns <$> Mmap.execute args).run {kernel := k,answers := choice.toAnswers ++ rest,cpu} =
      .ok (.returns eff.value,{kernel := eff.kernel,answers := rest,cpu}) := by
    rw [StateT.run_map,site.run flags readOnly offset,LinuxUserProofs.EngineProjection.mmap_read_toAnswers]
    simp only [bind,Except.bind,chosen]
    rfl
  exact VM.runOutcome_release_rest k eff.kernel _ rest _ _ ran noKvm.allKvmReferenced present

/-- A charge gap stops the numbered syscall on exactly this canonical packet. -/
theorem checkpoint_choice_gap {k raw cpu file reason} (site : MmapRegularSite k (Mmap.Arguments.decode raw) file)
    (flags : raw.arg4 = Llama2c.MAP_PRIVATE) (readOnly : raw.arg3 = 1) (offset : raw.arg6 = 0)
    (choice : CheckpointChoice site) (gap : site.choiceEffect choice = .error (.gap reason)) :
    Syscalls.execute k Mmap.number raw choice.toAnswers cpu = .error (.gap reason) := by
  let args := Mmap.Arguments.decode raw
  have body : (Mmap.execute args).run {kernel := k,answers := choice.toAnswers,cpu} = .error (.gap reason) := by
    have packet := LinuxUserProofs.EngineProjection.mmap_read_toAnswers (cpu := cpu) k args choice []
    simp only [List.append_nil] at packet
    rw [site.run flags readOnly offset,packet]
    simp only [bind,Except.bind,gap]
  apply VM.runOutcome_release_error k _ (Outcome.returns <$> Mmap.execute args)
  rw [StateT.run_map,body]
  rfl

/-- Recover the complete parsed choice and effect from any admitted numeric reply.
The two release conditions are needed only on the kernel the choice actually returns. -/
theorem checkpoint_choice_of_reply {k raw cpu file answers result} (site : MmapRegularSite k (Mmap.Arguments.decode raw) file)
    (flags : raw.arg4 = Llama2c.MAP_PRIVATE) (readOnly : raw.arg3 = 1) (offset : raw.arg6 = 0)
    (released : ∀ (choice : CheckpointChoice site) (eff : Effect), site.choiceEffect choice = .ok eff →
      VM.NoKvm eff.kernel ∧ eff.kernel.currentTask?.isSome = true)
    (actual : Syscalls.execute k Mmap.number raw answers cpu = .ok result) :
    ∃ (choice : CheckpointChoice site) (eff : Effect), answers = choice.toAnswers ∧
      site.choiceEffect choice = .ok eff ∧ result = eff.toResult := by
  let c : Context := {kernel := k,answers,cpu}
  have impossible (reason : Stop) (stopped : (Mmap.execute (Mmap.Arguments.decode raw)).run c = .error reason) : False := by
    have stopped' : (Outcome.returns <$> Mmap.execute (Mmap.Arguments.decode raw)).run c = .error reason := by
      rw [StateT.run_map,stopped]; rfl
    have reject := VM.runOutcome_release_error k answers _ reason stopped'
    change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Mmap.execute (Mmap.Arguments.decode raw))) cpu = _ at actual
    rw [reject] at actual
    cases actual
  cases parsed : (Mmap.Choice.read (LinuxUserProofs.Memory.space k) k.placementFloor (Mmap.Arguments.decode raw) site.form).run c with
  | error er => exact (impossible er (by rw [site.run flags readOnly offset,parsed]; rfl)).elim
  | ok value =>
    obtain ⟨ch,next⟩ := value
    -- `mmap_read_sound` states the packet over lean-x86's `LinuxUserProofs.Memory.space`; restate it over
    -- the proofs package's `LinuxUserProofs.Memory.space` of `site.form`'s choice.
    have packet : answers = ch.toAnswers ++ next.answers :=
      (LinuxUserProofs.Syscalls.mmap_read_sound k (Mmap.Arguments.decode raw) answers ch next parsed).2
    cases chosen : site.choiceEffect ch with
    | error er => exact (impossible er (by rw [site.run flags readOnly offset,parsed]; simp only [bind,Except.bind,chosen])).elim
    | ok eff =>
      obtain ⟨no,present⟩ := released _ _ chosen
      have outcome := checkpoint_choice_return (cpu := cpu) site flags readOnly offset ch chosen next.answers no present
      rw [packet,outcome] at actual
      split at actual
      next empty =>
        exact ⟨ch,eff,by simpa only [empty,List.append_nil] using packet,chosen,(Except.ok.inj actual).symm⟩
      next => cases actual

private theorem driver_after_vm {k u : KernelData} {t : Task}
    (tables : u = {k with spaces := u.spaces,backing := u.backing}) (no : VM.NoKvm k) (current : k.currentTask? = some t) :
    VM.NoKvm u ∧ u.currentTask?.isSome = true := by
  rw [tables]
  refine ⟨⟨no.files,no.vms⟩,?_⟩
  change k.currentTask?.isSome = true
  rw [current]
  rfl

/-- Every completed checkpoint syscall in the joint run admits exactly its answer
packet on the solo side, with the same result and paired post-call spaces. -/
theorem paired_checkpoint_syscall_with {j s raw file answers cpu result}
    (joint : MmapRegularSite j (Mmap.Arguments.decode raw) file) (solo : MmapRegularSite s (Mmap.Arguments.decode raw) file)
    {rho} (space : ChildSpace rho (LinuxUserProofs.Memory.space j) (LinuxUserProofs.Memory.space s) j.backing s.backing)
    (low : j.placementFloor = s.placementFloor)
    (flags : raw.arg4 = Llama2c.MAP_PRIVATE) (readOnly : raw.arg3 = 1) (offset : raw.arg6 = 0)
    (access : joint.description.readable?.isNone = solo.description.readable?.isNone)
    (waits : joint.source.waits = solo.source.waits)
    (noGap : ∀ (choice : CheckpointChoice solo) reason, solo.choiceEffect choice ≠ .error (.gap reason))
    (jn : VM.NoKvm j) (sn : VM.NoKvm s)
    {post : KernelData → KernelData → Prop}
    (tables : ∀ {u v}, post u v → SpaceUpdatePair j s joint.task.space solo.task.space u v)
    (before : post j s)
    (installed : ∀ (ch : CheckpointChoice joint) addr writable, Mmap.selectFile j joint.task.space (LinuxUserProofs.Memory.space j)
      (Mmap.Arguments.decode raw) (.file file joint.metadata joint.description) ch = .ok (file,addr,writable) →
      post
      (Mmap.mapFilePages j joint.task.space (Mmap.Arguments.decode raw) file addr false ⟨0,Nat.zero_le _⟩)
      (Mmap.mapFilePages s solo.task.space (Mmap.Arguments.decode raw) file addr false ⟨0,Nat.zero_le _⟩))
    (actual : Syscalls.execute j Mmap.number raw answers cpu = .ok result) :
    ∃ value u v, result = (.returning value u : Effect).toResult ∧
      Syscalls.execute s Mmap.number raw answers cpu = .ok (.returning value v : Effect).toResult ∧
      post u v := by
  have pairs (ch : CheckpointChoice joint) :=
    ProvableZdr.Gate.LinuxLemmas.choiceEffectsPlaced joint solo space low flags access waits before ch (installed ch)
  have identified {result : Except Stop Effect} {a eff} (h : EffectOrGap result a) (ok : result = .ok eff) : a = eff := by
    rcases h with eq | ⟨reason,eq⟩
    · exact Except.ok.inj (eq.symm.trans ok)
    · rw [eq] at ok; contradiction
  obtain ⟨choice,eff,packet,ch,rfl⟩ := checkpoint_choice_of_reply joint flags readOnly offset (fun ch eff he => by
    obtain ⟨a,b,ja,_,_,update⟩ := pairs ch
    obtain rfl := identified ja he
    exact driver_after_vm (tables update).jointTables jn joint.current) actual
  obtain ⟨a,b,ja,sb,value,update⟩ := pairs choice
  obtain rfl := identified ja ch
  have doneS := sb.resolve_right (fun ⟨r,gap⟩ => noGap _ r gap)
  obtain ⟨no,present⟩ := driver_after_vm (tables update).soloTables sn solo.current
  have handler := checkpoint_choice_return (cpu := cpu) solo flags readOnly offset _ doneS [] no present
  simp only [List.append_nil,↓reduceIte,joint.matchingChoice_answers solo space low flags waits choice] at handler
  refine ⟨a.value,a.kernel,b.kernel,rfl,?_,update⟩
  rw [packet,handler,value]
  rfl


end ProvableZdr.Gate.FrameProofs

import LinuxUserProofs.VM.FileWriteLaunch
import ProvableZdr.Gate.TraceProofs.CheckpointPageAliases
import ProvableZdr.Gate.TraceProofs.ProjectionDecisions
import ProvableZdr.Gate.Contracts.Launch.SelectedLoader

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.EngineProjection ProvableZdr.Gate.Proof

/-- The checkpoint pages already belong to the inherited filesystem when the
standalone loader allocates its image. This holds for every accepted ASLR choice. -/
private theorem inherited_page {gate minor lim body sys user prog ch tid n pages} {i p : Nat}
    (row : (build P prog Llama2c.input
      (Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user) ch tid none).external.fileSystem.contents.get? 7 =
      some (.known n pages)) (cell : pages[i]? = some p) :
    p < (Llama2c.Deploy.Admitted.root gate minor body).backing.nextPage := by
  have member : p ∈ (Llama2c.Deploy.Admitted.root gate minor body).tree.pages :=
    List.mem_flatMap.mpr ⟨(7,.known n pages),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,
      List.mem_map.mpr ⟨(i,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr cell,rfl⟩⟩
  exact of_decide_eq_true (List.all_eq_true.mp (Llama2c.Deploy.Admitted.pages_allocated gate minor body) p member)

private theorem inherited_cursor (prog : Executable) (input : Loader.Input) (l : Launch) (ch : Choice)
    (prior : BackingStore) (file : Option FileId) : prior.nextPage ≤
    ((layout prog input l ch).image prog input ch prior file none).backing.nextPage := by
  let replaced : Launch := { l with inherited.backing := prior }
  exact (VM.image_inherited_backing prog input replaced ch).1

/-- Page numbers in the two checkpoint maps need not agree. Each map
precedes its own loader's fresh allocations, so a new resident PTE on either
side cannot alias a checkpoint page. -/
theorem tracked_checkpoint_at_exec {gate minor lim body sys user tid joint solo ch prior t proc}
    (installedAt : InstalledEngine joint tid (Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gate minor body)
      sys user) ch prior t proc)
    (launch : Llama2c.LaunchFor engineElf solo tid
      (Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user) lim body sys user soloPorts)
    (priorPages : ∀ {size pages}, joint.external.fileSystem.contents.get? 7 = some (.known size pages) →
      ∀ {i p : Nat}, pages[i]? = some p → p < prior.nextPage)
    (cursor : ((layout Llama2c.Deploy.program Llama2c.input
      (Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user) ch).image
      Llama2c.Deploy.program Llama2c.input ch prior (some 4) none).backing.nextPage ≤ joint.external.backing.nextPage) :
    TrackedFile tid 7 joint.external solo.external := by
  let l := Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user
  obtain ⟨program,choice,parsed,_,ran⟩ := launch.loaded
  have image := Llama2c.Deploy.read_engine
  obtain rfl : program = Llama2c.Deploy.program := Except.ok.inj (parsed.symm.trans image)
  obtain rfl := VM.load_ok_eq_build ran (ProvableZdr.Gate.LinuxLemmas.engineElf_static _ parsed)
  obtain ⟨st,found,_,sid,_⟩ := VM.build_task Llama2c.Deploy.program Llama2c.input l choice tid none
  have grow := (VM.image_inherited_backing Llama2c.Deploy.program Llama2c.input l choice).1
  constructor
  · intro size pages row i p cell
    exact Nat.lt_of_lt_of_le (priorPages row cell) (Nat.le_trans (inherited_cursor _ _ _ _ _ _) cursor)
  · intro size pages row i p cell
    rw [VM.build_backing]
    exact Nat.lt_of_lt_of_le (inherited_page row cell) grow
  · intro jt soloTask a b size left right taskJ taskS spaceJ spaceS jl sl
    cases Option.some.inj (installedAt.task.symm.trans taskJ)
    cases Option.some.inj (found.symm.trans taskS)
    cases Option.some.inj (spaceJ.symm.trans installedAt.space)
    rw [sid,VM.build_space] at spaceS
    cases Option.some.inj spaceS
    exact FileAliases.of_exec_images _ _ _ _ ch choice _ _ _ _ (fun cell => priorPages jl cell)
      (fun cell => inherited_page sl cell)

/-- The loader fills both PTE tables from fresh allocations. The solo ELF
has no private file mappings, and the two exec process limits agree. -/
theorem repair_at_exec {gate minor lim body sys user tid joint solo ch prior t proc}
    (installedAt : InstalledEngine joint tid (Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gate minor body)
      sys user) ch prior t proc)
    (launch : Llama2c.LaunchFor engineElf solo tid
      (Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user) lim body sys user soloPorts)
    (view : LaunchView joint solo tid)
    (cursor : ((layout Llama2c.Deploy.program Llama2c.input
      (Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user) ch).image
      Llama2c.Deploy.program Llama2c.input ch prior (some 4) none).backing.nextPage ≤ joint.external.backing.nextPage)
    (minimum : joint.external.mmapMinAddrAtLeast = solo.external.mmapMinAddrAtLeast)
    (gap : joint.external.stackGuardGap = solo.external.stackGuardGap) :
    RepairResources tid joint.external solo.external := by
  let l := Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user
  obtain ⟨_,jt,st,_,_,jp,sp,jtask,stask,_,jproc,sproc,limits,_⟩ := view
  obtain ⟨program,choice,parsed,_,ran⟩ := launch.loaded
  obtain rfl := VM.load_ok_eq_build ran (ProvableZdr.Gate.LinuxLemmas.engineElf_static _ parsed)
  obtain ⟨built,found,_,sid,_⟩ := VM.build_task program Llama2c.input l choice tid none
  cases Option.some.inj (stask.symm.trans found)
  cases Option.some.inj (jtask.symm.trans installedAt.task)
  refine ⟨minimum,gap,?_⟩
  intro x y a b xfound yfound atA atB
  cases Option.some.inj (xfound.symm.trans jtask)
  cases Option.some.inj (yfound.symm.trans stask)
  cases Option.some.inj (atA.symm.trans installedAt.space)
  rw [sid,VM.build_space] at atB
  cases Option.some.inj atB
  refine ⟨?_,?_,?_,by simp [KernelData.limits?,jproc,sproc,limits]⟩
  · intro start region page present fromFile
    have kind := (privconst% LinuxUserProofs.VM.FileWriteLaunch LinuxUserProofs.VM.noFile_image)
      program Llama2c.input l choice present
    rw [fromFile] at kind
    contradiction
  · intro v p page present backed
    exact Nat.lt_of_lt_of_le (launch_pte_range _ _ _ _ _ _ present backed).2 cursor
  · intro v p page present backed
    rw [VM.build_backing]
    exact (launch_pte_range _ _ _ _ _ _ present backed).2

end ProvableZdr.Gate.FrameProofs

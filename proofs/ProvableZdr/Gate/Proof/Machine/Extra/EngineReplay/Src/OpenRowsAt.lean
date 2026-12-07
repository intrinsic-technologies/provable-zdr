import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenTablesAt
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloExitReady
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenFsAt
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloSite

/-! # `ReachedReplyInputs.openRows`: the pre-call kernel rows of an `open`

`OpenKernelAt j s raw` (`Src.OpenTablesAt`) asks for the standalone resource rows of the engine's
`open`, the standalone host identity mapping and the absence of leases on the standalone engine
files (its joint path word is being replaced by a split on the standalone check). The site
gives the standalone task, its address space
(`ChildExternal.pages`), its descriptor table (`LiveFiles.soloFds`) and the resource limits of
the joint process (`RepairResources.selected`); `soloFactsAtPrefix` gives its process. Its
filesystem context comes from the finite-prefix theorem (`soloOpenFs`: a missing one stops the
call on a broken invariant). The host row and the descriptions come from the standalone site
(`soloSiteAtPrefix`): its descriptions are pipes or read-only regular files, and its live caller
sees the loader's host mapping. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- A description the standalone engine may hold for its `open`: a pipe, or a regular file
opened without write access. -/
def ReadOnlyRow (f : OpenFile) : Prop :=
  (∃ p, f.target = .pipe p) ∨ ((∃ i, f.target = .file i) ∧ f.writable? = none)

/-- The standalone rows an `open` reads beyond the site and its caller: the host maps file
identities, and every description is a pipe or a read-only regular file. -/
structure OpenReadRows (tid : Tid) (k : KernelData) : Prop where
  host : k.hostFacts.fileIdentitiesMapped = .known true
  files : ∀ id f, k.openFiles.openFiles.get? id = some f → ReadOnlyRow f

/-- No file has two writable descriptions when every description is a pipe or a read-only
regular file. -/
theorem OpenReadRows.leases {tid k} (rows : OpenReadRows tid k) (file : FileId) :
    Open.writersExcludeLeases k file = false := by
  unfold Open.writersExcludeLeases
  rw [List.filter_eq_nil_iff.mpr ?_]
  · rfl
  · rintro ⟨id,f⟩ member
    have found : k.openFiles.openFiles.get? id = some f := by
      rw [Std.TreeMap.get?_eq_getElem?]
      exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    rcases rows.files id f found with ⟨p,target⟩ | ⟨⟨i,target⟩,closed⟩
    · simp [target,OpenTarget.testFile]
    · simp [target,OpenTarget.testFile,closed]

/-- `OpenReadRows` at a live standalone caller, from the standalone site. -/
theorem SoloSite.openReadRows {tid source k t} (site : SoloSite tid source k) (row : k.task? tid = some t)
    (live : t.exitWork = none) : OpenReadRows tid k := by
  refine ⟨site.host t row live,fun id f got => ?_⟩
  rcases site.files id f got with ⟨p,target,_⟩ | file
  · exact .inl ⟨p,target⟩
  · exact .inr file

/-- The standalone rows of `OpenKernelAt` (`solo`, `soloRows`, `soloHost`, `leases`) at a reached
`open` site, from the standalone site. -/
theorem openSoloRowsOf (replies : SoloSiteReplies) {b req weights run loaded}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf) :
    ∀ {j s jt st e past}, ChildSyscallSiteSrc run loaded j s jt st e →
      (Engine.syscallNumber e.context).toNat = Llama2c.SYS_open → AdmittedEdges loaded past s →
      (∀ x ∈ past, Ladder.exitStatus? x.events = none) →
      ∃ solo, OpenReads s.external solo ∧ s.external.hostFacts.fileIdentitiesMapped = .known true ∧
        ∀ n : EngineOpenName, Open.writersExcludeLeases s.external n.file = false := by
  intro j s jt st e past site nr hist live
  obtain ⟨owners,_,_⟩ := soloFactsAtPrefix launch safe hist live
  have sfound := site.solo.found
  have held := (soloSiteAtPrefix replies launch safe hist live).openReadRows sfound
    (by simp [Task.exitWork,site.solo.phase])
  have jfound := site.joint.found
  have scur : s.external.currentTask? = some st := by
    simp [KernelData.currentTask?,site.solo.current,sfound]
  have jcur : j.external.currentTask? = some jt := by
    simp [KernelData.currentTask?,site.joint.current,jfound]
  obtain ⟨a,space,_,jspace,sspace,_⟩ := site.related.ext.pages
  obtain ⟨ft,table,ftAt,tabAt,_⟩ := site.related.ext.extra.soloFds
  obtain rfl := Option.some.inj (ftAt.symm.trans sfound)
  obtain ⟨p,group,_⟩ := owners.group ft ftAt
  have own := (owners.owner _ _ ftAt).2
  have sproc : s.external.process? ft.process = some p := own ▸ group
  have opens : Engine.syscallNumber e.context = Open.number := BitVec.eq_of_toNat_eq (by rw [nr]; rfl)
  obtain ⟨c,fsAt⟩ := soloOpenFs (safe _ _ _ _ _ _ _ _ launch.2.1) hist live site.solo opens
  obtain ⟨jr,jrows,_⟩ := jointOpenRows site
  obtain ⟨jt',jp,jcur',jproc,_,_⟩ := jrows.read
  obtain rfl := Option.some.inj (jcur'.symm.trans jcur)
  have jproc' : j.external.process? jt'.process = some jp := by
    simpa only [KernelData.currentProcess?,jcur,Option.bind_some] using jproc
  have jspace' : j.external.space? jt'.space = some a := by
    simpa only [KernelData.currentSpace?,jcur,Option.bind_some] using jspace
  have sspace' : s.external.space? ft.space = some space := by
    simpa only [KernelData.currentSpace?,scur,Option.bind_some] using sspace
  have resource := (site.related.ext.extra.repair.selected _ _ _ _ jfound ftAt jspace' sspace').2.2.2
  simp only [KernelData.limits?,jproc',sproc,Option.map_some,Option.getD_some] at resource
  have nofile : Open.nofileLimit p = .known Llama2c.nofileLimit := by
    have same : Open.nofileLimit p = Open.nofileLimit jp := by simp only [Open.nofileLimit,resource]
    rw [same,siteOpenNofile site jproc']
  let r : Open.Resources :=
    ⟨space,table,c,ft.credentials,ft.fileTable,Llama2c.nofileLimit,s.external.descriptorCeilingNat⟩
  have reads : OpenReads s.external r := by
    refine ⟨ft,p,scur,?_,?_,sspace,?_,?_,rfl⟩
    · simpa only [KernelData.currentProcess?,scur,Option.bind_some] using sproc
    · rw [nofile]; rfl
    · simpa only [KernelData.currentFileTable?,scur,Option.bind_some] using tabAt
    · exact fsAt
  exact ⟨r,reads,held.host,fun n => held.leases n.file⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

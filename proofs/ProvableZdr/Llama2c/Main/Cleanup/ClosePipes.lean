import ProvableZdr.Llama2c.Main.Cleanup.CloseKernel

namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserPrelude
open Spec Spec.Llama2c Composition

private def afterErase (id : OpenFileId) (f : OpenFile) : OpenFile :=
  match f.target.testEpoll with
  | .is ep => {f with target:=.epoll (ep.remove (·.file==id))}
  | .isNot | .unknown => f

private theorem eraseLookup (tab : OpenFileTable) (id key : OpenFileId) :
    (tab.erase id).openFiles.get? key=if id=key then none else (tab.openFiles.get? key).map (afterErase id) := by
  unfold OpenFileTable.erase OpenFileTable.mapEpolls
  simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map,Std.TreeMap.getElem?_erase]
  by_cases same : id=key
  · subst key; simp
  · have ne : compare id key≠.eq := fun eqn => same (Std.compare_eq_iff_eq.mp eqn)
    simp only [ne,same,ite_false]; rfl

private def endpoint (p : PipeId) (access : OpenFile → Bool)  : OpenFileId × OpenFile → Bool := fun (_,f) =>
  match f.target.testPipe with
  | .is pipe => pipe==p && access f
  | .isNot | .unknown => false

/-- Closing a regular file keeps every pipe it would drop free of outside readers
    (lean-x86: `dropUnopenedPipes` keeps a pipe with `externalReaders ≠ 0`). -/
private theorem externalKept (o : Option Pipe) (keep : (a : Pipe) → o = some a → Bool) :
    (o.pfilter fun a h => a.externalReaders != 0 || keep a h).any (·.externalReaders != 0) =
      o.any (·.externalReaders != 0) := by
  cases o with
  | none => rfl
  | some a =>
    simp only [Option.pfilter]
    cases h : a.externalReaders != 0 <;> cases hk : keep a rfl <;> simp [h]

private theorem countErased {tab : OpenFileTable} {id opened inode} (found : tab.openFiles.get? id=some opened)
    (file : opened.target=.file inode) (p : PipeId) (access : OpenFile → Bool) :
    (tab.erase id).openFiles.toList.any (endpoint p access)=tab.openFiles.toList.any (endpoint p access) := by
  have stable (key : OpenFileId) (f : OpenFile) : endpoint p access (key,afterErase id f)=endpoint p access (key,f) := by
    cases h : f.target <;> simp [endpoint,afterErase,h,OpenTarget.testEpoll,OpenTarget.testPipe]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨⟨key,g⟩,member,yes⟩
    have hit : (tab.erase id).openFiles.get? key=some g := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    rw [eraseLookup] at hit
    split at hit
    · contradiction
    · obtain ⟨f,old,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨(key,f),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr old,(stable key f) ▸ yes⟩
  · rintro ⟨⟨key,f⟩,member,yes⟩
    have hit : tab.openFiles.get? key=some f := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have ne : id≠key := by
      rintro rfl
      obtain rfl := Option.some.inj (found.symm.trans hit)
      simp [endpoint,file,OpenTarget.testPipe] at yes
    have live : (tab.erase id).openFiles.get? key=some (afterErase id f) := by rw [eraseLookup,ite_eq_right ne,hit]; rfl
    exact ⟨_,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr live,(stable key f).symm ▸ yes⟩

private def unchanged (f : OpenFile) := (∃ p, f.target=.pipe p) ∨ (∃ i, f.target=.file i)

private theorem staticErase {id f} (static : unchanged f) : afterErase id f=f := by
  rcases static with ⟨p,h⟩|⟨i,h⟩ <;> simp [afterErase,h,OpenTarget.testEpoll]

/-- The regular-file close may remove its open description. A surviving
    pipe or regular description retains its full status and target. -/
structure Descriptions (m k : KernelData) : Prop where
  before : ∀ id g, k.openFiles.openFiles.get? id=some g →
    ∃ f, m.openFiles.openFiles.get? id=some f ∧ (unchanged f → g=f)
  pipe : ∀ id f p, m.openFiles.openFiles.get? id=some f → f.target=.pipe p → k.openFiles.openFiles.get? id=some f
  reader : ∀ p, k.pipeHasReader p=m.pipeHasReader p
  writer : ∀ p, k.pipeHasWriter p=m.pipeHasWriter p
  queue : ∀ id f p, m.openFiles.openFiles.get? id=some f → f.target=.pipe p → k.pipe? p=m.pipe? p

  sockets : k.sockets=m.sockets

theorem descriptions {m k args inode} (nk : NoKvm m)
    (regular : Musl.Stdio.DescriptorIs m (args.arg1.setWidth 32).toNat (.file inode)) (out : CloseOutcome m args 0 k) :
    Descriptions m k := by
  obtain ⟨table,slot,opened,select_,entry,found,kind⟩ := regular
  cases out with
  | @closed task tab e taskAt tabAt atFd _ _ =>
    obtain rfl := Option.some.inj (tabAt.symm.trans select_)
    obtain rfl := Option.some.inj (atFd.symm.trans entry)
    let middle := m.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    have clean : NoKvm middle := ⟨nk.files,nk.vms⟩
    have openedAt : middle.openFiles.openFiles.get? e.openFileId=some opened := found
    change Descriptions m (if middle.openFileHeld e.openFileId then middle else releasedFileResources middle e.openFileId)
    split
    · exact ⟨fun _ g h => ⟨g,h,fun _ => rfl⟩,fun _ _ _ h _ => h,fun _ => rfl,fun _ => rfl,fun _ _ _ _ _ => rfl,rfl⟩
    · simp only [releasedFileResources,releaseDriver_noKvm clean e.openFileId,openedAt,kind,OpenTarget.testPipe]
      let tab' := m.openFiles.erase e.openFileId
      have keep {id f p} (present : m.openFiles.openFiles.get? id=some f) (target : f.target=.pipe p) :
          tab'.openFiles.get? id=some f := by
        have ne : e.openFileId≠id := by
          rintro rfl; obtain rfl := Option.some.inj (found.symm.trans present); rw [kind] at target; contradiction
        change (m.openFiles.erase _).openFiles.get? _=_
        rw [eraseLookup,ite_eq_right ne,present,Option.map_some,staticErase (.inl ⟨p,target⟩)]
      refine ⟨?_,fun _ _ _ => keep,fun p => ?_,fun p => countErased found kind p (fun f => decide f.Writable),?_,rfl⟩
      · intro id g picked
        change (m.openFiles.erase _).openFiles.get? _=_ at picked
        rw [eraseLookup] at picked
        split at picked
        · contradiction
        · obtain ⟨f,orig,rfl⟩ := Option.map_eq_some_iff.mp picked
          exact ⟨f,orig,staticErase⟩
      · show (_ || _) = (_ || _)
        refine congr (congrArg Bool.or (countErased found kind p (fun f => decide f.Readable))) ?_
        change ((m.pipes.filter _).get? p).any _ = (m.pipes.get? p).any _
        simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_filter,Std.TreeMap.getKey_eq]
        exact externalKept _ _
      · intro id f p present target
        have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (keep present target)
        have named : tab'.openFiles.toList.any (fun pair => match pair.2.target.testPipe with
            | .is q => q==p | .isNot | .unknown => false)=true :=
          List.any_eq_true.mpr ⟨(id,f),member,by simp [target,OpenTarget.testPipe]⟩
        change (m.pipes.filter _).get? p=m.pipes.get? p
        simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_filter,Std.TreeMap.getKey_eq]
        have named' : (tab'.openFiles.toList.any fun (_,f) => match f.target.testPipe with
            | .is q => q==p | .isNot | .unknown => false)=true := named
        change (m.pipes[p]?).pfilter (fun a _ => a.externalReaders != 0 || tab'.openFiles.toList.any _) = m.pipes[p]?
        have all (o : Option Pipe) {b : Bool} (hb : b=true) :
            o.pfilter (fun a _ => a.externalReaders != 0 || b)=o := by
          subst b; cases o <;> simp [Option.pfilter]
        exact all _ named'

end ProvableZdr.Llama2c.Main.Cleanup.Close

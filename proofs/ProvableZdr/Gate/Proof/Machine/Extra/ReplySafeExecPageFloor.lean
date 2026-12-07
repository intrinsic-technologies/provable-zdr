import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecPages
import ProvableZdr.Gate.Proof.Files.ModelWriteFacts
import ProvableZdr.Gate.Proof.Files.WeightsOpen
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelResume

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files
open ProvableZdr.Gate.Proof.Files

private def AboveBoot (ps : VM.FilePageMap) : Prop :=
  ∀ (i p : Nat), ps[i]? = some p → 222 ≤ p

private def CheckpointPages (fs : FileSystem) : Prop :=
  ∀ sz ps, fs.contents.get? 7 = some (.known sz ps) → AboveBoot ps

private theorem empty : AboveBoot {} := by
  intro i p hit; contradiction

private theorem insertPage {ps : VM.FilePageMap} (old : AboveBoot ps) (i p : Nat) (fresh : 222 ≤ p) :
    AboveBoot (ps.insert i p) := by
  intro j q hit
  by_cases eq : i = j
  · subst j; rw [Std.TreeMap.getElem?_insert_self] at hit; cases hit; exact fresh
  · exact old j q (by simpa [Std.TreeMap.getElem?_insert,eq] using hit)

private theorem replaceKnown {fs : FileSystem} (old : CheckpointPages fs) (id : FileId) (sz : Nat)
    (ps : VM.FilePageMap) (kept : id = 7 → AboveBoot ps) :
    CheckpointPages (fs.setContents id (.known sz ps)) := by
  intro n tab found
  change (fs.contents.insert id _)[7]? = _ at found
  by_cases eq : id = 7
  · subst id; rw [Std.TreeMap.getElem?_insert_self] at found; cases found; exact kept rfl
  · exact old n tab (by simpa [Std.TreeMap.getElem?_insert,eq] using found)

private theorem filled {k : KernelData} (old : CheckpointPages k.fileSystem)
    (cursor : 222 ≤ k.backing.nextPage) (ids : List Nat) :
    CheckpointPages (k.fillHoles 7 ids).fileSystem ∧ 222 ≤ (k.fillHoles 7 ids).backing.nextPage := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun (v : KernelData) => CheckpointPages v.fileSystem ∧ 222 ≤ v.backing.nextPage)
    _ _ ⟨old,cursor⟩
  intro acc ih i _
  split <;> try exact ih
  rename_i sz ps found
  split <;> try exact ih
  exact ⟨replaceKnown ih.1 7 sz _ (fun _ => insertPage (ih.1 sz ps found) i _ ih.2),Nat.le_succ_of_le ih.2⟩

private theorem synced {k : KernelData} (old : CheckpointPages k.fileSystem) (cursor : 222 ≤ k.backing.nextPage) :
    CheckpointPages (k.syncFile 7).fileSystem := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try exact old
  generalize (k.spaces.foldl _ _) = indices
  have carry := (filled old cursor indices).1
  split <;> exact carry

private theorem truncateZero {k : KernelData} (old : CheckpointPages k.fileSystem) (id : FileId) :
    CheckpointPages (k.truncateFileContents id 0).fileSystem := by
  unfold KernelData.truncateFileContents
  cases source : k.fileSystem.contents.get? id with
  | none => exact old
  | some c =>
    obtain ⟨b,ps,resize,kept⟩ : ∃ b ps, c.truncate k.backing 0 = (b,.known 0 ps) ∧ (id = 7 → AboveBoot ps) := by
      cases c with
      | unknown => exact ⟨_,_,rfl,fun _ => empty⟩
      | known size pages =>
        by_cases zero : size ≤ 0
        · refine ⟨k.backing,pages,by simp [FileContents.truncate,zero],?_⟩
          rintro rfl; exact old _ _ source
        · let none_ : VM.FilePageMap := {}
          have gone : (privconst% LinuxUser.FileSystem.Operations LinuxUser.keepPages) pages 0 = none_ := by
            change pages.toList.foldl (fun kept (pair : Nat × Nat) =>
              if pair.1 < 0 then kept.insert pair.1 pair.2 else kept) none_ = none_
            simp only [Nat.not_lt_zero,ite_false]
            generalize pages.toList = items
            induction items with
            | nil => rfl
            | cons _ _ ih => exact ih
          exact ⟨k.backing,none_,by simp [FileContents.truncate,zero,gone,BackingStore.pageSize],fun _ => empty⟩
    dsimp only
    rw [resize]
    let v := {k with backing := b,fileSystem := k.fileSystem.setContents id (.known 0 ps)}
    have hit : v.fileSystem.contents.get? id = some (.known 0 ps) := Std.TreeMap.getElem?_insert_self
    change CheckpointPages (v.syncFile id).fileSystem
    unfold KernelData.syncFile
    dsimp only
    simp only [(privconst% ProvableZdr.Gate.Proof.Files.WeightsOpen ProvableZdr.Gate.Proof.Files.fill_zero) hit,hit]
    split <;> exact replaceKnown old id 0 ps kept

private theorem openEffect {k : KernelData} {rs req} (old : CheckpointPages k.fileSystem) (op : Open.Choice k rs req) :
    CheckpointPages (Open.effect k rs req op).kernel.fileSystem := by
  have created (parent name md id) : CheckpointPages (k.fileSystem.createRegular parent name md id) :=
    replaceKnown old id 0 {} (fun _ => empty)
  cases op with
  | openedExisting _ _ _ file md _ _ _ next got =>
    cases open_target_kernel got
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> try exact old
    unfold KernelData.truncateFile
    split <;> first | exact old | exact truncateZero old _
  | created => exact created _ _ _ _
  | failed err why =>
    cases why <;> try exact old
    case createdAfterLookup => exact created _ _ _ _
    case truncation st => cases st <;> first | exact old | exact truncateZero old _

private theorem written {k : KernelData} {sz ps} (hit : k.fileSystem.contents.get? 7 = some (.known sz ps))
    (layout : VM.FilePageLayout k.backing ps) (old : CheckpointPages k.fileSystem)
    (cursor : 222 ≤ k.backing.nextPage) (pos : Nat) (bytes : List UInt8) :
    CheckpointPages (k.writeFile 7 pos bytes).fileSystem := by
  by_cases none_ : bytes = []
  · subst bytes; exact old
  obtain ⟨b,qs,write,extended,_⟩ := ModelWrite.writeFile_presync hit layout pos none_
  rw [write]
  apply synced
  · apply replaceKnown old
    intro _ i p found
    exact (extended.fresh found).elim (old sz ps hit i p) (Nat.le_trans cursor)
  · exact Nat.le_trans cursor extended.grows

private theorem writerStep {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (writer : ModelWriter ⟨s,d,u,es⟩)
    (old : CheckpointPages s.external.fileSystem) : CheckpointPages u.external.fileSystem := by
  obtain ⟨c,seen,pid,which⟩ := writer
  cases d <;> try contradiction
  case resume tid answers =>
    have eq := Pid1Entries.pid1ModelResumes_holds inv src step ⟨c,seen,pid,which⟩
    intro sz ps found; exact old sz ps (eq.trans found)
  case reply answers =>
    rcases which with ⟨nr,_⟩ | ⟨nr,f,file,target⟩
    · obtain ⟨r,dispatch,done_⟩ := pid1_dispatch inv.endpoint.pid1Process step seen pid
      rw [nr] at dispatch
      obtain ⟨tasks,_,v,out⟩ := open_dispatch_tables dispatch
      have frame := quiet_complete_frame out (fun _ row =>
        inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using row)) done_
      obtain ⟨source,rs,op,initial,actual⟩ := open_dispatch_effect dispatch
      rw [frame.filesystem,actual]
      exact openEffect (initial ▸ old) op
    · obtain ⟨_,k,last,_,grown,effect,tree,_⟩ := ModelWrite.reply_model_write src.machine step seen pid nr file target
      obtain ⟨same,cursor,_⟩ := grown.frame
      intro n tab row
      rw [tree] at row
      rcases effect with ⟨_,keep,_⟩ | ⟨sp,count,sz,ps,_,_,_,_,hit,_,wrote,_⟩
      · exact old n tab (by simpa only [keep,same] using row)
      · rw [wrote] at row
        have ly := (src.machine.file7.vm sz ps (same ▸ hit)).layout
        have layout : VM.FilePageLayout k.backing ps :=
          ⟨fun found => Nat.lt_of_lt_of_le (ly.allocated found) cursor,ly.unique⟩
        exact written hit layout (same ▸ old) (Nat.le_trans (reached_weights_cursor inv) cursor) _ _ n tab row

private theorem along {h s} (reach : Reached installed h s)
    (preserved : ∀ e ∈ h, CheckpointPages e.before.external.fileSystem → CheckpointPages e.after.external.fileSystem) :
    CheckpointPages s.external.fileSystem := by
  induction reach with
  | boot ok loaded =>
    intro sz ps found
    rw [(boot_files loaded).1] at found
    contradiction
  | @snoc h s d u es reach step ih =>
    exact preserved ⟨s,d,u,es⟩ (by simp) (ih (fun e mem => preserved e (List.mem_append_left _ mem)))

theorem pageFloorAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : ModelPagesAfterBoot s.external := by
  have held : CheckpointPages s.external.fileSystem := by
    apply along inv.reached
    intro e mem old
    rcases (inv.edges e mem).files.1 with quiet | writer
    · exact fun sz ps hit => old sz ps (quiet.1.trans hit)
    · obtain ⟨_,_,prior,facts,step⟩ := Pid1Entries.ModelFile.past_edge inv src mem
      exact writerStep prior facts step writer old
  intro c found page inside
  cases c with
  | unknown => cases inside
  | known n ps =>
    obtain ⟨⟨i,p⟩,member,rfl⟩ := List.mem_map.mp inside
    exact held n ps found i _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)

theorem inheritedAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (minor : Nat) (t : Task) (proc : Process) (present : s.external.process? t.process = some proc) :
    Loader.inheritedFailure (Sub.ExecIsolation.execLaunch s.external (loaderConfig minor) t proc).inherited = none :=
  inheritedAccepted inv src (pageFloorAt inv src) minor t proc present

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop

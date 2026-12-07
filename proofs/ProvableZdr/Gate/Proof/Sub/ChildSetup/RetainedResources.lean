import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetryResources

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack KernelFrame

/-- A retry may release descriptions whose last reference was in the old wait.
Every pipe still referenced by a descriptor slot keeps its complete description. -/
structure RetainedResources (k u : KernelData) : Prop where
  tables : u.fileTables = k.fileTables
  contexts : u.fsContexts = k.fsContexts
  tasks : ∀ id, (u.task? id).map (fun t => (t.fileTable,t.fsContext)) = (k.task? id).map (fun t => (t.fileTable,t.fsContext))
  pipes : ∀ id f p, MarkerRetry.Slotted k id → k.openFiles.openFiles.get? id = some f → f.target = .pipe p →
    u.openFiles.openFiles.get? id = some f

theorem MarkerResources.retained {k u} (h : MarkerResources k u) : RetainedResources k u :=
  ⟨h.tables,h.contexts,h.tasks,fun id f p _ => h.pipes id f p⟩

theorem RetainedResources.trans {k m u} (a : RetainedResources k m) (b : RetainedResources m u) :
    RetainedResources k u :=
  ⟨b.tables.trans a.tables,b.contexts.trans a.contexts,fun id => (b.tasks id).trans (a.tasks id),
    fun id f p slot hit kind => b.pipes id f p (slot.transfer a.tables) (a.pipes id f p slot hit kind) kind⟩

theorem RetainedResources.release {k u : KernelData} {xs es} (free : VM.NoKvm k) (net : OnlyVsockSockets k)
    (ran : k.releaseOpenFilesChecked xs = .ok (u,es)) : RetainedResources k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  refine (KernelData.releaseFold_trans
    (fun k s => RetainedResources k s ∧ VM.NoKvm s ∧ OnlyVsockSockets s)
    ⟨(MarkerResources.refl k).retained, free, net⟩ ?_ fold).1
  rintro s fd ⟨h, clean, sock⟩ gap
  have one : s.releaseOpenFileCheckedE fd =
      .ok (s.releaseOpenFile fd, KernelData.releaseOutputs s (s.releaseOpenFile fd)) := by
    rw [KernelData.releaseOpenFileCheckedE_of_gap gap]; rfl
  have stored := release_checked_storage clean sock one
  refine ⟨h.trans ⟨(Quiet.releaseChecked sock one).tables,
    (congrArg (fun p => p.2.2) (Files.release_checked_tables sock one)),
    fun _ => by simp only [KernelData.task?,stored.tasks],?_⟩, stored.free, stored.sockets⟩
  rintro id f p ⟨_,_,_,e,tab,slot,rfl⟩ hit kind
  exact releaseChecked_pipe clean sock one tab slot hit kind

theorem RetainedResources.channels {s u : KernelState} {tid p j} (h : RetainedResources s.external u.external)
    (old : SetupChannels s tid p j) : SetupChannels u tid p j := by
  obtain ⟨⟨before,fs,was,root,zero⟩,input,output,status,flag⟩ := old
  have same := h.tasks tid
  rw [was,Option.map_some] at same
  obtain ⟨after,found,fields⟩ := Option.map_eq_some_iff.mp same
  have table : after.fileTable = before.fileTable := congrArg Prod.fst fields
  have cwd : after.fsContext = before.fsContext := congrArg Prod.snd fields
  have descriptor {n pipe mode} (hit : descriptorFile? s tid n = some (Llama2c.pipeFile pipe mode)) :
      descriptorFile? u tid n = some (Llama2c.pipeFile pipe mode) := by
    simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit ⊢
    obtain ⟨src,atSrc,tab,tabled,e,slot,opened⟩ := hit
    cases Option.some.inj (was.symm.trans atSrc)
    exact ⟨after,found,tab,by simpa only [KernelData.fileTable?,h.tables,table] using tabled,e,slot,
      h.pipes _ _ pipe ⟨_,_,_,e,tabled,slot,rfl⟩ opened rfl⟩
  exact ⟨⟨after,fs,found,by simpa only [KernelData.fsContext?,h.contexts,cwd] using root,zero⟩,
    descriptor input,descriptor output,descriptor status,by
      simpa only [descriptorCloexec,found,was,Option.bind_eq_bind,Option.bind_some,table,KernelData.fileTable?,h.tables] using flag⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup

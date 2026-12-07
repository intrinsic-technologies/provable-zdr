import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra ChildTrack

/-- A peer keeps its own table and cwd. A pipe description is needed only
when that table still holds its slot. -/
structure PeerChannels (k u : KernelData) (before after : Task) : Prop where
  table : u.fileTable? after.fileTable = k.fileTable? before.fileTable
  cwd : u.fsContext? after.fsContext = k.fsContext? before.fsContext
  pipe : ∀ tab fd e file p, k.fileTable? before.fileTable = some tab → tab.descriptors.get? fd = some e →
    k.openFiles.openFiles.get? e.openFileId = some file → file.target = .pipe p →
    u.openFiles.openFiles.get? e.openFileId = some file

theorem PeerChannels.trans {k m u a b c} (first : PeerChannels k m a b) (last : PeerChannels m u b c) :
    PeerChannels k u a c where
  table := last.table.trans first.table
  cwd := last.cwd.trans first.cwd
  pipe tab fd e f p atTab slot opened kind := last.pipe tab fd e f p (first.table.trans atTab) slot
    (first.pipe tab fd e f p atTab slot opened kind) kind

theorem MarkerResources.peer {k u tid after} (rows : MarkerResources k u) (found : u.task? tid = some after) :
    ∃ before, k.task? tid = some before ∧ PeerChannels k u before after := by
  have same := rows.tasks tid
  rw [found,Option.map_some] at same
  obtain ⟨before,was,fields⟩ := Option.map_eq_some_iff.mp same.symm
  have files : before.fileTable = after.fileTable := congrArg Prod.fst fields
  have fs : before.fsContext = after.fsContext := congrArg Prod.snd fields
  exact ⟨before,was,by simp only [KernelData.fileTable?,rows.tables,files],by
    simp only [KernelData.fsContext?,rows.contexts,fs],fun _ _ _ f p _ _ opened kind => rows.pipes _ f p opened kind⟩

theorem PeerChannels.descriptor {s u : KernelState} {before after tid} (rows : PeerChannels s.external u.external before after)
    (was : s.external.task? tid = some before) (found : u.external.task? tid = some after) (n : Nat) :
    descriptorId u tid n = descriptorId s tid n := by
  simp only [descriptorId,found,was,Option.bind_eq_bind,Option.bind_some,rows.table]

theorem PeerChannels.setup {s u : KernelState} {before after tid p j} (rows : PeerChannels s.external u.external before after)
    (was : s.external.task? tid = some before) (found : u.external.task? tid = some after)
    (table : SetupTable s tid j) (channels : SetupChannels s tid p j) : SetupTable u tid j ∧ SetupChannels u tid p j := by
  obtain ⟨task,tab,i,o,a,b,fi,fo,atTask,atTab,inFile,inPipe,mi,outFile,outPipe,mo,apart,bound,flags,stdin,stdout,stderr,original,fifth⟩ := table
  cases Option.some.inj (was.symm.trans atTask)
  have keepIn : u.external.openFiles.openFiles.get? i = some fi := by
    by_cases started : 0 < j
    · exact rows.pipe tab 0 ⟨i,false⟩ fi a atTab (stdin started) inFile inPipe
    · exact rows.pipe tab 2 ⟨i,true⟩ fi a atTab (original (by omega)) inFile inPipe
  have keepOut := rows.pipe tab 5 ⟨o,true⟩ fo b atTab fifth outFile outPipe
  have descriptor {n pipe mode} (hit : descriptorFile? s tid n = some (Llama2c.pipeFile pipe mode)) :
      descriptorFile? u tid n = some (Llama2c.pipeFile pipe mode) := by
    simp only [descriptorFile?,was,found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at hit ⊢
    obtain ⟨t,look,e,slot,opened⟩ := hit
    exact ⟨t,rows.table.trans look,e,slot,rows.pipe t n e _ pipe look slot opened rfl⟩
  obtain ⟨⟨_,fs,atTask,atFs,cwd⟩,input,output,status,flag⟩ := channels
  cases Option.some.inj (was.symm.trans atTask)
  exact ⟨⟨after,tab,i,o,a,b,fi,fo,found,rows.table.trans atTab,keepIn,inPipe,mi,keepOut,outPipe,mo,apart,bound,
    flags,stdin,stdout,stderr,original,fifth⟩,
    ⟨after,fs,found,rows.cwd.trans atFs,cwd⟩,descriptor input,descriptor output,descriptor status,by
      simpa only [descriptorCloexec,was,found,Option.bind_eq_bind,Option.bind_some,rows.table] using flag⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup

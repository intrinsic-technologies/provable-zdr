import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadSeed
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedSetupClaims

/-! # The descriptor relation at the accepted exec

`SeedFiles` asks for `FilePair ⟨tid,source,sink,some u,[]⟩ u loaded` at the child's accepted exec,
for every compatible standalone launch. The launch fixes most of it:

* descriptors 0 to 4: `runqLaunch` gives the projected table `[(0,r),(1,w),(2,w)]`, descriptor 0
  on `source` and descriptor 1 on `sink`; the projection keeps the joint table and descriptors
  (`project_exec_table`, `project_exec_fd`); the standalone loader installs the deployment's table;
* the installed slots below the descriptor limit: both tables hold exactly 0, 1 and 2;
* the input bytes: the projection keeps the joint input pipe's bytes (`sourceAtExec`), and the
  standalone input pipe is the deployment's single chunk.

Two joint facts at the exec are not carried by the launch, the seed window or the invariant, and
are explicit hypotheses of `seedFilesOf`: the joint input pipe holds at most one chunk
(`SeedInputChunk`), and the joint child's table reserves no slot below the descriptor limit
(`SeedNoReserved`). Both are stated in `SeedSetupClaims`. The second is no longer read:
lean-x86's `OpenSlotBits` compares installed slots only. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A table whose entries are the three stdio slots, with 1 and 2 sharing an entry. -/
private theorem stdioGet {table : FileTable} {a b : DescriptorEntry}
    (rows : table.descriptors.toList = [(0,a),(1,b),(2,b)]) (n : Nat) :
    table.descriptors.get? n = if n = 0 then some a else if n = 1 ∨ n = 2 then some b else none := by
  have listed (k : Nat) (e : DescriptorEntry) (m : (k,e) ∈ [(0,a),(1,b),(2,b)]) :
      table.descriptors.get? k = some e := by
    rw [← rows] at m
    rw [Std.TreeMap.get?_eq_getElem?]
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp m
  cases found : table.descriptors.get? n with
  | some e =>
    rw [Std.TreeMap.get?_eq_getElem?] at found
    have m := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    rw [rows] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  | none =>
    by_cases zero : n = 0
    · subst zero; rw [listed 0 a (by simp)] at found; cases found
    by_cases one : n = 1
    · subst one; rw [listed 1 b (by simp)] at found; cases found
    by_cases two : n = 2
    · subst two; rw [listed 2 b (by simp)] at found; cases found
    simp [zero,one,two]

private theorem fileAt {k : KernelState} {tid : Tid} {t : Task} {table : FileTable}
    (row : k.external.task? tid = some t) (tab : k.external.fileTable? t.fileTable = some table)
    (n : Nat) :
    descriptorFile? k tid n =
      (table.descriptors.get? n).bind fun e => k.external.openFiles.openFiles.get? e.openFileId := by
  unfold descriptorFile?
  simp only [row,tab,Option.bind_eq_bind,Option.bind_some]

/-- One chunk at most, with the given nonempty bytes, is exactly that chunk. -/
private theorem singleChunk {p : LinuxUser.Pipe} {bytes : List UInt8} (one : p.buffers.length ≤ 1)
    (flat : p.buffers.flatMap LinuxUser.Pipe.Buffer.bytes = bytes) (nonempty : bytes ≠ []) :
    p.buffers.map LinuxUser.Pipe.Buffer.bytes = [bytes] := by
  cases hb : p.buffers with
  | nil =>
    rw [hb] at flat
    exact absurd flat.symm (by simpa using nonempty)
  | cons first rest =>
    cases rest with
    | nil =>
      rw [hb] at flat
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at flat
      simp [flat]
    | cons _ _ =>
      rw [hb] at one
      simp at one

/-- The standalone loader's descriptor table, open descriptions and input pipe. -/
private theorem soloRows {loaded tid lim root sys user nrOpen body}
    (stand : Llama2c.LaunchFor engineElf loaded tid (Llama2c.deployment lim root sys user nrOpen)
      lim body sys user soloPorts) :
    ∃ t table, loaded.external.task? tid = some t ∧ loaded.external.fileTable? t.fileTable = some table ∧
      table.descriptors.toList = [(0,⟨0,false⟩),(1,⟨1,false⟩),(2,⟨1,false⟩)] ∧
      loaded.external.openFiles.openFiles.get? 0 = some (Llama2c.pipeFile 0 0) ∧
      loaded.external.openFiles.openFiles.get? 1 = some (Llama2c.pipeFile 1 1) := by
  obtain ⟨t,table,row,tab,listed,_⟩ := stand.descriptorView
  have rows : table.descriptors.toList = [(0,⟨0,false⟩),(1,⟨1,false⟩),(2,⟨1,false⟩)] := by
    apply listed.trans
    change (Llama2c.descriptors.descriptors.filter (fun _ e => !e.closeOnExec)).toList = _
    rw [Std.TreeMap.toList_filter]
    rfl
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  obtain ⟨_,eq⟩ := VM.load_eq_build exe _ _ choice _ built
  have opened : loaded.external.openFiles =
      (Loader.closeOnExec (Llama2c.deployment lim root sys user nrOpen).inherited).2 := by
    rw [eq]; rfl
  have deployed : (Loader.closeOnExec (Llama2c.deployment lim root sys user nrOpen).inherited).2 =
      (Llama2c.deployment lim root sys user nrOpen).inherited.openFiles := by
    unfold Loader.closeOnExec
    rfl
  refine ⟨t,table,row,tab,rows,?_,?_⟩ <;> rw [opened,deployed] <;> rfl

/-- The descriptor relation at the accepted exec, from the two joint facts the launch does not
carry. -/
theorem seedFilesOf (chunk : SeedInputChunk) (_clear : SeedNoReserved) : SeedFilesSrc := by
  intro h s w answers u es tid i q source sink b req weights loaded inv src step hit active record
    child input output origin launch
  have stand := launch.2.1
  obtain ⟨start,proj,_,_,⟨pt,tab,r,wr,ptAt,tabAt,rows,_⟩,stdin,stdout,_,_,_,_,_⟩ := launch.2.2
  obtain ⟨jt,st,table,jrow,srow,jtab,stab⟩ := project_exec_table proj
  obtain rfl := Option.some.inj (ptAt.symm.trans srow)
  obtain rfl := Option.some.inj (tabAt.symm.trans stab)
  obtain ⟨sk,stable,srow',stab',srows,file0,file1⟩ := soloRows stand
  have joint0 : descriptorFile? u tid 0 = some (Llama2c.pipeFile source 0) :=
    (project_exec_fd proj 0).symm.trans stdin
  have joint1 : descriptorFile? u tid 1 = some (Llama2c.pipeFile sink 1) :=
    (project_exec_fd proj 1).symm.trans stdout
  have joint2 : descriptorFile? u tid 2 = descriptorFile? u tid 1 := by
    rw [fileAt jrow jtab 2,fileAt jrow jtab 1,stdioGet rows 2,stdioGet rows 1]
    simp
  have jointHigh (n : Nat) (high : 3 ≤ n) : descriptorFile? u tid n = none := by
    rw [fileAt jrow jtab n,stdioGet rows n]
    simp [show n ≠ 0 by omega,show n ≠ 1 by omega,show n ≠ 2 by omega]
  have solo (n : Nat) : descriptorFile? loaded tid n =
      if n = 0 then some (Llama2c.pipeFile 0 0) else if n = 1 ∨ n = 2 then some (Llama2c.pipeFile 1 1)
      else none := by
    rw [fileAt srow' stab' n,stdioGet srows n]
    by_cases zero : n = 0
    · simp only [ite_eq_left zero,Option.bind_some]
      exact file0
    by_cases low : n = 1 ∨ n = 2
    · simp only [ite_eq_right zero,ite_eq_left low,Option.bind_some]
      exact file1
    · simp only [ite_eq_right zero,ite_eq_right low,Option.bind_none]
  refine ⟨?_,?_,?_⟩
  · intro fd mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · rw [joint0,solo 0]; rfl
    · rw [joint1,solo 1]; rfl
    · rw [joint2,joint1,solo 2]; rfl
    · rw [jointHigh 3 (by decide),solo 3]; rfl
    · rw [jointHigh 4 (by decide),solo 4]; rfl
  · intro jt' st' a b' atJ atS tabJ tabS n _lt
    obtain rfl := Option.some.inj (atJ.symm.trans jrow)
    obtain rfl := Option.some.inj (tabJ.symm.trans jtab)
    obtain rfl := Option.some.inj (atS.symm.trans srow')
    obtain rfl := Option.some.inj (tabS.symm.trans stab')
    rw [stdioGet rows n,stdioGet srows n]
    by_cases zero : n = 0 <;> by_cases low : n = 1 ∨ n = 2 <;> simp [zero,low]
  · obtain ⟨queue,_⟩ := soloReadOpenSeed stand
    have bytes := sourceAtExec launch rfl
    have nonempty : Llama2c.stdin (promptField req 0).toList (promptField req 512).toList ≠ [] := by
      simp [Llama2c.stdin]
    have soloBytes : Llama2c.pipeBytes loaded soloPorts.source =
        Llama2c.stdin (promptField req 0).toList (promptField req 512).toList := by
      simp [Llama2c.pipeBytes,queue]
    cases row : u.external.pipe? source with
    | none =>
      have empty : Llama2c.pipeBytes u source = [] := by simp [Llama2c.pipeBytes,row]
      exact absurd (empty.symm.trans (bytes.trans soloBytes)) (Ne.symm nonempty)
    | some p =>
      have one := chunk inv src step hit active record child input p row
      have flat : p.buffers.flatMap LinuxUser.Pipe.Buffer.bytes =
          Llama2c.stdin (promptField req 0).toList (promptField req 512).toList := by
        have joint : Llama2c.pipeBytes u source = p.buffers.flatMap LinuxUser.Pipe.Buffer.bytes := by
          simp [Llama2c.pipeBytes,row]
        exact joint.symm.trans (bytes.trans soloBytes)
      refine ⟨p,_,row,queue,?_,one⟩
      rw [singleChunk one flat nonempty]
      rfl

/-- `SeedFiles` from the two setup claims. -/
theorem seedFilesSrc : SeedFilesSrc := seedFilesOf seedInputChunk seedNoReserved

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

import ProvableZdr.Gate.TraceProofs.OpenAgree
import ProvableZdr.Gate.Contracts.Launch.Projection
import ProvableZdr.Gate.Proof.FaithfulFacts
import LinuxUserProofs.VM.LoadImage

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate
open LinuxUser LinuxUserPrelude LinuxUserProofs ProvableZdr.Gate.Proof

/-- The loader installs the close-on-exec open-file table, keeping the
offsets and flags of the retained stdin and stdout descriptions. -/
private theorem loaded_file {elf : Prelude.Bytes.Chunked} {s tid l lim body sys user ports}
    (launch : Llama2c.LaunchFor elf s tid l lim body sys user ports) (fd : Nat) :
    descriptorFile? s tid fd = keptFile? l fd := by
  obtain ⟨t,tab,task,table,rows,_⟩ := launch.descriptorView
  obtain ⟨exe,ch,_,_,ran⟩ := launch.loaded
  have files : s.external.openFiles = (Loader.closeOnExec l.inherited).2 := by
    unfold Loader.load at ran
    dsimp only at ran
    repeat' split at ran
    all_goals first | contradiction | (cases ran; rfl)
  have «slots» : tab.descriptors.get? fd = (Loader.closeOnExec l.inherited).1.descriptors.get? fd := by
    cases hit : tab.descriptors.get? fd with
    | some e =>
      exact Eq.symm (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp
        (rows ▸ Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit))
    | none =>
      cases other : (Loader.closeOnExec l.inherited).1.descriptors.get? fd with
      | none => rfl
      | some e =>
        have back : tab.descriptors[fd]? = some e := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp
          (rows.symm ▸ Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr other)
        cases hit.symm.trans back
  simp only [descriptorFile?,keptFile?,task,table,Option.bind_eq_bind,Option.bind_some,«slots»,files]

/-- Only offsets and flags of the two joint pipe descriptions enter
descriptor correspondence. Stderr aliases stdout on both sides. -/
theorem OpenAgree.of_stdio {elf : Prelude.Bytes.Chunked} {joint solo : KernelState} {tid l lim body sys user ports}
    (launch : Llama2c.LaunchFor elf solo tid l lim body sys user ports) {jt common r w input output}
    (jtask : joint.external.task? tid = some jt) (jtable : joint.external.fileTable? jt.fileTable = some common)
    (rows : common.descriptors.toList = [(0,⟨r,false⟩),(1,⟨w,false⟩),(2,⟨w,false⟩)])
    (jointIn : joint.external.openFiles.openFiles.get? r = some input)
    (jointOut : joint.external.openFiles.openFiles.get? w = some output)
    (inputOffset : input.offset = 0) (inputStatus : input.status = 0)
    (outputOffset : output.offset = 0) (outputStatus : output.status = 1) : OpenAgree tid joint.external solo.external := by
  have soloIn := (loaded_file launch 0).trans launch.inputFd
  have soloOut := (loaded_file launch 1).trans launch.outputFd
  obtain ⟨t,tab,task,table,copy,_⟩ := launch.descriptorView
  obtain ⟨sr,sw,ids⟩ := launch.fds
  have soloRows := copy.trans ids
  have slot {fd : Nat} {x : DescriptorEntry} (mem : (fd,x) ∈ common.descriptors.toList) :
      common.descriptors[fd]? = some x := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  have stdinRow := slot (fd := 0) (x := ⟨r,false⟩) (by simp [rows])
  have stdoutRow := slot (fd := 1) (x := ⟨w,false⟩) (by simp [rows])
  have stderrRow := slot (fd := 2) (x := ⟨w,false⟩) (by simp [rows])
  have sIn : tab.descriptors[0]? = some ⟨sr,false⟩ :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (by simp [soloRows])
  have sOut : tab.descriptors[1]? = some ⟨sw,false⟩ :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (by simp [soloRows])
  simp only [descriptorFile?,task,table,Std.TreeMap.get?_eq_getElem?,sIn,sOut,
    Option.bind_eq_bind,Option.bind_some] at soloIn soloOut
  constructor
  intro j s jtab stab fd se f atJoint atSolo tableJ tableS sslot opened
  cases Option.some.inj (atJoint.symm.trans jtask)
  cases Option.some.inj (atSolo.symm.trans task)
  cases Option.some.inj (tableJ.symm.trans jtable)
  cases Option.some.inj (tableS.symm.trans table)
  have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr sslot
  simp only [soloRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases Option.some.inj (opened.symm.trans soloIn)
    exact ⟨_,_,stdinRow,jointIn,inputOffset,inputStatus⟩
  · cases Option.some.inj (opened.symm.trans soloOut)
    exact ⟨_,_,stdoutRow,jointOut,outputOffset,outputStatus⟩
  · cases Option.some.inj (opened.symm.trans soloOut)
    exact ⟨_,_,stderrRow,jointOut,outputOffset,outputStatus⟩

/-- The two launch tables may use different pipe IDs. File descriptors 0, 1
and 2 have corresponding open descriptions with equal offsets and flags. -/
theorem OpenAgree.at_launch {gate b req weights run loaded joint}
    (launch : runqLaunch gate b req weights run loaded) (started : run.jointStart = some joint) :
    OpenAgree run.tid joint.external loaded.external := by
  have shape := launch.2.2
  rw [started] at shape
  obtain ⟨start,projected,_,_,⟨pt,ptab,r,w,ptAt,ptabAt,rows,_⟩,stdin,stdout,_⟩ := shape
  obtain ⟨jt,st,common,jtask,stask,jtable,stable⟩ := project_exec_table projected
  have sameTask := Option.some.inj (stask.symm.trans ptAt)
  rw [sameTask] at stable
  have sameTable := Option.some.inj (stable.symm.trans ptabAt)
  rw [← sameTable] at rows
  have jointIn := (project_exec_fd projected 0).symm.trans stdin
  have jointOut := (project_exec_fd projected 1).symm.trans stdout
  have atSlot {fd : Nat} {entry : DescriptorEntry} {f : OpenFile}
      (slot : (fd,entry) ∈ common.descriptors.toList) (opened : descriptorFile? joint run.tid fd = some f) :
      joint.external.openFiles.openFiles.get? entry.openFileId = some f := by
    have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp slot
    simpa only [descriptorFile?,jtask,jtable,Std.TreeMap.get?_eq_getElem?,found,Option.bind_eq_bind,
      Option.bind_some] using opened
  have fin := atSlot (entry := ⟨r,false⟩) (by simp [rows]) jointIn
  have fout := atSlot (entry := ⟨w,false⟩) (by simp [rows]) jointOut
  exact OpenAgree.of_stdio launch.2.1 jtask jtable rows fin fout rfl rfl rfl rfl

/-- Both output queues are empty at a successful engine launch. -/
theorem runqLaunch_initial_sink {gate b req weights run loaded joint}
    (launch : runqLaunch gate b req weights run loaded) (started : run.jointStart = some joint) :
    Llama2c.pipeBytes joint run.sink = Llama2c.pipeBytes loaded soloPorts.sink := by
  obtain ⟨_, standalone, actual⟩ := launch
  rw [started] at actual
  obtain ⟨start, projected, _, _, _, _, _, _, _, _, _, empty⟩ := actual
  obtain ⟨_, outPipe, _, _, _, _, found, buffers, _⟩ := standalone.queues
  rw [← projectStart_pipeBytes projected (Or.inr rfl), empty]
  simp [Llama2c.pipeBytes, found, buffers]

end ProvableZdr.Gate.FrameProofs

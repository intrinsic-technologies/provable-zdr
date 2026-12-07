import ProvableZdr.Gate.Proof.Sub.MTruncate.WriteSignal
import ProvableZdr.Gate.Proof.Files.ModelData
import ProvableZdr.Gate.Proof.Files.ModelWriteKernel
import ProvableZdr.Gate.Proof.Files.ModelOpenKernel
import ProvableZdr.Gate.Proof.Files.ModelAppendStore
import ProvableZdr.Gate.Proof.Files.ModelWriteBuffer
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Proof.Files.PrivateReturn
import ProvableZdr.Gate.Proof.Machine.CallPolicyVsock
import ProvableZdr.Gate.Proof.Machine.CallPolicyWaitFiles
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

/-! # Kernel facts for the model file's data evidence

PID 1's `write(2)` on inode 7 and its exclusive create at a reached state. The
kernel lemmas take the forward machine invariant as an explicit hypothesis. The
theorems named by `ModelData.lean` read it from `Invariant.sourceFacts`. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files

namespace ModelWrite

/-- Copy of the private `CallPolicy.pipeTarget`. -/
private theorem pipeTarget {k : KernelData} {id f}
    (valid : (k.openFiles.openFiles.get? id).any (fun opened => opened.target.testPipe matches .is _) = true)
    (hit : k.openFiles.openFiles.get? id = some f) : ∃ p, f.target = .pipe p := by
  rw [hit] at valid
  simp only [Option.any_some] at valid
  cases kind : f.target <;> simp [kind, OpenTarget.testPipe] at valid ⊢

/-- The description a PID-1 retry retains is a pipe or a socket, never a
regular file. This is `CallPolicy.resumeWrite` with its target stated. -/
theorem resume_target {s u : KernelState} {ans es c f} (mi : MachineInv s)
    (step : Engine.step P s (.resume pid1 ans) = .next u es)
    (call : (Edge.mk s (.resume pid1 ans) u es).call = some c)
    (file : (Edge.mk s (.resume pid1 ans) u es).callFile c = some f) :
    (∃ p, f.target = .pipe p) ∨ ∃ sock, f.target = .socket sock := by
  obtain ⟨_, task, entry, wait, found, phase, _⟩ := Contracts.Attempt.call_resume rfl call
  obtain ⟨_, facts⟩ := mi.procs
  have gate := facts.waits pid1 task entry wait found phase
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2
    (pid1, task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  have valid : s.external.taskWaitValid wait = true := by
    simpa only [phase] using (Bool.and_eq_true_iff.mp row).2
  have retained : wait.references.head?.bind s.external.openFiles.openFiles.get? = some f := by
    simpa only [Edge.callFile, found, Task.heldWait, phase, Option.bind_eq_bind, Option.bind_some] using file
  have finish {id} (held : s.external.openFiles.openFiles.get? id = some f)
      (hasPipe : (s.external.openFiles.openFiles.get? id).any
        (fun opened => opened.target.testPipe matches .is _) = true) :
      (∃ p, f.target = .pipe p) ∨ ∃ sock, f.target = .socket sock := .inl (pipeTarget hasPipe held)
  cases wait <;> try contradiction
  all_goals first
    | exact finish retained valid
    | exact finish retained (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp valid).1).1).1
    | solve | cases retained
    | skip
  case socket w =>
    cases w <;> try contradiction
    rcases CallPolicy.vsockWrite mi step found phase file with sock | ⟨child,_⟩
    · exact .inr sock
    · exact (child rfl).elim

theorem count_toInt {count : Nat} (le : count ≤ maxRwCount) : (BitVec.ofNat 64 count).toInt = count := by
  have cap : maxRwCount = 0x7ffff000 := rfl
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- The accepted reply to PID 1's write on inode 7: its result is the value the
handler returned, and the successor holds the handler's storage. -/
theorem reply_model_write {s u answers es c f} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some f) (target : f.target = .file 7) :
    ∃ v k' last, c.result = some v.toInt ∧
      Grown (Write.execute (Write.Arguments.decode c.args)) s.external k' ∧
      Body k' c.args.arg2.toNat f v last ∧ u.external.fileSystem = last.fileSystem ∧
      ∀ p off, off < BackingStore.pageSize → u.external.backing.read p off = last.backing.read p off := by
  obtain ⟨g,got,model,fd⟩ := weights_reply_description call ⟨f,file,target⟩
  cases Option.some.inj (file.symm.trans got)
  have active : s.external.current = some pid1 := (actor_of_call call).trans (congrArg some pid)
  obtain ⟨r,dispatch,done_⟩ := pid1_dispatch mi.pid1.pid1Process step call pid
  rw [nr] at dispatch
  obtain ⟨v,k',last,returned,grown,effect,tree,back,tasks,_⟩ := model_write_dispatch target fd
    (size_signal_dropped mi.pid1.pid1Process mi.pid1.pid1Quiet active mi.defaultActions) dispatch
  have live (t : Task) (found : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseq = none := by
    have source : s.external.task? pid1 = some t := by simpa only [KernelData.task?,tasks] using found
    exact ⟨mi.pid1.pid1Quiet.not_pending source,mi.childCalls.rseq pid1 t source⟩
  have result := quiet_reply_result call pid returned (fun t found => (live t found).1) done_
  have frame := quiet_return_unregistered (protectedPage := fun _ => True) returned live done_
  refine ⟨v,k',last,result,grown,effect,frame.tree.trans tree,fun p off inPage => ?_⟩
  rw [frame.bytes p trivial off inPage, back]

/-- `ModelWriteQuiet` from the forward machine invariant. -/
theorem write_quiet_of_machine {e : Edge} {c : Call} {f : OpenFile} (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1) (file : e.callFile c = some f)
    (target : f.target = .file 7) (quiet : c.result = none ∨ c.result = some (-4)) : UnchangedModel e := by
  obtain ⟨s,d,u,es⟩ := e
  rcases Contracts.Attempt.call_cases call with ⟨answers,decision,_⟩ | ⟨answers,decision⟩
  · change d = .reply answers at decision
    subst d
    obtain ⟨v,k',last,result,grown,effect,tree,back⟩ := reply_model_write mi step call pid nr file target
    obtain ⟨sameTree,_,bytes⟩ := grown.frame
    rcases effect with ⟨_,contents,backing⟩ | ⟨_,count,_,_,_,positive,bounded,value,_⟩
    · have row : u.external.fileSystem.contents = s.external.fileSystem.contents := by
        rw [tree,contents,sameTree]
      refine ⟨by rw [row],?_⟩
      intro content found p member off inPage
      have allocated : p < s.external.backing.nextPage := by
        cases content with
        | unknown _ => cases member
        | known size pages =>
          obtain ⟨⟨i,q⟩,cell,rfl⟩ := List.mem_map.mp member
          exact (mi.file7.vm size pages found).layout.allocated
            (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp cell)
      change s.external.backing.read p off = u.external.backing.read p off
      rw [back p off inPage, backing, bytes p allocated off inPage]
    · rw [value] at result
      rw [count_toInt bounded] at result
      rcases quiet with none | interrupted
      · rw [result] at none; cases none
      · rw [result] at interrupted
        have eq := Option.some.inj interrupted
        omega
  · change d = .resume c.tid answers at decision
    subst d
    rw [pid] at call file step
    rcases resume_target mi step call file with ⟨_,pipe⟩ | ⟨_,sock⟩
    · rw [target] at pipe; cases pipe
    · rw [target] at sock; cases sock

/-- The accepted reply to a PID-1 write on inode 7 that returns a positive
count appends the bytes its committed run read from the buffer. `buffer` names
those bytes in the state that run started from, which stack retries may have
grown from the entry state. -/
theorem reply_append {s u : KernelState} {answers es} {c : Call} {f : OpenFile} {n : Int}
    {old : List UInt8} {bytes : ByteArray} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some f) (target : f.target = .file 7)
    (result : c.result = some n) (pos : 0 < n) (data : FileData s 7 old) (offset : f.offset = old.length)
    (buffer : ∀ k' space, Grown (Write.execute (Write.Arguments.decode c.args)) s.external k' →
      k'.currentSpace? = some space →
      (space.readPrefix k'.backing .read c.args.arg2.toNat n.toNat).bytes = bytes.toList) :
    FileData u 7 (old ++ bytes.toList) := by
  obtain ⟨v,k',last,value,grown,effect,tree,back⟩ := reply_model_write mi step call pid nr file target
  obtain ⟨sameTree,cursor,kept⟩ := grown.frame
  obtain ⟨pages,found,dense,read⟩ := data
  have returned : n = v.toInt := Option.some.inj (result.symm.trans value)
  rcases effect with ⟨small,_,_⟩ |
    ⟨space,count,size,pages',selected,positive,bounded,rfl,found',length,contents,backing⟩
  · rcases small with neg | zero
    · change v.toInt < 0 at neg
      omega
    · rw [zero] at returned
      change n = 0 at returned
      omega
  · rw [count_toInt bounded] at returned
    subst returned
    have source : (space.readPrefix k'.backing .read c.args.arg2.toNat count).bytes = bytes.toList :=
      buffer k' space grown selected
    rw [sameTree] at found'
    cases Option.some.inj (found.symm.trans found')
    simp only [offset, ite_self, source] at contents backing
    have entry := (mi.file7.vm old.length pages found).layout
    have layout : LinuxUserProofs.VM.FilePageLayout k'.backing pages :=
      ⟨fun cell => Nat.lt_of_lt_of_le (entry.allocated cell) cursor,entry.unique⟩
    have read' : FileContents.read (.known old.length pages) k'.backing 0 old.length = some old := by
      rw [← read]
      exact read_congr (fun i p cell off inPage => kept p (entry.allocated cell) off inPage)
    have nonempty : bytes.toList ≠ [] := by
      intro empty
      rw [source, empty] at length
      exact absurd length.symm (Nat.ne_of_gt positive)
    obtain ⟨final,row,full,readback⟩ := append_file (k := k') (by rw [sameTree]; exact found) layout dense
      read' nonempty
    refine ⟨final,?_,full,?_⟩
    · change u.external.fileSystem.contents.get? 7 = _
      rw [tree, contents]
      exact row
    · rw [← readback]
      exact read_congr (fun i p _ off inPage => by rw [back p off inPage, backing])

/-- What `memory` reports for PID 1: the readable bytes of its address space. -/
private theorem memory_bytes {s : KernelState} {addr n : Nat} {bytes : ByteArray}
    (read : memory s pid1 addr n = some bytes) :
    ∃ t sp, s.external.task? pid1 = some t ∧ s.external.space? t.space = some sp ∧
      (sp.readPrefix s.external.backing .read addr n).bytes.length = n ∧
      bytes.toList = (sp.readPrefix s.external.backing .read addr n).bytes := by
  cases task : s.external.task? pid1 with
  | none => simp [memory, task] at read
  | some t =>
    cases space : s.external.space? t.space with
    | none => simp [memory, task, space] at read
    | some sp =>
      by_cases len : (sp.readPrefix s.external.backing .read addr n).bytes.length = n
      · simp [memory, task, space, len] at read
        have eq : some (octets (sp.readPrefix s.external.backing .read addr n).bytes) = some bytes := read
        exact ⟨t,sp,rfl,space,len,by rw [← Option.some.inj eq, Contracts.Attempt.toList_octets]⟩
      · simp [memory, task, space, len] at read
        have absent : (none : Option ByteArray) = some bytes := read
        cases absent

/-- `ModelWriteAppends` from the forward machine invariant and PID 1's address
space identity. A resumed call never names inode 7. On a reply, the committed
run of the handler read the bytes the entry state holds at the buffer, whatever
stack growth preceded it. -/
theorem append_of_machine {e : Edge} {c : Call} {f : OpenFile} {n : Int} {old : List UInt8}
    {bytes : ByteArray} (mi : MachineInv e.before)
    (pidSpace : ∀ t, e.before.external.task? pid1 = some t → t.space = ⟨0⟩)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1) (file : e.callFile c = some f)
    (target : f.target = .file 7) (result : c.result = some n) (pos : 0 < n)
    (data : FileData e.before 7 old) (offset : f.offset = old.length)
    (source : memory e.before pid1 c.args.arg2.toNat n.toNat = some bytes) :
    FileData e.after 7 (old ++ bytes.toList) := by
  obtain ⟨s,d,u,es⟩ := e
  rcases Contracts.Attempt.call_cases call with ⟨answers,decision,_⟩ | ⟨answers,decision⟩
  · change d = .reply answers at decision
    subst d
    obtain ⟨t,sp,task,vm,full,listed⟩ := memory_bytes source
    obtain ⟨g,got,_,fd⟩ := weights_reply_description call ⟨f,file,target⟩
    cases Option.some.inj (file.symm.trans got)
    have active : s.external.current = some pid1 := (actor_of_call call).trans (congrArg some pid)
    have current : s.external.currentTask? = some t := by
      simp only [KernelData.currentTask?, active, Option.bind_some]
      exact task
    have below : ∀ q pb : Nat, (sp.pages[q]?).bind (·.backing) = some pb →
        pb < s.external.backing.nextPage :=
      mi.peerPages.2.parent sp (by rw [← pidSpace t task]; exact vm)
    refine reply_append mi step call pid nr file target result pos data offset ?_
    intro k' space grown selected
    obtain ⟨here,sp',found,same⟩ := grown_buffer (n := n.toNat) target fd
      (size_signal_dropped mi.pid1.pid1Process mi.pid1.pid1Quiet active mi.defaultActions)
      current vm below full grown
    have chosen : k'.currentSpace? = some sp' := by
      simp only [KernelData.currentSpace?, here, Option.bind_some]
      exact found
    cases Option.some.inj (selected.symm.trans chosen)
    rw [listed]
    exact same
  · change d = .resume c.tid answers at decision
    subst d
    rw [pid] at call file step
    rcases resume_target mi step call file with ⟨_,pipe⟩ | ⟨_,sock⟩
    · rw [target] at pipe; cases pipe
    · rw [target] at sock; cases sock

end ModelWrite

namespace ModelOpen

/-- `ModelOpenQuiet` from the forward machine invariant and the retained
arguments of PID 1's blocked calls. PID 1 never blocks in an open, so the call
is a reply. A reply always returns, and an exclusive create cannot reach an
inode that already has a contents row. -/
theorem open_quiet_of_machine {h : List Edge} {e : Edge} {c : Call} (mi : MachineInv e.before)
    (stop : Extra.KernelStop h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (quiet : (c.args.arg2 = 0x800c1 ∧ (e.before.external.fileSystem.contents.get? 7).isSome = true) ∨
      c.result = none) : UnchangedModel e := by
  obtain ⟨s,d,u,es⟩ := e
  rcases Contracts.Attempt.call_cases call with ⟨answers,decision,_⟩ | ⟨answers,decision⟩
  · change d = .reply answers at decision
    subst d
    obtain ⟨r,dispatch,done_⟩ := pid1_dispatch mi.pid1.pid1Process step call pid
    rw [nr] at dispatch
    obtain ⟨tasks,_,v,returned⟩ := open_dispatch_tables dispatch
    have live (t : Task) (found : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseq = none := by
      have source : s.external.task? pid1 = some t := by simpa only [KernelData.task?,tasks] using found
      exact ⟨mi.pid1.pid1Quiet.not_pending source,mi.childCalls.rseq pid1 t source⟩
    have result := quiet_reply_result call pid returned (fun t found => (live t found).1) done_
    have frame := quiet_return_unregistered (protectedPage := fun _ => True) returned live done_
    rcases quiet with ⟨flags,present⟩ | none
    · obtain ⟨row,bytes⟩ := model_open_dispatch flags present dispatch
      refine ⟨?_,?_⟩
      · change s.external.fileSystem.contents.get? 7 = u.external.fileSystem.contents.get? 7
        rw [frame.tree, row]
      · intro content found p member off inPage
        have allocated : p < s.external.backing.nextPage := by
          cases content with
          | unknown _ => cases member
          | known size pages =>
            obtain ⟨⟨i,q⟩,cell,rfl⟩ := List.mem_map.mp member
            exact (mi.file7.vm size pages found).layout.allocated
              (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp cell)
        change s.external.backing.read p off = u.external.backing.read p off
        rw [frame.bytes p trivial off inPage, bytes p allocated off inPage]
    · rw [result] at none; cases none
  · change d = .resume c.tid answers at decision
    subst d
    obtain ⟨_,task,entry,wait,found,phase,number,_⟩ := Contracts.Attempt.call_resume rfl call
    rw [pid] at found
    exact absurd (number.symm.trans nr) (stop.pid1_open_not_blocked found phase)

end ModelOpen

theorem model_write_quiet : ModelWriteQuiet := by
  intro pre e w c f inv step call pid nr file target quiet
  exact ModelWrite.write_quiet_of_machine inv.sourceFacts.machine step call pid nr file target quiet

theorem model_open_quiet : ModelOpenQuiet := by
  intro pre e w c inv step call pid nr _ quiet
  exact ModelOpen.open_quiet_of_machine inv.sourceFacts.machine inv.sourceFacts.extra.stop step call pid nr quiet

theorem model_write_appends : ModelWriteAppends := by
  intro pre e w c f n old bytes inv step call pid nr file target result pos data offset source
  exact ModelWrite.append_of_machine inv.sourceFacts.machine inv.endpoint.refined.machine.images.taskSpace
    step call pid nr file target result pos data offset source

end ProvableZdr.Gate.Proof.Files

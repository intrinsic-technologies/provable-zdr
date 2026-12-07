import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteHandlers
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvSite

/-! # The packet case of `write` and `writev` at a reached site

`writeReplyAt` takes a `WriteReplyCase`. At a reached site the case follows from the
site's descriptor comparison (`ReplyFdTargets`), the standalone descriptor policy of the prefix
theorem, and the open-file agreement: a missing or read-only descriptor returns early on both
machines, a scalar write with a bad range returns `EFAULT`, and a write to the output pipe is
checked through the copy facts `WriteAccessAt`, asked only once both machines hold their
writable output pipe at the descriptor (`SinkWriteFile`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection

/-- The copy facts of a write that reaches the output pipe: the scalar source range is readable
on both machines; for `writev` each slot of the iovec array is accessible and every imported
iterator is readable. -/
def WriteAccessAt (j s : KernelData) (raw : RawArguments) : WriteCall → Prop
  | .scalar => AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true →
      PipePass.Readable j [⟨raw.arg2.toNat,min raw.arg3.toNat maxRwCount⟩] ∧
      PipePass.Readable s [⟨raw.arg2.toNat,min raw.arg3.toNat maxRwCount⟩]
  | .vector => (∀ i < (raw.arg3.setWidth 32).toNat,
        AccessOk j .read (BitVec.ofNat 64 (raw.arg2.toNat + Iovec.size*i)).toNat Iovec.size ∧
        AccessOk s .read (BitVec.ofNat 64 (raw.arg2.toNat + Iovec.size*i)).toNat Iovec.size ∧
        AccessOk j .read (raw.arg2.toNat + Iovec.size*i + Iovec.lengthOffset) wordSize ∧
        AccessOk s .read (raw.arg2.toNat + Iovec.size*i + Iovec.lengthOffset) wordSize) ∧
      ImportedReadable j raw ∧ ImportedReadable s raw

private theorem sinkFile {k : KernelState} {raw : RawArguments} {tid t e f id}
    (pending : StartupCall.Pending k tid t e) (space : k.external.currentSpace?.isSome = true)
    (found : descriptorFile? k tid (raw.arg1.setWidth 32).toNat = some f)
    (writable : f.Writable) (target : f.target = .pipe id) :
    Nonempty (SinkWriteFile k.external raw id) := by
  obtain ⟨sp,atSp⟩ := Option.isSome_iff_exists.mp space
  simp only [descriptorFile?,pending.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tr,entry,slot,opened⟩ := found
  exact ⟨⟨table,sp,⟨_,entry,f,slot,opened⟩,by simp [KernelData.currentFileTable?,KernelData.currentTask?,
    pending.current,pending.found,tr],atSp,rfl,writable,target⟩⟩

/-- The packet case of a pending `write` or `writev` at a reached site. -/
theorem writeCaseAt {run : ChildRun} {loaded j s jt st e past answers finish events} (call : WriteCall)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = call.number.toNat)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (access : SinkWriteFile j.external (Engine.syscallArguments e.context) run.sink →
      SinkWriteFile s.external (Engine.syscallArguments e.context) soloPorts.sink →
      WriteAccessAt j.external s.external (Engine.syscallArguments e.context) call) :
    WriteReplyCase run j s e answers finish events call := by
  let fd := ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
  have args := site.call.args
  rw [nr] at args
  have allowed : Llama2c.fdIn (Engine.syscallArguments e.context).arg1 [1,2] = true := by
    cases call
    · exact args
    · exact (Bool.and_eq_true_iff.mp args).1
  have stdio : (Engine.syscallArguments e.context).arg1 = 1 ∨ (Engine.syscallArguments e.context).arg1 = 2 := by
    simpa [Llama2c.fdIn] using allowed
  have used : fd ∈ ([0,1,2,3,4] : List Nat) := by
    rcases stdio with one | two
    · simp [fd,one]
    · simp [fd,two]
  have target := site.targets fd used
  cases sl : descriptorFile? s run.tid fd with
  | none =>
    rw [sl,Option.map_none] at target
    have jl : descriptorFile? j run.tid fd = none := Option.map_eq_none_iff.mp target
    exact .early (value := Errno.EBADF.result)
      (by rw [show descriptorFile? j run.tid fd = none from jl]; exact .missing _)
      (by rw [sl]; exact .missing _)
  | some sf =>
    rw [sl,Option.map_some] at target
    obtain ⟨jf,jl,eq⟩ := Option.map_eq_some_iff.mp target
    have atSolo := (extend_solo_prefix hist live []).1
    simp only [List.append_nil,Ladder.trace] at atSolo
    have now := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision))
    rw [atSolo] at now
    have status : jf.status = sf.status := by
      simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff] at jl sl
      obtain ⟨ja,jtbl,je,jrow,jfile⟩ := jl
      obtain ⟨sb,stbl,se,srow,sfile⟩ := sl
      exact (site.files.agree site.joint.found site.solo.found jtbl stbl jrow srow jfile sfile).2
    rcases now.opened fd sf sl with ⟨zero,_⟩ | ⟨_,pipe⟩ | ⟨_,readOnly⟩
    · rcases stdio with one | two
      · simp [fd,one] at zero
      · simp [fd,two] at zero
    · have targetJ : jf.target = .pipe run.sink := by
        have sink : jointTarget run (.pipe soloPorts.sink) = .pipe run.sink := by simp [jointTarget,soloPorts]
        simpa only [pipe,sink] using eq
      have wr : jf.Writable ↔ sf.Writable := by simp only [OpenFile.Writable,OpenFile.hasFlag,status]
      by_cases write : jf.Writable
      · obtain ⟨_,_,_,ja,sb,_⟩ := site.related.ext.pages
        obtain ⟨a⟩ := sinkFile site.joint (Option.isSome_of_eq_some ja) jl write targetJ
        obtain ⟨b⟩ := sinkFile site.solo (Option.isSome_of_eq_some sb) sl (wr.mp write) pipe
        have access := access a b
        cases call with
        | scalar =>
          by_cases range : AddressSpace.isUserRange (Engine.syscallArguments e.context).arg2.toNat
              (Engine.syscallArguments e.context).arg3.toNat = true
          · exact .pipe a b (.scalar range (access range).1 (access range).2)
          · exact .early (value := Errno.EFAULT.result)
              (by rw [jl]; exact .badRange targetJ write (Bool.eq_false_iff.mpr range))
              (by rw [sl]; exact .badRange pipe (wr.mp write) (Bool.eq_false_iff.mpr range))
        | vector =>
          obtain ⟨array⟩ := readvArray site.toChildSyscallSite (fun i h => (access.1 i h).1)
            (fun i h => (access.1 i h).2.1) (fun i h => (access.1 i h).2.2.1) (fun i h => (access.1 i h).2.2.2)
          exact .pipe a b (.vector array access.2.1 access.2.2)
      · exact .early (value := Errno.EBADF.result)
          (by rw [jl]; exact .readonly _ _ (by simp [OpenFile.writable?,write]))
          (by rw [sl]; exact .readonly _ _ (by simp [OpenFile.writable?,mt wr.mpr write]))
    · exact .early (value := Errno.EBADF.result)
        (by rw [jl]; exact .readonly _ _ (by simp [OpenFile.writable?,OpenFile.Writable,status,readOnly]))
        (by rw [sl]; exact .readonly _ _ (by simp [OpenFile.writable?,OpenFile.Writable,readOnly]))

/-- The `write` handler at a reached site of a launch: the reply from the output layout and the copy facts. -/
theorem writeReplyAtSite {b req weights} {run : ChildRun} {loaded j s jt st e past answers finish events}
    (call : WriteCall)
    (launch : runqLaunch gateElf b req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = call.number.toNat)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (output : SinkLayoutAgree run j s)
    (access : SinkWriteFile j.external (Engine.syscallArguments e.context) run.sink →
      SinkWriteFile s.external (Engine.syscallArguments e.context) soloPorts.sink →
      WriteAccessAt j.external s.external (Engine.syscallArguments e.context) call)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events :=
  writeReplyAt launch ready safe hist live site.toChildSyscallSite output nr
    (writeCaseAt call safe site nr hist live access) actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

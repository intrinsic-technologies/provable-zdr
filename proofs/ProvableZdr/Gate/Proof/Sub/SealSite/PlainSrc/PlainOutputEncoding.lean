import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainHeader
import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Census.Rows.F400330
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F406720
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.CallSetup.PhaseArgCode
import ProvableZdr.Gate.Contracts.CallSetup.RetCensus
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.Cleanup.ForkHistory
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.StackOwn
import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor
import ProvableZdr.Gate.Contracts.Receive.LoadSym
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.Reply.ReleaseQuiet
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes
import ProvableZdr.Gate.Contracts.Wire.Frames
import ProvableZdr.Gate.Contracts.Wire.ReadWaitChildFrame
import ProvableZdr.Gate.Proof.FaithfulPrefix
import ProvableZdr.Gate.Proof.Machine.BlockedSend
import ProvableZdr.Gate.Proof.Machine.EngineOccupied
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Extra.BlockPause
import ProvableZdr.Gate.Proof.Machine.Extra.BlockedOperands
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecStdio
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPrefix
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRunProgress
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap
import ProvableZdr.Gate.Proof.Machine.Extra.ExitNotify
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReply
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadFinish
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReceiveStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Machine.Extra.ResumeSafe
import ProvableZdr.Gate.Proof.Machine.Extra.ScheduleSafe
import ProvableZdr.Gate.Proof.Machine.Extra.SendStop
import ProvableZdr.Gate.Proof.Machine.Extra.StartupReplies
import ProvableZdr.Gate.Proof.Machine.Fields.ChildCallSteps
import ProvableZdr.Gate.Proof.Machine.Fields.ChildFds
import ProvableZdr.Gate.Proof.Machine.Fields.DefaultActions
import ProvableZdr.Gate.Proof.Machine.Fields.EngineSockets
import ProvableZdr.Gate.Proof.Machine.Fields.Fds.Steps
import ProvableZdr.Gate.Proof.Machine.Fields.File7.Steps
import ProvableZdr.Gate.Proof.Machine.Fields.IoctlPending
import ProvableZdr.Gate.Proof.Machine.Fields.Masks
import ProvableZdr.Gate.Proof.Machine.Fields.PeerPages
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1Ctx
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1Stack
import ProvableZdr.Gate.Proof.Machine.Fields.Procs
import ProvableZdr.Gate.Proof.Machine.Fields.Seccomp
import ProvableZdr.Gate.Proof.Machine.Fields.Sockets
import ProvableZdr.Gate.Proof.Machine.Fields.Timers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkDescriptors
import ProvableZdr.Gate.Proof.Machine.ModelFiles
import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Proof.Machine.Pid1Calls
import ProvableZdr.Gate.Proof.Machine.Quiet.RestAttempt
import ProvableZdr.Gate.Proof.Machine.Quiet.RestKill
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Proof.Machine.Quiet.RestNetwork
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOverflow
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Clock
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Pipes
import ProvableZdr.Gate.Proof.Machine.Quiet.RestWire
import ProvableZdr.Gate.Proof.Machine.Quiet.RunSafe
import ProvableZdr.Gate.Proof.Machine.Quiet.UnixStreamWait
import ProvableZdr.Gate.Proof.Machine.QuietCount
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.TransferCoverage
import ProvableZdr.Gate.Proof.Pid1Prov.CleanupReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.ForkIssue
import ProvableZdr.Gate.Proof.Pid1Prov.IncomingChild
import ProvableZdr.Gate.Proof.Pid1Prov.KillReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.MemsetReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransferSource
import ProvableZdr.Gate.Proof.Pid1Prov.ReadReturnSource
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector
import ProvableZdr.Gate.Proof.QuietCore
import ProvableZdr.Gate.Proof.ReadySealHistory
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Proof.RecordedContext
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Sub.ChildEngineCalls.FileReply
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsRetry
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationAt
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationClosed
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherFileRows
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOtherPermitted
import ProvableZdr.Gate.Proof.Sub.ChildSetup.Step
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthSrc
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmDefs
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.Edge
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Kept.ForkRows
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OtherArmsCore
import ProvableZdr.Gate.Proof.Sub.Kept.OtherArmsRow
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400980P2
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSitesSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.StepsCore
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.MTruncate.InitSignals
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadPhase
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WipeCallRow
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite
import ProvableZdr.Gate.Proof.Sub.SealSite.Deadline
import ProvableZdr.Gate.Proof.Sub.SealSite.DocSize
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseDeadline
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMonitor
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseRows
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKept
import ProvableZdr.Gate.Proof.Sub.SealSite.SendRowsClosed
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputEncoding` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser X86 X86Proofs CryptoBridge X86Proofs.Lift
/-- The number of output bytes that fit after the nine-byte reply header. -/
def recordUsed (output : ByteArray) := min output.size 0x3618

/-- The machine tests the low seven signal bits and the next exit-code byte. -/
theorem observed_endByte (st : BitVec 32) :
    (observedEnding ⟨st⟩ none).byte = storedByte (endByte st) 0 := by
  have sig : (sigOf st).toNat = st.toNat % 128 := by
    change (st &&& (0x7f : BitVec 32)).toNat = _
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 7
  have byte : UInt8.ofNat (st.toNat / 256) = UInt8.ofBitVec (exitOf st) := by
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat',UInt8.toNat_ofBitVec,exitOf,BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have s0 : sigOf st = 0 ↔ st.toNat % 128 = 0 := by rw [← sig]; exact BitVec.toNat_inj.symm
  have s9 : sigOf st = 9 ↔ st.toNat % 128 = 9 := by rw [← sig]; exact BitVec.toNat_inj.symm
  change (if st.toNat % 128 == 0 then Ending.exited (UInt8.ofNat (st.toNat / 256))
    else Ending.signaled (st.toNat % 128)).byte = _
  rw [byte]
  by_cases zero : sigOf st = 0
  · simp only [s0.mp zero,beq_self_eq_true,ite_true,endByte,zero,show (0 : BitVec 32) ≠ 9 by decide,
      ite_false,ne_eq,not_true_eq_false]
    by_cases e0 : exitOf st = 0
    · rw [e0]; rfl
    · by_cases e1 : exitOf st = 1
      · rw [e1]; rfl
      · have nz : UInt8.ofBitVec (exitOf st) ≠ 0 := fun eq => e0 (congrArg UInt8.toBitVec eq)
        have no : UInt8.ofBitVec (exitOf st) ≠ 1 := fun eq => e1 (congrArg UInt8.toBitVec eq)
        rw [ite_eq_right e0,ite_eq_right e1]
        unfold Ending.byte
        split <;> first | contradiction | rfl | exact (nz (Ending.exited.inj (by assumption))).elim | exact (no (Ending.exited.inj (by assumption))).elim
  · have nonzero := mt s0.mpr zero
    simp only [beq_iff_eq,nonzero,ite_false,endByte,zero,ne_eq,not_false_eq_true,ite_true]
    by_cases nine : sigOf st = 9
    · rw [s9.mp nine,nine]; rfl
    · rw [ite_eq_right nine]
      simp [Ending.byte,mt s9.mpr nine,storedByte]

private theorem outputEncoding (st : BitVec 32) (out : ByteArray) :
    (frameOf (observedEnding ⟨st⟩ none) out).data.toList =
      [0x5a,0x52,0x33,storedByte (endByte st) 0,
        if out.size > recordUsed out then 1 else 0] ++
      (List.range 4).map (storedByte (bswapSpec (BitVec.ofNat 32 (recordUsed out)))) ++
      out.data.toList.take (recordUsed out) ++ List.replicate (0x3618 - recordUsed out) 0 := by
  let ending := observedEnding ⟨st⟩ none
  have started : (ending == .notStarted) = false := by
    change ((if st.toNat % 128 == 0 then Ending.exited _ else Ending.signaled _) == .notStarted) = false
    split <;> rfl
  change (frameOf ending out).data.toList = _
  simp only [frameOf,started,Bool.false_eq_true,ite_false,show Llama2c.outMax = 0x3618 by decide]
  rw [← show recordUsed out = min out.size 0x3618 from rfl]
  rw [(ProvableZdr.Gate.Proof.Sub.SealSite.Src.be4_encoding)]
  simp only [ByteArray.data_append,Array.toList_append,ByteArray.data_extract,Array.toList_extract,
    List.extract_eq_take_drop,Nat.sub_zero,List.drop_zero,zeros,Array.toList_replicate]
  have tag : ("ZR3".toUTF8.push ending.byte).data.toList = [0x5a,0x52,0x33,ending.byte] := rfl
  rw [tag,show ending.byte = _ from observed_endByte st]
  split
  · rw [show (Hpke.be 1 1).data.toList = [1] from by
      simp only [Standards.SECG.ECC.Encoding.natToOctets,Array.toList_map,Array.toList_range]; rfl]; rfl
  · rw [show (Hpke.be 1 0).data.toList = [0] from by
      simp only [Standards.SECG.ECC.Encoding.natToOctets,Array.toList_map,Array.toList_range]; rfl]; rfl

/-- The three header fields match the final status, saturating overflow counter and
byte-swapped used count of the output loop. -/
theorem shape_output (st : BitVec 32) (out : ByteArray) (ov : BitVec 64)
    (overflow : ov = 0 ↔ out.size ≤ 0x3618) :
    Shape (frameOf (observedEnding ⟨st⟩ none) out) ov st (bswapSpec (BitVec.ofNat 32 (recordUsed out))) := by
  have layout := outputEncoding st out
  have flag : (if out.size > recordUsed out then (1 : UInt8) else 0) =
      storedByte (if ov = 0 then (0 : BitVec 8) else 1) 0 := by
    by_cases z : ov = 0
    · have bound := overflow.mp z
      simp [recordUsed,Nat.min_eq_left bound,z,storedByte]
    · have bound : 0x3618 < out.size := by have := mt overflow.mpr z; omega
      rw [ite_eq_right z]
      simp [recordUsed,Nat.min_eq_right (Nat.le_of_lt bound),bound,storedByte]
  constructor
  · rw [← Array.getElem?_toList,layout]; rfl
  · rw [← Array.getElem?_toList,layout,← flag]; rfl
  · intro j hj
    rw [← Array.getElem?_toList,layout]
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl

/-- Outside the three header fields the serialized frame consists of the magic,
the captured output prefix and its zero padding. -/
theorem outputFrameBytes (st : BitVec 32) (out : ByteArray) :
    (∀ j, j < 3 → (frameOf (observedEnding ⟨st⟩ none) out).data[j]? = some (tagByte j)) ∧
    ∀ j, j < 0x3618 → (frameOf (observedEnding ⟨st⟩ none) out).data[9+j]? =
      if j < recordUsed out then out.data[j]? else some 0 := by
  have layout := outputEncoding st out
  constructor
  · intro j small
    rw [← Array.getElem?_toList,layout]
    have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> rfl
  · intro j small
    rw [← Array.getElem?_toList,layout]
    let head : List UInt8 := [0x5a,0x52,0x33,storedByte (endByte st) 0,
      if out.size > recordUsed out then 1 else 0] ++
      (List.range 4).map (storedByte (bswapSpec (BitVec.ofNat 32 (recordUsed out))))
    change ((head ++ _) ++ _)[9+j]? = _
    rw [List.append_assoc,List.getElem?_append_right (by change 9 ≤ 9+j; omega)]
    have headSize : head.length = 9 := rfl
    rw [headSize,Nat.add_sub_cancel_left]
    have bound : recordUsed out ≤ out.data.toList.length := by
      change min out.size 0x3618 ≤ out.size; exact Nat.min_le_left ..
    have used : (out.data.toList.take (recordUsed out)).length = recordUsed out := by
      rw [List.length_take]; exact Nat.min_eq_left bound
    by_cases inside : j < recordUsed out
    · rw [ite_eq_left inside,List.getElem?_append_left (by omega),List.getElem?_take,ite_eq_left inside,Array.getElem?_toList]
    · rw [ite_eq_right inside,List.getElem?_append_right (by omega),used,List.getElem?_replicate,ite_eq_left (by omega)]

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src

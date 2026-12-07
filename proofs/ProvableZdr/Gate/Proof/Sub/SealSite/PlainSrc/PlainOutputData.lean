import ProvableZdr.Gate.Census.FastSite
import ProvableZdr.Gate.Contracts.Cleanup.ReleaseTurn
import ProvableZdr.Gate.Contracts.Coverage.Forward
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.SyscallSites.Pending
import ProvableZdr.Gate.Proof.FaithfulPrefix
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
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull
import ProvableZdr.Gate.Proof.Sub.ChildEngineCalls.FileReply
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationClosed
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.OtherFileRows
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOtherPermitted
import ProvableZdr.Gate.Proof.Sub.ChildSetup.Step
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsReplyHistory
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntrySource
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkPointwise
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriterCatalog
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Observe
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Source
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RunStack
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.StackSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunHistory
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger
import ProvableZdr.Gate.Proof.Sub.Port.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Ext
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainOutputResult
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.PlainPipeAppend
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Base
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainSrc.Shim

/-! Mirror of `ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputData` on `InvSrc` (generated by `gen.py`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src
open ProvableZdr.Gate.Proof.Sub.SealSite.Src
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open Sub.Kept Pid1OpenSites.Launch
def OutputLive (h : List Edge) (s : KernelState) (size : Nat) : Prop :=
  ∃ (keys : Keys) (j r i : Nat) (q : Attempt) (st : BitVec 32), Coll h keys j r i q ∧ q.waited = some ⟨st⟩ ∧ q.marker = some .empty ∧
    q.output.size = size ∧ Word s 0x447ac4 st ∧ ∀ id, q.pipes[1]? = some id → OutputPayload s q.output (pipeContent s.external id)

def OutputSealed (h : List Edge) (s : KernelState) (size : Nat) : Prop :=
  ∃ (keys : Keys) (j r : Nat) (f : Frame) (st : BitVec 32) (out : ByteArray), W keys j r f (monAt installed h) ∧
    sealRep keys j (frameOf (observedEnding ⟨st⟩ none) out) = some f ∧ out.size = size ∧
      Word s 0x447ac4 st ∧ OutputPayload s out []

abbrev OutputFrame (s u : KernelState) := ∀ a, 0x447ac4 ≤ a → a < 0x554712 → Control.gateByte u a = Control.gateByte s a

theorem OutputLive.peer (machine : Receive.ReachedMachineInv) {h s w d u es size}
    (inv : InvSrc h s w) (step : Engine.step P s d = .next u es)
    (quiet : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1)
    (same : OutputFrame s u) (live : OutputLive h s size) : OutputLive (h ++ [⟨s,d,u,es⟩]) u size := by
  obtain ⟨keys,j,r,i,q,st,coll,waited,marked,sz,status,payload⟩ := live
  have pipes := pipeTable_between_reads machine inv step coll.active (by simp [waited]) quiet
  refine ⟨keys,j,r,i,q,st,coll.peer quiet,waited,marked,sz,status.of_bytes
    (fun k hk => same _ (by omega) (by change k < 4 at hk; omega)),?_⟩
  intro id ix
  apply (payload id ix).frame _ (fun a lo hi => same a (by omega) hi)
  simp [pipeContent,KernelData.pipe?,pipes]

theorem OutputSealed.peer {h s d u es size}
    (quiet : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1)
    (same : OutputFrame s u) (sealed : OutputSealed h s size) : OutputSealed (h ++ [⟨s,d,u,es⟩]) u size := by
  obtain ⟨keys,j,r,f,st,out,wm,sealedEq,sz,status,payload⟩ := sealed
  exact ⟨keys,j,r,f,st,out,waiting_one wm (fun c call pid => (quiet c call pid).elim),sealedEq,sz,
    status.of_bytes (fun k hk => same _ (by omega) (by change k < 4 at hk; omega)),
    payload.frame (by exact ⟨[],rfl⟩) (fun a lo hi => same a (by omega) hi)⟩

inductive OutputResponse (old : Nat) (val : BitVec 64) (h : List Edge) (s : KernelState) : Prop where
  | retry (intr : val = eintr) (live : OutputLive h s old)
  | grow (pos : 0 < val.toInt) (room : old < 0x3618 → old+val.toNat ≤ 0x3618) (live : OutputLive h s (old+val.toNat))
  | eof (zero : val = 0) (sealed : OutputSealed h s old)
  | error (neg : val.toInt < 0) (other : val ≠ eintr)

theorem OutputResponse.peer (machine : Receive.ReachedMachineInv) {h s w d u es old val}
    (inv : InvSrc h s w) (step : Engine.step P s d = .next u es)
    (quiet : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1) (same : OutputFrame s u)
    (reply : OutputResponse old val h s) : OutputResponse old val (h ++ [⟨s,d,u,es⟩]) u := by
  cases reply with
  | retry x l => exact .retry x (l.peer machine inv step quiet same)
  | grow x y l => exact .grow x y (l.peer machine inv step quiet same)
  | eof z l => exact .eof z (l.peer quiet same)
  | error x y => exact .error x y

/-- A reported read either parks with the current attempt, or completes with a corresponding
monitor/record state. The pointwise silence fact is specific to this edge. -/
theorem outputData_readPipe (source : ReachedSource) (outputPipe : ReadPipeAt true) {h s w d u es w' c old}
    (inv : InvSrc h s w) (next : InvSrc (h ++ [⟨s,d,u,es⟩]) u w')
    (step : Engine.step P s d = .next u es) (site : siteAt h s = .launch)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (quiet : ∀ {i q}, Active h i q → Silent h ⟨s,d,u,es⟩ c i q)
    (window : OutputWindow (min old 0x3618) c.args.arg2.toNat c.args.arg3.toNat)
    (live : OutputLive h s old) (overflow : OverflowWord s old) :
    OverflowWord u old ∧ (c.result = none → OutputLive (h ++ [⟨s,d,u,es⟩]) u old) ∧
      ∀ val : BitVec 64, c.result = some val.toInt → OutputResponse old val (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨keys,j,r,i,q,st,coll,waited,marked,sz,status,payload⟩ := live
  have silent := quiet coll.active
  obtain ⟨f,id,file',target⟩ := outputPipe.file inv site silent.step nr (by simp [marked])
  have count' : c.args.arg3 ≠ 0 := by
    intro zero
    rcases window with ⟨room,_,n⟩ | ⟨_,_,n⟩ <;> rw [zero] at n <;> change 0 = _ at n <;> omega
  have frame := outsideOutputRead source inv step call pid nr window
  have stacks (a : Nat) (lo : 0x447a98 ≤ a) (hi : a < 0x447ac8) : Control.gateByte u a = Control.gateByte s a :=
    frame a (by omega) (by omega) (.inl (by rcases window with ⟨_,p,_⟩ | ⟨_,p,_⟩ <;> omega))
  have status' : Word u 0x447ac4 st := status.of_bytes (fun a ha => stacks _ (by omega) (by change a < 4 at ha; omega))
  have window' : OutputWindow (recordUsed q.output) c.args.arg2.toNat c.args.arg3.toNat := by simpa [recordUsed,sz] using window
  have keep (post : Coll (h ++ [⟨s,d,u,es⟩]) keys j r i q) (stall : c.result = none ∨ c.result = some (-4)) :
      OutputLive (h ++ [⟨s,d,u,es⟩]) u old := by
    obtain ⟨pipes,bytes⟩ := pipeReadStall_of_source source inv step call pid nr count' file' target stall
    refine ⟨keys,j,r,i,q,st,post,waited,marked,sz,status',?_⟩
    intro sink slot
    exact (payload sink slot).frame (by rw [pipes sink]; exact List.prefix_refl _) (fun a _ _ => bytes a)
  refine ⟨overflow.frame (fun a lo hi => stacks a lo (by omega)),?_,?_⟩
  · intro parked
    exact keep (coll.kept (pending_outcome silent (by rw [nr]; simp) parked)) (.inl parked)
  · intro val result
    by_cases intr : val = eintr
    · have neg : val.toInt = -4 := by rw [intr]; decide
      exact .retry intr (keep (coll.kept (read_interrupted_outcome silent nr result file' target neg))
        (.inr (result.trans (congrArg some neg))))
    by_cases neg : val.toInt < 0
    · exact .error neg intr
    have sameId {other piece} (rr : SinkRead (Edge.mk s d u es) c q val.toInt other piece) : other = id := by
      obtain ⟨g,lookup,tag⟩ := rr.file
      cases Option.some.inj (file'.symm.trans lookup)
      exact OpenTarget.pipe.inj (tag.symm.trans target)
    have accepted : q.pipes[1]? = some id ∧ q.drained = false ∧
        (val = 0 → ∃ k, q.kill = some k ∧ (k = 0 ∨ k = -3)) := by
      obtain ⟨_,row⟩ := readRow_of_valid next.endpoint.monitor silent nr result (by omega) file' target
      cases row with
      | marker _ _ absent _ => simp [marked] at absent
      | output rr ix openPipe _ pos =>
        refine ⟨sameId rr ▸ ix,openPipe,?_⟩
        rintro rfl
        exact (by decide : ¬ 0 < (0 : BitVec 64).toInt) pos |>.elim
      | eof rr ix openPipe _ _ killed code => exact ⟨sameId rr ▸ ix,openPipe,fun _ => ⟨_,killed,code⟩⟩
    obtain ⟨out,openPipe,killAtEof⟩ := accepted
    have update {piece : ByteArray} (length : piece.size = (c.result.getD 0).toNat)
        (seen : ∀ a, a < piece.size → piece.data[a]? = (pipeContent s.external id)[a]?) :=
      (payload id out).pipeRead source inv step call pid nr file' target window' length seen
    obtain ⟨piece,read,length,limit,observed⟩ := sinkRead_of_pipeEdge (q := q) (pipeReadEdge_of_source source)
      inv (source next).machine step call pid nr count' file' target (by simp [waited]) result (by omega)
    obtain ⟨copy,empty⟩ := update (piece := piece) (by simpa [result] using length) observed
    by_cases zero : val = 0
    · obtain ⟨k,killed,code⟩ := killAtEof zero
      subst val
      have piece0 : piece = .empty := by
        apply ByteArray.ext
        apply Array.eq_empty_iff_size_eq_zero.mpr
        exact length
      obtain ⟨f,wm,sealedEq⟩ := coll.eof silent nr result read out openPipe marked killed code waited
      exact .eof rfl ⟨keys,j,r,f,st,q.output,wm,sealedEq,sz,status',by simpa [piece0,empty result] using copy⟩
    · have nonzero : val.toInt ≠ 0 := fun z => zero (BitVec.toInt_inj.mp z)
      have pos : 0 < val.toInt := by omega
      have natural : val.toInt.toNat = val.toNat := by
        have sign : val.msb = false := by
          rw [BitVec.msb_eq_toInt]; simp [Int.not_lt.mpr (Int.le_of_lt pos)]
        rw [BitVec.toInt_eq_toNat_of_msb sign]; simp
      rw [natural] at length
      refine .grow pos (fun small => ?_) ⟨keys,j,r,i,{q with output := q.output ++ piece},st,
        coll.kept (output_read_outcome silent nr result read out openPipe marked pos),waited,marked,?_,status',?_⟩
      · rcases window with ⟨_,_,n⟩ | ⟨full,_,_⟩ <;> omega
      · change (q.output ++ piece).size = _; rw [ByteArray.size_append,sz,length]
      · intro id' ix
        cases Option.some.inj (out.symm.trans ix)
        exact copy

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain.Src

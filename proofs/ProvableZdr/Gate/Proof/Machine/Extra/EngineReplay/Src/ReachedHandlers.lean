import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyTable
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.CloseHandler
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadvHandler
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadPair
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadOpenSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenTablesAt
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenRowsAt
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteHandlers
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MmapHandler
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.BrkHandler
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedStartup
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedIoctl
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedSeek
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TokenizerAllocatedProof
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedVm
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedWrite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedCopy
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedOutput

/-! # H8: the handlers of the table at a reached site

`replyHandlersSrc` fills `ReplyHandlersSrc` (`Src.ReplyTable`) at a launch from the per-number
seven handlers of this folder and the six main-proof handlers.

A reached site (`ChildSyscallSiteSrc`) is a recorded source, the successor of a matched run, or
the successor of a joint network event. The record fields `NextSource.files` and
`NextSource.output` hold at a recorded source. `reachedLiveExtra` carries the first to the site
and `sinkLayoutAtSite` (`Src.ReachedOutput`) the second.

The event latch of the joint machine comes from the standalone return (`Src.ReachedEvent`) at
every number, as it does inside those seven handlers: `Src.ReachedStartup`, `Src.ReachedQuery`,
`Src.ReachedSeek` and `Src.ReachedVm` produce that return for the six numbers whose main-proof lemma
asks for the latch first.

Every handler is a theorem of the launch, the standalone prefix (`SoloSiteReplies`) and the
record. The table has no named input.

* `open`: the kernel rows of the standalone machine (its resources, the host identity mapping
  and the absence of leases) come from the standalone site by `openSoloRowsOf` (`Src.OpenRowsAt`).

* `write` and `writev`: every copy check is paired by the page relation, through every stack
  growth and restart (`writeReplyGrowing`, `Src.GrowRetry`).
* `read` and `readv` ask for no access fact of either machine (`readReplyAtReached`,
  `readvReplyAtReached`): the input pipe by `stdinReplyGrowing`, the model and the tokenizer by
  `fileReadGrowing` and `fileReadvGrowing`. The tokenizer's pages lie below both allocation
  cursors by `tokenizerAllocatedAt`.
* `lseek` is split into its pipe and regular-file sites by `lseekReplyAtReached`
  (`Src.ReachedSeek`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- The kernel rows of `open` at a reached site (`Src.OpenTablesAt`): the standalone
resources, the host identity mapping and the absence of leases, from the standalone site. -/
theorem openKernelAtReached (replies : SoloSiteReplies) {b req weights run loaded j s jt st e past}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_open) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) :
    Nonempty (OpenKernelAt j s (Engine.syscallArguments e.context)) := by
  obtain ⟨solo,reads,host,leases⟩ := openSoloRowsOf replies launch safe site nr hist live
  exact ⟨⟨solo,reads,host,leases⟩⟩

/-! ## The record at a reached site -/

/-- The record field `NextSource.files` at a recorded source, in the form `Src.ReadOpenSite`
transports across the run and network origins. -/
theorem recordedCarry {run loaded x y t} (record : RecordedReplySource run loaded x y)
    (found : x.external.task? run.tid = some t) (live : t.exitWork = none) : ReadOpenCarry run x y := by
  obtain ⟨h,w,i,q,joint,b,req,weights,past,inv,src,rec,cur,launch,pre,source⟩ := record
  have pair := source.files t found live
  refine ⟨pair.stdin,?_⟩
  intro a b ha hb
  have ja : ((x.external.task? run.tid).bind fun t => x.external.fileTable? t.fileTable) = some a := ha
  have sb : ((y.external.task? run.tid).bind fun t => y.external.fileTable? t.fileTable) = some b := hb
  obtain ⟨jt,jrow,jtab⟩ := Option.bind_eq_some_iff.mp ja
  obtain ⟨st,srow,stab⟩ := Option.bind_eq_some_iff.mp sb
  exact pair.slots jrow srow jtab stab

/-- The stdin layout and the occupied descriptor slots at every reached site. -/
theorem reachedLiveExtra {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e) :
    LiveSiteExtra run loaded j s :=
  liveSiteExtraFromArchive site recordedCarry

/-- A handler over bare sites with the live extras is a reached-site handler. -/
theorem ReplyHandlerSrc.ofLive {run loaded n} (handler : LiveReplyHandler run loaded n) :
    ReplyHandlerSrc run loaded n :=
  fun site => handler site.toChildSyscallSite (reachedLiveExtra site)

/-! ## The handlers -/

/-- The `read` handler at a reached site, with no input. -/
theorem readHandlerSrc {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady) :
    ReplyHandlerSrc run loaded Llama2c.SYS_read :=
  fun site nr hist live actual =>
    readReplyAtReached launch safe ready (tokenizerAllocatedAt safe) site (reachedLiveExtra site) nr hist live
      actual

/-- The `readv` handler at a reached site, with no input. -/
theorem readvHandlerSrc {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady) :
    ReplyHandlerSrc run loaded Llama2c.SYS_readv :=
  fun site nr hist live actual =>
    readvReplyAtReached launch safe ready (tokenizerAllocatedAt safe) site (reachedLiveExtra site) nr hist live
      actual

/-- The `open` handler at a reached site. -/
theorem openHandlerSrc {b req weights run loaded} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady) :
    ReplyHandlerSrc run loaded Llama2c.SYS_open :=
  ReplyHandlerSrc.ofLive (openHandlerOfKernel launch safe ready (savedEntryPolicy safe)
    (fun site nr hist live => openKernelAtReached replies launch safe site nr hist live))

/-- `write` at a reached site, with no input. -/
theorem writeHandlerSrc {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady) :
    ReplyHandlerSrc run loaded Llama2c.SYS_write := by
  intro j s jt st e answers finish events past site nr hist live actual
  exact writeReplyAtReached .scalar launch ready (safe _ _ _ _ _ _ _ _ launch.2.1) site nr hist live
    (sinkLayoutAtSite site) actual

/-- `writev` at a reached site, with no input. -/
theorem writevHandlerSrc {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady) :
    ReplyHandlerSrc run loaded Llama2c.SYS_writev := by
  intro j s jt st e answers finish events past site nr hist live actual
  exact writeReplyAtReached .vector launch ready (safe _ _ _ _ _ _ _ _ launch.2.1) site nr hist live
    (sinkLayoutAtSite site) actual

/-- `lseek` at a reached site, with no input. -/
theorem lseekHandlerSrc {b req weights run loaded} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (ready : Sub.GenModel.EngineUserReady) : ReplyHandlerSrc run loaded Llama2c.SYS_lseek := by
  intro j s jt st e answers finish events past site nr hist live actual
  exact lseekReplyAtReached replies launch safe ready site nr hist live actual

/-! ## The table -/

/-- H8 at one launch: the table of the fourteen handlers. -/
theorem replyHandlersSrc {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady)
    (replies : SoloSiteReplies) : ReplyHandlersSrc run loaded where
  read := readHandlerSrc launch safe ready
  write := writeHandlerSrc launch safe ready
  open_ := openHandlerSrc replies launch safe ready
  close := closeHandlerSrc replies launch safe ready
  lseek := lseekHandlerSrc replies launch safe ready
  mmap := mmapHandler launch safe ready
  mprotect := ReplyHandlerSrc.ofHandler (mprotectHandler launch (safe _ _ _ _ _ _ _ _ launch.2.1) ready)
  munmap := ReplyHandlerSrc.ofHandler (munmapHandler launch (safe _ _ _ _ _ _ _ _ launch.2.1) ready)
  brk := brkHandler launch safe ready
  ioctl := ioctlHandlerSrc replies launch safe ready
  readv := readvHandlerSrc launch safe ready
  writev := writevHandlerSrc launch safe ready
  archPrctl := ReplyHandlerSrc.ofHandler (archPrctlHandler launch ready)
  setTidAddress := ReplyHandlerSrc.ofHandler (setTidAddressHandler launch ready)

/-- H8: the reached-site handler of every allowed number other than `exit_group`. -/
theorem reachedReplyDispatch (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady)
    (replies : SoloSiteReplies) : ReachedReplyDispatch :=
  reachedReplyDispatchOfTable fun launch => replyHandlersSrc launch safe ready replies

/-- The paired reply with H8 in place. -/
theorem engineReplyPairOfHandlers (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady)
    (replies : SoloSiteReplies) (h0 : RecordedSiteSrc) (files : ReplyFilesSrc) : EngineReplyPairSrc :=
  engineReplyPairOfFiles safe h0 (reachedReplyDispatch safe ready replies) files

/-- The enabled run with H8 in place. -/
theorem engineRunEnabledOfHandlers (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady)
    (replies : SoloSiteReplies) (h0 : ReachedRunReplySite) : EngineRunEnabledSrc :=
  engineRunEnabledOfReached safe h0 (reachedReplyDispatch safe ready replies)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src

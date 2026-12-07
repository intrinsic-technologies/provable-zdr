import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedRead
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.WritePipes
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResumeVsock

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames Sub.KfFields Sub.Pid1OpenSites.Marker
open SinkRead (from_run)
set_option maxRecDepth 8000
set_option quotPrecheck false
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass

theorem writePassOther {file opened id buffers count written first} {ctx last : Context} {out : Outcome}
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (WritePass file opened id buffers count written first).run ctx = .ok (out,last)) :
    Others ctx.kernel id last.kernel := by
  cases reader : ctx.kernel.pipeHasReader id with
  | true => exact writePass_others _ _ _ _ _ _ (fun _ _ => rfl) reader ran
  | false =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass)) at $(Lean.mkIdent `ran):ident))
    obtain ⟨pipe,mid,got,rest⟩ := run_bind_ok ran
    obtain ⟨rfl,_⟩ := SinkRead.pipeOf_run got
    have tail := run_get_bind' rest
    simp only [reader,Bool.not_false,ite_true] at tail
    obtain ⟨who,a,ra,tail⟩ := run_bind_ok tail
    have ka := ProvableZdr.Gate.Proof.Walk.Reads.current ra
    obtain ⟨t,b,rb,tail⟩ := run_bind_ok tail
    have kb := (ProvableZdr.Gate.Proof.Walk.Reads.task rb).trans ka
    obtain ⟨sent,c,signal,tail⟩ := run_bind_ok tail
    have sig := (SinkResumeVsock.signal who t (kb ▸ ready) signal).2
    obtain ⟨_,m,notified,tail⟩ := run_bind_ok tail
    have eq : Others mid.kernel id c.kernel := by
      intro _ _
      unfold PipesEq at sig
      rw [sig,kb]
    have kept := notifyAfter_others (origin := mid.kernel) (id0 := id) id first eq notified
    split at tail <;> cases tail <;> exact kept

theorem writePipeOther {file opened id buf n} {ctx last : Context} {out : Outcome}
    (ready : Files.DeliveryReady ctx.kernel)
    (ran : (Pipe.write file opened id buf n).run ctx = .ok (out,last)) : Others ctx.kernel id last.kernel := by
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran; exact fun _ _ => rfl
  · exact writePassOther ready ran

/-- The unsigned descriptor argument names this pipe in the caller's actual file table. -/
def DescriptorNames (k : KernelData) (fd : Nat) (id : PipeId) : Prop :=
  ∃ (table : FileTable) (entry : DescriptorEntry) (f : OpenFile), k.currentFileTable? = some table ∧
    table.descriptors.get? fd = some entry ∧ k.openFiles.openFiles.get? entry.openFileId = some f ∧
    f.target = .pipe id

theorem rowOfTables {k u : KernelData} (same : PipesEq k u) (id : PipeId) :
    u.pipe? id = k.pipe? id := by
  unfold KernelData.pipe?
  rw [show u.pipes = k.pipes from same]


set_option maxHeartbeats 8000000 in
theorem writeBody (args : Files.Write.Arguments) {ctx last : Context} {out : Outcome} {sink : PipeId}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (other : ¬ DescriptorNames ctx.kernel args.descriptor.toNat sink)
    (ran : (Files.Write.execute args).run ctx = .ok (out,last)) : last.kernel.pipe? sink = ctx.kernel.pipe? sink := by
  unfold Files.Write.execute at ran
  have ran0 := ProvableZdr.Gate.Proof.Transfers.run_get_bind ran
  clear ran
  dsimp only at ran0
  obtain ⟨table, c1, tableRun, ran1⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran0
  obtain ⟨e1, found⟩ := ProvableZdr.Gate.Proof.Transfers.run_getFileTable tableRun
  obtain ⟨space, c2, spaceRun, ran2⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran1
  obtain ⟨d, c3, fdRun, ran3⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran2
  have k3 : c3.kernel = ctx.kernel := by
    rw [ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun,
      ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun, e1]
  cases d with
  | none =>
    cases ran3
    exact rowOfTables (by unfold PipesEq; rw [k3]) sink
  | some d =>
    have fd := ProvableZdr.Gate.Proof.Transfers.run_descriptorContext fdRun
    obtain ⟨choice, c4, checked, ran4⟩ := ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.run_bind_ok ran3
    have k4 : c4.kernel = ctx.kernel :=
      (ProvableZdr.Gate.Proof.Transfers.checkedWrite _ _ _ _ checked).trans k3
    have prior : PipesEq ctx.kernel c4.kernel := by unfold PipesEq; rw [k4]
    have sockets4 : OnlyVsockSockets c4.kernel := by rw [k4]; exact sockets
    have ready4 : Files.DeliveryReady c4.kernel := by rw [k4]; exact ready
    cases choice with
    | error err =>
      cases ran4
      exact rowOfTables prior sink
    | ok access =>
      change (Files.FileOperations.write d space args.buffer args.count access).run c4 =
        .ok (out, last) at ran4
      unfold Files.FileOperations.write at ran4
      split at ran4 <;> first
        | exact rowOfTables (SinkRWArms.writeFile _ _ _ _ prior ran4) sink
        | exact rowOfTables (SinkRWArms.writeTty _ _ _ _ _ _ _ prior ran4) sink
        | exact rowOfTables (Pre.trans prior (SinkRWArms.eventfdWrite _ _ _ _ _ ran4)) sink
        | exact (writePipeOther ready4 ran4 sink (fun eq => other ⟨table,d.entry,d.openFile,found,
            fd ▸ d.descriptorPresent,d.openFilePresent,eq.symm ▸ (by assumption)⟩)).trans (rowOfTables prior sink)
        | exact rowOfTables (Pre.trans prior
            (SinkRWSend.socketSend_pipes _ _ sockets4 ready4 ran4)) sink
        | (cases ran4; done)
        | skip
      all_goals
        exact rowOfTables (Pre.trans prior (from_run (R := PipesEq) (by repeat' hwalk) ran4)) sink


private theorem namesBeforeGrowth {k g fd sink} (h : SinkRWRows.Grown k g)
    (named : DescriptorNames g fd sink) : DescriptorNames k fd sink := by
  obtain ⟨t,e,f,table,slot,opened,kind⟩ := named
  have tasks : g.task? = k.task? := funext fun _ => by simp only [KernelData.task?,h.tasks]
  exact ⟨t,e,f,by simpa only [KernelData.currentFileTable?,KernelData.currentTask?,tasks,
    KernelData.fileTable?,h.current,h.fileTables] using table,slot,by simpa only [h.openFiles] using opened,kind⟩

theorem writeRow (raw : RawArguments) {ctx last : Context} {out : Outcome} {sink : PipeId}
    (sockets : OnlyVsockSockets ctx.kernel) (ready : Files.DeliveryReady ctx.kernel)
    (other : ¬ DescriptorNames ctx.kernel (raw.arg1.setWidth 32).toNat sink)
    (ran : (growingStacks (Files.Write.execute (Files.Write.Arguments.decode raw))).run ctx = .ok (out,last)) :
    last.kernel.pipe? sink = ctx.kernel.pipe? sink :=
  ProvableZdr.Gate.Proof.Walk.retry_exit (P := fun k => SinkRWRows.Grown ctx.kernel k ∧ Files.DeliveryReady k)
    (Q := fun _ u => u.pipe? sink = ctx.kernel.pipe? sink)
    (fun _ _ _ _ _ _ h => ⟨h.1.grow _ _ _ _ _,SinkRWRows.ready_grow h.2 _ _ _ _ _⟩)
    (fun h r => (writeBody _ h.1.sockets h.2 (fun name => other (namesBeforeGrowth h.1 name)) r).trans
      (rowOfTables h.1.pipes sink))
    ⟨⟨rfl,rfl,rfl,rfl,rfl,sockets⟩,ready⟩ ran

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows

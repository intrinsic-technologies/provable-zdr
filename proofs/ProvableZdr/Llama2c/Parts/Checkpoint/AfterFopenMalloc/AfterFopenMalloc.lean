import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileMalloc
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.FopenInterior
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.FopenFrame

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.FopenInterior
open ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc.FopenFrame

theorem fopenEntrySp_after {l : Launch} {x : VM.State image} {v : Regs}
    {outer : List (Frame KernelData)} {t : Thread KernelData}
    (enter : Thread.enterFn image "fopen" v x.machine.external outer = some t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) :
    Llama2c.word v 4 = reg x.machine .rsp := by
  rw [Thread.enterFn_of_func Musl.Stdio.Fopen.lookup] at enter; cases enter
  have rel := Mallocng.ScratchDepth.Interior.running_relation ag run
  exact congrArg (Value.get 64) (rel.boundary.at_knows 4 4
    (by change (4, 4) ∈ entryMap (Fn.fopen.live 0); decide +kernel)).2

/-- `afterFopenMallocType` with the reply log existential (`log`), as
    `headerEntryAt` has it. The statement's own `rs` is only constrained by the
    public `fopen` post, which does not pin it to the actual log (`HeapTrace` is a
    per-element predicate), so the witness uses the actual `NativeReplies` log of
    `ret`. -/
abbrev afterFopenMallocLogType (l : Launch) : Prop :=
  ∀ {ds0 H0} {a : Fopen.Context} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List Fopen.Event}
    (frame : ReaderFrame l ds0 H0 .start ds x.machine)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (context : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "fopen" v ds x t outer)
    (post : (Fopen.timerSpec l.tid).post a o rs)
    (nonNull : word o.values 0 ≠ 0)
    (ret : ReaderRet l ds x outer o ds' y)
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (outside : CallLegs.OrdinaryTravel.OutsideHeap l ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine),
    ∃ (p : FileMalloc l) (nominal : Fdopen.Out) (log : List Fopen.Event), p.a = a ∧
      p.openResult nominal o log ∧ FileOwner p ∧
      ReaderFrame l ds0 H0 (.fileOpen (word o.values 0) p.J) ds' y.machine

/-- `afterFopenMalloc` with the log existential: the nested FILE malloc is replayed inside
    the `fopen` interior of `ret` (`fopen_opened_fileMalloc`) under the first-FILE
    malloc contract, which gives the tight post and the mapped owner of the same
    return; the `.fileOpen` frame is rebuilt as in `afterFopen` for `H = p.J`. -/
theorem afterFopenMallocLog {l : Composition.Launch} : afterFopenMallocLogType l := by
  intro ds0 H0 a v ds ds' x y t outer o _rs frame pre context regs entry _post nonNull ret ex atY outside store physical kernel
  obtain ⟨pd, z, u, i, rsLog, inside, log, runZ, retZ, go, hds'⟩ := ret
  obtain ⟨k0, hexp0, haEq⟩ := context
  let s0 := atPrefix l ds0
  let s0' : KernelState := { s0 with external := k0 }
  let reader0 : Call := { checkpointReaderCall s0 with mem := k0 }
  have ⟨slot', files', kernel', reentry', safe', cur'⟩ :=
    checkpointParts_expired hexp0 frame.cut0.extra frame.cut0.files frame.cut0.kernel
      frame.cut0.reentry frame.here0.1.2.2 frame.here0.1.1.current
  have dr0 := checkpointFopenDataRoom frame.cut0.heap frame.cut0.extra.noHeapSinceLaunch frame.cut0.kernel.dataLimit
  have dr' : Mallocng.DataRoom s0'.external H0 (Mallocng.Budget.need allocationBytes) :=
    fun proc lim hcp hsel => dr0 proc lim ((timers_currentProcess hexp0).symm.trans hcp) hsel
  obtain ⟨hrsp0, _, hcfg0, hpath0, hr90, hr80, hrcx0, hfs0, _⟩ := checkpointReaderCall_regs frame.cut0
  obtain ⟨caller, _, _, hpc0⟩ :=
    checkpointFopenCallerAndStatics_of_parts slot' files' dr' reader0 hrsp0 rfl hfs0
  have hToken : a.token = false := by rw [haEq]; rfl
  have hPc : a.caller.ret = 0x401f8c := by rw [haEq]; exact hpc0
  have hE : a.E = heapEnv l := by rw [haEq]; rfl
  have hH : a.H = H0 := by rw [haEq]; rfl
  have hTp : a.tp = 0x418078 := by rw [haEq]; rfl
  have hOld0 : a.old = 0 := by rw [haEq]; rfl
  have hModel : a.checkpoint = l.ports.model := by rw [haEq]; rfl
  have hRsp : reg x.machine .rsp = readerSp l ds0 - 96 :=
    (fopenEntrySp_after entry.enter entry.agrees entry.running).symm.trans regs.rsp
  have hSpLo : 0x419000 + 2304 ≤ (readerSp l ds0).toNat := frame.statics.floor
  have hSpHi : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
  have hRspNat : (reg x.machine .rsp).toNat = (readerSp l ds0).toNat - 96 := by
    rw [hRsp, BitVec.toNat_sub_of_le (by change 96 ≤ (readerSp l ds0).toNat; omega)]; rfl
  have hFloorInt : 0x401100 + 96 ≤ (reg x.machine .rsp).toNat := by omega
  have hTopRsp : (reg x.machine .rsp).toNat ≤ AddressSpace.userAddressLimit := by omega
  have hSocks : ∀ id, x.machine.external.socket? id = none := entry.kernel.socketAbsent
  have hZomb : NoExternalZombie x.machine.external := by
    obtain ⟨_, _, hs, _, _⟩ := entry.kernel.staged
    exact hs.zombies
  have hHeap0 : HeapAt l ds a.H := hH.symm ▸ frame.files.1
  have hBudg0 : BudgetAt l .checkpoint a.H := hH.symm ▸ frame.cut0.budget
  obtain ⟨p, nom, mEnd, turns2, hpa, hopRes, hmidVal, hdsEq, hnr2, hheapMEnd, hbudgMEnd, _, hfin, hown, paid⟩ :=
    fopen_opened_fileMalloc pre entry.enter entry.agrees entry.running entry.only
      hToken hPc hE frame.outside frame.files.2.2.2.1 hHeap0 hBudg0 hFloorInt hTopRsp hSocks hZomb
      inside log runZ retZ nonNull go
  have dest0 : Destinations (atFopen reader0).args (atFopen reader0).rsp :=
    Destinations.atCheckpoint frame.cut0 reader0 hrsp0 hr90 hr80 hrcx0
  obtain ⟨_, _, b16⟩ :=
    checkpointFileOriginAndCloseSite_of_parts slot' files' kernel' reentry' dr' safe' cur'
      reader0 hrsp0 rfl hcfg0 hpath0 dest0 hfs0 p (hpa.trans haEq)
  have hval : Llama2c.word o.values 0 = Llama2c.word nom.values 0 := hopRes.same
  have hexp : TimersExpired nom.store o.store := hopRes.times nonNull
  have hfinP : Fdopen.Finished (p.a.wrap p.inner) p.mid p.J nom := by rw [hpa]; exact hfin
  have hPE : p.a.E = heapEnv l := hpa.symm ▸ hE
  have hPH : p.a.H = H0 := hpa.symm ▸ hH
  have hPTp : p.a.tp = 0x418078 := hpa.symm ▸ hTp
  have hPOld0 : p.a.old = 0 := hpa.symm ▸ hOld0
  have hPToken : p.a.token = false := hpa.symm ▸ hToken
  have hPModel : p.a.checkpoint = l.ports.model := hpa.symm ▸ hModel
  have hPOld : Mallocng.HeapWF p.a.E p.a.H := by rw [hPE, hPH]; exact frame.files.1.inv.1
  have hPrsp : p.a.caller.rsp = readerSp l ds0 - 96 := by
    rw [hpa]; exact (congrArg (fun r => Llama2c.word r 4) pre.1.1.symm).trans regs.rsp
  have hPinj : AllInjective p.a.caller.mem := by
    rw [hpa, ← pre.1.2]; exact frame.statics.rodata.inj
  have frOpened := FopenRegionFrame.ofFopenOpened frame.cut0 frame.statics.top
    hPE hPOld hPTp hPrsp hPOld0 hPinj hfinP hexp
  have frXY : FopenRegionFrame l (readerSp l ds0) false x.machine.external y.machine.external := by
    rw [pre.1.2, ← hpa, ← store]; exact frOpened
  have hFree : ∃ t, p.a.caller.mem.currentFileTable? = some t ∧ ∀ fd, 3 ≤ fd → t.descriptors.get? fd = none := by
    rw [hpa, ← pre.1.2]; exact frame.files.2.2.2.2
  have ⟨hdesc3O, ft4O⟩ := FopenRegionFrame.opened_descriptors hPToken hPModel hFree hfinP hexp
  have hdesc3 : DescriptorIs y.machine.external 3 (.file l.ports.model) := store ▸ hdesc3O
  have ft4 : ∃ t, y.machine.external.currentFileTable? = some t ∧ ∀ fd, 4 ≤ fd → t.descriptors.get? fd = none :=
    store ▸ ft4O
  have hwin0 : Llama2c.Calls.Window p.a.caller.mem (readerSp l ds0 - 96) 2208 488 := by
    have w0' := slot'.locals.heap.window
    have hspSub : readerSp l ds0 - 96 = (reg s0' .rsp + 24 + 968) - BitVec.ofNat 64 1088 := by
      change reg s0 .rsp - 96 = (reg s0 .rsp + 24 + 968) - BitVec.ofNat 64 1088; bv_omega
    have w1' : Llama2c.Calls.Window s0'.external (readerSp l ds0 - 96) 2208 488 := by
      rw [hspSub]; exact (w0'.lower (by decide : 1088 ≤ 32712)).shrink (by decide) (by decide)
    rw [hpa, haEq]
    exact w1'.of_space (entryFrame reader0).space
  have hOldHere : Llama2c.Calls.HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488 := by
    rw [hpa, haEq]; exact caller.heap
  have hSubKeep : ∀ r ∈ closeKeep p.a.caller.rsp 488, r ∈ p.a.keep := by
    intro r hr
    rw [hpa, haEq] at hr ⊢
    exact List.mem_cons_of_mem _ (closeKeepOfOpen r hr)
  have hinvJO := FopenRegionFrame.opened_heapInv frame.cut0 hPE hPTp hPOld0 hPrsp hwin0 hOldHere hSubKeep frOpened hfinP hexp
  have hinvJ : Mallocng.HeapInv (heapEnv l) y.machine.external p.J := store ▸ hinvJO
  have hdsEq' : ds' = mEnd ++ turns2 := hds'.trans hdsEq
  have heapAt' : HeapAt l ds' p.J := by
    obtain ⟨fixed, k, hist⟩ := hheapMEnd.history
    exact ⟨by rw [atY]; exact hinvJ, hheapMEnd.base, fixed, k, by rw [hdsEq']; exact hist.travel turns2 hnr2⟩
  have hConsumed0 : ExitFile.consumed x.machine.external Musl.Stdio.stdin :=
    (frame.files.2.2.1.windows Musl.Stdio.stdin (.inl rfl)).2.2
  have hDrained0 : ExitFile.drained x.machine.external Musl.Stdio.stdout :=
    (frame.files.2.2.1.windows Musl.Stdio.stdout (.inr (.inl rfl))).2.1
  have stdio := FopenRegionFrame.opened_stdioInv frame.cut0 frame.files.2.1 hConsumed0
    store hval hPToken hPOld0 physical.2 hinvJ hdesc3 frXY hfinP hexp
  have cons' : ExitFile.consumed y.machine.external Musl.Stdio.stdin :=
    (FopenRegionFrame.dataLoad frXY (by decide) (FopenRegionFrame.cleanDataRange (by decide))).trans
      (hConsumed0.trans (FopenRegionFrame.dataLoad frXY (by decide) (FopenRegionFrame.cleanDataRange (by decide))).symm)
  have drain' : ExitFile.drained y.machine.external Musl.Stdio.stdout :=
    (FopenRegionFrame.dataLoad frXY (by decide) (FopenRegionFrame.cleanDataRange (by decide))).trans
      (hDrained0.trans (FopenRegionFrame.dataLoad frXY (by decide) (FopenRegionFrame.cleanDataRange (by decide))).symm)
  have eof' : (field y.machine.external Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 →
      Spec.Llama2c.pipeBytes y.machine l.ports.source = [] := by
    intro hflag
    have hflEq : field y.machine.external Musl.Stdio.stdin 0 32 = field x.machine.external Musl.Stdio.stdin 0 32 :=
      FopenRegionFrame.dataLoad frXY (by decide) (FopenRegionFrame.cleanDataRange (by decide))
    rw [hflEq] at hflag
    have hpipeEq : Spec.Llama2c.pipeBytes y.machine l.ports.source =
        Spec.Llama2c.pipeBytes x.machine l.ports.source := by
      simp only [Spec.Llama2c.pipeBytes, frXY.sourcePipe]
    exact hpipeEq.trans (frame.files.2.1.eof hflag).1
  have got' : memLoad y.machine.external 0x416fd8 64 = 0x40ef2c :=
    (FopenRegionFrame.dataLoad frXY (by decide) (FopenRegionFrame.cleanDataRange (by decide))).trans
      frame.files.2.1.gotFdopen
  have hpre : ds0 <+: ds' :=
    frame.prefix_.trans (by rw [hds']; exact (List.prefix_append ds pd).trans (List.prefix_append _ _))
  exact ⟨p, nom, rsLog, hpa, hopRes, hown,
    { ex0 := frame.ex0
      cut0 := frame.cut0
      here0 := frame.here0
      prefix_ := hpre
      ex := ex
      at_ := atY
      outside := outside
      kept := FopenRegionFrame.readerKept_of_frame frame.cut0 frame.kept frXY
      files := ⟨p, rfl, b16, heapAt', hbudgMEnd, hmidVal, nonNull, hdesc3, stdio,
        cons', drain', eof', got', ft4⟩
      statics := FopenRegionFrame.readerStatics_of_frame frame.cut0 frame.statics frXY
      kernel := kernel
      physical := physical
      allocations := hds' ▸ paid }⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc

import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites.Memory
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Advance

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Img Musl.Stdio Mallocng Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointSiteStages
open ConfigSites Mallocng.ScratchDepth.Interior

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

theorem slotBounds {sp p : Ptr} (eqn : p = sp-96) (floor : 0x419000+2304 ≤ sp.toNat)
    {depth : Nat} (lo : 96 ≤ depth) (hi : depth ≤ 4096) : InDest sp p 8 depth := by
  left
  subst p
  change (sp-BitVec.ofNat 64 depth).toNat ≤ (sp-BitVec.ofNat 64 96).toNat ∧
    (sp-BitVec.ofNat 64 96).toNat+8 ≤ (sp-BitVec.ofNat 64 48).toNat
  rw [rsp_sub_toNat (by omega),rsp_sub_toNat (by omega),rsp_sub_toNat (by omega)]
  omega

theorem timerPipes {k m} (t : TimersExpired k m) : m.pipes = k.pipes := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem keptPipes {k m W} (h : KeptBytes k m W) : m.pipes = k.pipes := by
  obtain ⟨_,eqn⟩ := h.eq
  rw [eqn]

theorem layoutRegs {l ds0 v w k m}
    (old : layout l ds0 v k)
    (same : ∀ i : Fin Reg.count, i ∈ Musl.calleeSaved → w[i] = v[i])
    (spill : memLoad m ((readerSp l ds0 - 96)+16) 64 = readerSp l ds0+136)
    (sent : ReaderSentinels l ds0 m) : layout l ds0 w m := by
  obtain ⟨bp,r12,r13,r14,r15,fs,df,_⟩ := old
  exact ⟨(congrArg (Value.get 64) (same 5 (by decide))).trans bp,
    (congrArg (Value.get 64) (same 12 (by decide))).trans r12,
    (congrArg (Value.get 64) (same 13 (by decide))).trans r13,
    (congrArg (Value.get 64) (same 14 (by decide))).trans r14,
    (congrArg (Value.get 64) (same 15 (by decide))).trans r15,
    (congrArg (Value.get 64) (same 53 (by decide))).trans fs,
    (congrArg (Value.get 1) (same 22 (by decide))).trans df,spill,sentinels_iff.mpr sent⟩

noncomputable abbrev B17 (v : Regs) (k : KernelData) := block 17 (Fn.read_checkpoint.b17 place_read_checkpoint) v k []

theorem openHandoff {l ds0 H0 ds x v k w dest y m} (rules : LocalRules)
    (atT : AtThread l ds0 H0 .closed ds x (B17 v k)) (slotEq : slot v = readerSp l ds0-96)
    (old : layout l ds0 v k) (path : pathAt l ds0 k) (header : parsedHeader l ds0 x.machine)
    (wr : Writable code k (slot v) 8) (source : sourceAt l ds0 x.machine)
    (shape : OpenArgs v w) (raw : RawOpenEntry l (rawCall v w k))
    (vm : AtPrefixVM l ds dest y (openThread w m)) (time : TimersExpired (rawCall v w k).mem m) :
    OpenAt l ds0 H0 ⟨w,m⟩ dest y := by
  let base := slot v
  have baseEq : base = readerSp l ds0-96 := slotEq
  have stack : (rawCall v w k).rsp = base := shape.2.2.2.1
  have high : base.toNat+488 ≤ Memory.userLimit := stack ▸ raw.frame.window.high
  have floor := atT.frame.statics.floor
  have low : 0x4180ac ≤ base.toNat := by
    have hn := rsp_sub_toNat (a:=readerSp l ds0) (k:=96) (by omega)
    change (readerSp l ds0-96).toNat = _ at hn
    rw [baseEq,hn]; omega
  have bytes := KeptBytes.store k (slot v) (0x40208f : Ptr)
  have kx : k = x.machine.external := (running_relation atT.agrees atT.running).store
  obtain ⟨pref,ex,aty,out,ag,run,only,safe,pipe,kern⟩ := vm
  have my : m = y.machine.external := (running_relation ag run).store
  have keep : KeptBytes x.machine.external (rawCall v w k).mem [(base,8)] := kx ▸ bytes
  have time' : TimersExpired (rawCall v w k).mem y.machine.external := my ▸ time
  have within (d : Nat) (lo : 96 ≤ d) (hi : d ≤ 4096) :
      ∀ r ∈ [(base,8)], InDest (readerSp l ds0) r.1 r.2 d := by
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact slotBounds baseEq floor lo hi
  have fr := rules.ofKeptBytes l atT.frame keep (within 4096 (by decide) (by decide)) time' pref ex aty out ⟨safe,pipe⟩ kern
  have extra := rules.ofKeptBytesExtra l atT.frame (kx ▸ pathAt_iff_extra.mp path)
    keep (within 4096 (by decide) (by decide)) time' pref ex aty out ⟨safe,pipe⟩ kern
  have sent := rules.ofKeptBytesSentinels l atT.frame (kx ▸ old.sentinels')
    keep (within 96 (by decide) (by decide)) time' pref ex aty out ⟨safe,pipe⟩ kern
  have view := (storeView (p:=base) bytes (kx.symm ▸ atT.frame.statics.rodata.inj) low high
    (fun r hr => List.mem_singleton.mp hr ▸ Or.inl ⟨rfl,rfl⟩)).trans (timerView time)
  have shut := view.shutdown (kx.symm ▸ atT.reads) (kx.symm ▸ atT.tidWord)
  have h' : View base x.machine.external y.machine.external := my ▸ kx ▸ view
  have regs (i : Fin Reg.count) (hi : i ∈ Musl.calleeSaved) : w[i] = v[i] := by
    apply shape.2.2.2.2.get i.val i.isLt
    revert i; decide
  have eq17 := ((running_relation atT.agrees atT.running).boundary.at_knows 39 39
    (by change (39,39) ∈ entryMap (Fn.read_checkpoint.live 17); decide +kernel)).2
  have eqOpen := ((running_relation ag run).boundary.at_knows 39 39
    (by change (39,39) ∈ entryMap (Fn.open_.live 0); decide +kernel)).2
  have ctrl := atT.control
  rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture] at ctrl
  have pc := (prepare shape wr raw).1
  have timeLoad := Musl.memLoad_of_memory time.memory.1 time.memory.2.1 (word w 4) 64
  have spill := view.stack high 16 64 (by decide) (by decide) (.inl (by decide))
  rw [baseEq] at spill
  refine ⟨⟨fr,ag,run,only,?_,my ▸ shut.1,my ▸ shut.2⟩,rawTimers raw time,timeLoad.trans pc,
    shape.2.1,shape.1.trans old.1,⟨shape.2.2.2.1.trans slotEq,raw.fs⟩,my.symm ▸ extra,
    layoutRegs old regs (spill.trans old.2.2.2.2.2.2.2.1) (my.symm ▸ sent),
    h'.header baseEq high header,?_⟩
  · rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    exact (congrArg (fun v : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (v.get 32))
      (eqOpen.symm.trans ((regs 39 (by decide)).trans eq17))).trans ctrl
  · have pipes : y.machine.external.pipes = x.machine.external.pipes := by
      rw [←my,←kx]; exact (timerPipes time).trans (keptPipes bytes)
    exact Eq.trans (by unfold Llama2c.pipeBytes KernelData.pipe?; rw [pipes]) source

end ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites

import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 18000
set_option maxHeartbeats 800000

/-- Replay only the timer updates to the checkpoint cut, preserving the
    physical machine's registers and the checkpoint slot used for FILE origin. -/
private theorem withTimers {l ds H s k k'} (times : TimersExpired k k')
    (slot : CheckpointSlot l ds H s) (files : Concrete.StdioInv l s H)
    (kernel : KernelFacts l s) (reentry : Reentry s)
    (safe : Spec.Llama2c.Safe l.initial s l.tid l.ports)
    (current : s.external.current = some l.tid)
    (room : DataRoom s.external H (Budget.need allocationBytes)) (eqn : k = s.external) :
    let s' := {s with external := k'}
    CheckpointSlot l ds H s' ∧ Concrete.StdioInv l s' H ∧ KernelFacts l s' ∧ Reentry s' ∧
      Spec.Llama2c.Safe l.initial s' l.tid l.ports ∧ k'.current = some l.tid ∧
      DataRoom k' H (Budget.need allocationBytes) := by
  induction times generalizing s with
  | refl => rw [eqn]; exact ⟨slot,files,kernel,reentry,safe,current,room⟩
  | @expire a b f opened st dl tm found target armed rest ih =>
    subst a
    let s' := {s with external := expiredKernel s.external f st dl tm}
    have slot' : CheckpointSlot l ds H s' :=
      {slot with rodata := ⟨slot.rodata.access,slot.rodata.byte,slot.rodata.inj⟩
                 locals := localsAfterExpiry slot.locals f st dl tm
                 noOutput := ⟨slot.noOutput.sink,slot.noOutput.stdout,slot.noOutput.stderr⟩}
    have re' : Reentry s' := by
      have h := reentry.processor
      refine ⟨reentry.cpl,reentry.thread,⟨h.efer,h.cr4,h.debug,h.aet,h.event,h.active,h.msr,?_,
        h.cr0Value,h.cr4Value,h.supported⟩,⟨reentry.syscall.lstar,reentry.syscall.sce⟩,reentry.code⟩
      exact @DecoderFeatures.of_sameControls (LinuxUserProofs.Platform.Profile.bindings 0) KernelData s s'
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ h.features
    exact ih (s:=s') slot' (stdioAfterExpiry dl tm files found target) (kernelAfterExpiry dl tm kernel safe found target armed)
      re' (safeAfterExpiry dl tm safe found target) current room rfl

private theorem originWithTimers {l ds H s k} (hist : TimersExpired s.external k)
    (slot : CheckpointSlot l ds H s) (files : Concrete.StdioInv l s H)
    (kernel : KernelFacts l s) (reentry : Reentry s) (safe : Spec.Llama2c.Safe l.initial s l.tid l.ports)
    (current : s.external.current = some l.tid) (room : DataRoom s.external H (Budget.need allocationBytes))
    (reader : Call) (mem : reader.mem = k) (rsp : reader.rsp = reg s .rsp) (path : word reader.args 7 = reg s .rdi)
    (cfg : word reader.args 6 = reader.rsp + 104) (fs : word reader.args 53 = 0x418078)
    (dest : Destinations (atFopen reader).args (atFopen reader).rsp)
    (p : FileMalloc l) (ctx : p.a = checkpointFopenContext l H reader (reg s .rdi)) :
    ∃ pages, FileOrigin p pages ∧ B16CloseContext l p (reg s .rdi) := by
  obtain ⟨slot',files',ker',re',sf',cur',room'⟩ :=
    withTimers hist slot files kernel reentry safe current room rfl
  let next := {s with external := k}
  exact checkpointFileOriginAndCloseContext_of_parts (s:=next) (ds:=ds) (H:=H)
    slot' files' ker' re' room' sf' cur' reader rsp mem cfg path dest fs p ctx

theorem originAtReturn {l ds0 H0 ph now s} (frame : ReaderFrame l ds0 H0 ph now s)
    {p : FileMalloc l} (ctx : ReaderFopenContext l ds0 H0 p.a) :
    ∃ pages, FileOrigin p pages ∧ B16CloseContext l p (reg (atPrefix l ds0) .rdi) := by
  obtain ⟨k,hist,eqn⟩ := ctx
  let cut := frame.cut0
  let init := atPrefix l ds0
  let reader := {checkpointReaderCall init with mem := k}
  have slot : CheckpointSlot l ds0 H0 init := cut.extra
  have regs := checkpointReaderCall_regs cut
  have dest := Destinations.atCheckpoint cut reader regs.1 regs.2.2.2.2.1 regs.2.2.2.2.2.1 regs.2.2.2.2.2.2.1
  exact originWithTimers hist slot cut.files cut.kernel cut.reentry frame.here0.1.2.2 frame.here0.1.1.current
    (checkpointFopenDataRoom cut.heap slot.noHeapSinceLaunch cut.kernel.dataLimit) reader rfl regs.1
    regs.2.2.2.1 regs.2.2.1 regs.2.2.2.2.2.2.2.1 dest p eqn

theorem callerGeometry {l ds0 H0 ph now s a} (frame : ReaderFrame l ds0 H0 ph now s)
    (ctx : ReaderFopenContext l ds0 H0 a) :
    FopenCaller a 1120 488 ∧ StdioLayout a.E a.tp a.caller.rsp 1120 488 := by
  obtain ⟨k,hist,rfl⟩ := ctx
  let cut := frame.cut0
  let init := atPrefix l ds0
  let reader := {checkpointReaderCall init with mem := k}
  have slot : CheckpointSlot l ds0 H0 init := cut.extra
  have regs := checkpointReaderCall_regs cut
  obtain ⟨slot',files,_,_,_,_,room⟩ :=
    withTimers hist slot cut.files cut.kernel cut.reentry frame.here0.1.2.2 frame.here0.1.1.current
      (checkpointFopenDataRoom cut.heap slot.noHeapSinceLaunch cut.kernel.dataLimit) rfl
  have caller := (checkpointFopenCallerAndStatics_of_parts slot' files room reader regs.1 rfl
    regs.2.2.2.2.2.2.2.1).1
  have geo := slot.locals.layout
  refine ⟨caller,⟨geo.codeEq,geo.text,geo.rodata,geo.dataSeg,rfl,caller.foreign,?_⟩⟩
  change 0x419000 ≤ (reader.rsp - 96).toNat - 1120
  rw [show reader.rsp = readerSp l ds0 from regs.1]
  have floor := frame.statics.floor
  change 0x419000 ≤ (readerSp l ds0 - BitVec.ofNat 64 96).toNat - 1120
  rw [rsp_sub_toNat (by omega)]
  omega

end ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites

import ProvableZdr.Gate.CryptoBridge.Walk.CopyStores
import ProvableZdr.Gate.CryptoBridge.Walk.LowOperands
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatStep
import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatAccess

namespace ProvableZdr.Gate.CryptoBridge.CopyRepeat
open Proof Proof.Crypto Prelude X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate
open CryptoBridge.P256Body (CopySite)
attribute [local instance] bodyBindings

def copyRepeatOp : CopySite → AesGcm.RepeatOp
  | .headBytes | .tailBytes => .movsb
  | .words => .movsq

structure CopyRepeatRow {text} (table : BodyTable text) (site : CopySite) (releasePC : BitVec 64) : Prop where
  row : ∃ row, table.lookup releasePC.toNat = some row ∧ row.bytes = (copyRepeatOp site).bytes ∧
    refusalFree row.bytes = true ∧
    row.effect = repMovsStepEffect (8*site.width) releasePC site.length

/-- The registered single-iteration effect, including the zero-count register
self-writes, for a MOVS or STOS release instruction. -/
def stringRowEffect (op : AesGcm.RepeatOp) (pc : BitVec 64) : KernelState → Effect :=
  match op with
  | .movsb => repMovsStepEffect 8 pc 2
  | .movsq => repMovsStepEffect 64 pc 3
  | .stosb => repStosStepEffect 8 pc 2
  | .stosq => repStosStepEffect 64 pc 3

structure StringRow {text} (table : BodyTable text) (op : AesGcm.RepeatOp) (pc : BitVec 64) : Prop where
  row : ∃ row, table.lookup pc.toNat = some row ∧ row.bytes = op.bytes ∧
    refusalFree row.bytes = true ∧ row.effect = stringRowEffect op pc

theorem CopyRepeatRow.stringRow {text} {table : BodyTable text} {site pc} (reg : CopyRepeatRow table site pc) :
    StringRow table (copyRepeatOp site) pc := by
  cases site <;> exact ⟨reg.row⟩

private theorem zeroHeld (op : AesGcm.RepeatOp) {releasePC : BitVec 64} {k u : KernelState} (i : StepInputs)
    (zero : rcx.read (attemptState k i.bits) = 0)
    (held : (repZeroEffect releasePC op.bytes.length (attemptState k i.bits)).Holds (clearRep k) (clearRep u)) :
    (stringRowEffect op releasePC (attemptState k i.bits)).Holds (clearRep k) (clearRep u) := by
  cases op with
  | movsb | movsq => exact repMovsStepEffect_holds_zero zero held rfl rfl rfl
  | stosb | stosq => exact repStosStepEffect_holds_zero zero held rfl rfl

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The zero-count phase retires one instruction. The registered row retains
its actual register self-writes and the exact memory frame on all machines. -/
theorem stringZeroStep {w h e ret state initial f g n m tick r p k live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k)
    (op : AesGcm.RepeatOp) {releasePC : BitVec 64} (reg : StringRow (keyBodyTable w key) op releasePC) (ip : k.RIP = releasePC)
    (zero : rcx.read r = 0) (ready : KeyReady live r p k) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧
      KeyReady live t q u ∧ t.RIP = releasePC + BitVec.ofNat 64 op.bytes.length := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨large,small,text,_⟩ := here.images key v dep ep call fp src
    (keyLoadedAtEntry valid) (keyLoadedAtEntry (keyRunnerValid w key fp machine valid))
  obtain ⟨ref,sel⟩ := here.selected src (by obtain ⟨x,h,_⟩ := (deploymentAtCall dep ep call).user; exact ⟨x,h⟩)
  obtain ⟨row,registered,enc,free,eff⟩ := reg.row
  have found : (keyBodyTable w key).lookup k.RIP.toNat = some row := ip ▸ registered
  have atPC : row.pc = k.RIP := BitVec.toNat_inj.mp (BodyTable.at_pc found).1
  obtain ⟨_,bytes,raw,kernel⟩ := keyRowFetch key large text cur.fullCPU.rip found
  obtain ⟨_,_,shadow,_⟩ := keyRowFetch key small text cur.smallCPU.rip found
  have fetched : CodeIn (codeRange k.RIP row.bytes) k := atPC ▸ kernel
  have len : 0 < row.bytes.length ∧ row.bytes.length ≤ 15 := by rw [enc]; cases op <;> decide
  have accept := refusal_of_codeAt k row.bytes free (fun j hj => (fetched _ (mem_codeRange _ _ j hj)).2)
    (fetched.below len.1 (by omega))
  rw [atPC,ip,enc] at raw shadow kernel
  have current : rcx.read k = 0 := (show rcx.read r = rcx.read k from congrArg (fun g => g[gprIndex 1]) cur.fullCPU.regs).symm.trans zero
  have other : rcx.read p = 0 := (show rcx.read p = rcx.read k from congrArg (fun g => g[gprIndex 1]) cur.smallCPU.regs).trans current
  obtain ⟨t,u,bare,ordinary,obs,flags,rr,kr,rep,krep,empty,held⟩ :=
    op.zero_step_effect releasePC raw ready.ram.midRep ⟨cur.fullCPU.rip.trans ip,zero⟩ ref sel cur.fullCPU
      ready.flags i ready.kernel.readyMidRepAt.of_inputs kernel accept (frame w e)
  obtain ⟨q,u',restricted,ordinary',smallCPU,smallFlags,qr,_,qrep,_,_,_⟩ :=
    op.zero_step_effect releasePC shadow ready.shadow.midRep ⟨cur.smallCPU.rip.trans ip,other⟩ ref sel cur.smallCPU
      ready.shadowFlags i ready.kernel.readyMidRepAt.of_inputs kernel accept (frame w e)
  cases (Step.Result.next.inj (ordinary.step.symm.trans ordinary'.step)).1
  have evaluated : (keyBodyTable w key).evaluatedWrites k i = (row.effect (attemptState k i.bits)).writes := by
    simp only [BodyTable.evaluatedWrites,BodyTable.writes_of_lookup found,Option.getD_some]
  have noMem : ∀ x ∈ (keyBodyTable w key).evaluatedWrites k i, x.component.isMem = false := by
    rw [evaluated,eff]
    have z : rcx.read (attemptState k i.bits) = 0 := current
    cases op <;> simp [stringRowEffect,repMovsStepEffect,repStosStepEffect,z,Write.component,Operand.component,Component.isMem]
  have exactR := (op.zero_rules (σ := Ram) releasePC).2 r ready.ram.midRep raw ⟨cur.fullCPU.rip.trans ip,zero⟩ t bare
  have exactQ := (op.zero_rules (σ := Ram) releasePC).2 p ready.shadow.midRep shadow ⟨cur.smallCPU.rip.trans ip,other⟩ q restricted
  have noR : t.external = r.external := exactR
  have noQ : q.external = p.external := exactQ
  have rd := kr.ready krep
  refine ⟨t,q,u,⟨bare,restricted,ordinary,obs,smallCPU,fun _ _ => rd,⟨row,found,bytes,fetched,.inr ?_⟩,
    noR.trans (applyWrites_external_of_noMem _ r noMem).symm,noQ.trans (applyWrites_external_of_noMem _ p noMem).symm,
    FootprintFrame.of_noMem _ noMem empty.exactMem,
    Crypto.readyCore_of_readyAt ready.kernel⟩,⟨rr.ready rep,qr.ready qrep,rd,flags,smallFlags⟩,?_⟩
  · rw [eff]
    exact zeroHeld op i current held
  · exact obs.rip.trans held.rip


private theorem shadowGuard {text} {table : BodyTable text} {b inside initial origin im j r p k}
    {v : EntryView origin initial} (fp : Footprint v im)
    (here : KeyReach table inside b v.watch initial (runnerRAM v) origin j r p k)
    (left : Ascon.AtCPU v.watch r k) (right : Ascon.AtCPU v.watch p k) (op : AesGcm.RepeatOp) {releasePC : BitVec 64}
    (guard : op.pre releasePC r) : op.pre releasePC p := by
  have regs : p.GPR = r.GPR := right.regs.trans left.regs.symm
  have si : rsi.read p = rsi.read r := congrArg (fun g => g[gprIndex 6]) regs
  have di : rdi.read p = rdi.read r := congrArg (fun g => g[gprIndex 7]) regs
  have cx : rcx.read p = rcx.read r := congrArg (fun g => g[gprIndex 1]) regs
  have rip : p.RIP = r.RIP := right.rip.trans left.rip.symm
  have df : dfBit p.RFLAGS = dfBit r.RFLAGS := right.direction.trans left.direction.symm
  cases op
  case stosb | stosq =>
    exact ⟨⟨rip.trans guard.rip,df.trans guard.df,di ▸ (here.rawPermissions fp _ _).2.mp guard.write⟩,cx ▸ guard.rcx⟩
  all_goals refine ⟨⟨rip.trans guard.rip,df.trans guard.df,?_,?_⟩,cx ▸ guard.rcx⟩
  all_goals first
    | exact si ▸ ((here.rawPermissions fp _ _).1.mp ⟨guard.read.low,guard.read.mem⟩).readable
    | exact di ▸ (here.rawPermissions fp _ _).2.mp guard.write

/-- Mid-REP successors remain paired and preserve all supplied live flags.
The repeat bit distinguishes the last iteration from a repeated fetch. -/
structure CopyMidReady (live : StatusFlag → Prop) (r p : RamState) (k : KernelState) : Prop where
  ram : ReadyMidRep r
  shadow : ReadyMidRep p
  kernel : ReadyMidRepAt 0 false k
  flags : SameFlags live r k
  shadowFlags : SameFlags live p k

theorem stringIterStep {w h e ret state initial f g n m tick r p k live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k)
    (op : AesGcm.RepeatOp) {releasePC : BitVec 64} (reg : StringRow (keyBodyTable w key) op releasePC) (ip : k.RIP = releasePC)
    (guard : op.pre releasePC r)
    (source : ∀ j < op.sourceWidth, v.watch (rsi.read r + BitVec.ofNat 64 j))
    (dest : ∀ j < op.storeWidth, frame w e (rdi.read k + BitVec.ofNat 64 j).toNat)
    (outside : releasePC ≠ (returnBoundary initial).rip)
    (fallthrough : releasePC + BitVec.ofNat 64 op.bytes.length ≠ (returnBoundary initial).rip)
    (rd : CopyMidReady live r p k) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧
      CopyMidReady live t q u ∧ t.Repeat_String_Operation = repIterFlag r ∧
      q.Repeat_String_Operation = t.Repeat_String_Operation ∧ u.Repeat_String_Operation = t.Repeat_String_Operation := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨large,small,text,apart⟩ := here.images key v dep ep call fp src
    (keyLoadedAtEntry valid) (keyLoadedAtEntry (keyRunnerValid w key fp machine valid))
  obtain ⟨ref,sel⟩ := here.selected src (by obtain ⟨x,h,_⟩ := (deploymentAtCall dep ep call).user; exact ⟨x,h⟩)
  obtain ⟨row,registered,enc,free,eff⟩ := reg.row
  have found : (keyBodyTable w key).lookup k.RIP.toNat = some row := ip ▸ registered
  have atPC : row.pc = k.RIP := BitVec.toNat_inj.mp (BodyTable.at_pc found).1
  obtain ⟨_,bytes,raw,kernel⟩ := keyRowFetch key large text cur.fullCPU.rip found
  obtain ⟨_,_,shadow,_⟩ := keyRowFetch key small text cur.smallCPU.rip found
  have fetched : CodeIn (codeRange k.RIP row.bytes) k := atPC ▸ kernel
  have len : 0 < row.bytes.length ∧ row.bytes.length ≤ 15 := by rw [enc]; cases op <;> decide
  have accept := refusal_of_codeAt k row.bytes free (fun j hj => (fetched _ (mem_codeRange _ _ j hj)).2)
    (fetched.below len.1 (by omega))
  rw [atPC,ip,enc] at raw shadow kernel
  have resident := (here.space src) ▸ keyResidentAtEntry w v dep ep call fp
  have dstEq : rdi.read r = rdi.read k := congrArg (fun g => g[gprIndex 7]) cur.fullCPU.regs
  have low : (rdi.read k).toNat + op.storeWidth ≤ 2^47 := by
    rw [← dstEq]; cases op <;> exact Nat.le_trans guard.write.low (by decide : 2^32 ≤ 2^47)
  have access : Accessible .Memory_Write k.external (rdi.read k) op.storeWidth := by
    intro j hj
    obtain ⟨mapping,_,lookup,_,_,rwPerm⟩ := resident _ (dest j hj)
    have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    have addr : (rdi.read k + BitVec.ofNat 64 j).toNat = (rdi.read k).toNat+j :=
      (BitVec.toNat_add_of_lt (by rw [small]; omega)).trans (congrArg (_+·) small)
    exact ⟨mapping,addr ▸ lookup,by rw [rwPerm]; rfl⟩
  have process := op.process_guard guard cur.fullCPU source access i
  have shadowPre := shadowGuard fp here cur.fullCPU cur.smallCPU op guard
  have si : rsi.read p = rsi.read r := congrArg (fun g => g[gprIndex 6]) (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have smallSource : ∀ j < op.sourceWidth, v.watch (rsi.read p + BitVec.ofNat 64 j) := si ▸ source
  obtain ⟨t,u,bare,ordinary,obs,flags,rt,uk,rep,same,held,ext⟩ :=
    op.iter_step releasePC (unitStringStride 0) rd.ram raw guard ref sel cur.fullCPU rd.flags i
      rd.kernel.of_inputs kernel process accept source (fun _ _ a _ => apart.noWriteAlias v.watch a)
  obtain ⟨q,u',restricted,ordinary',smallCPU,smallFlags,qr,_,_,sameQ,_,_⟩ :=
    op.iter_step releasePC (unitStringStride 0) rd.shadow shadow shadowPre ref sel cur.smallCPU rd.shadowFlags i
      rd.kernel.of_inputs kernel process accept smallSource (fun _ _ a _ => apart.noWriteAlias v.watch a)
  cases (Step.Result.next.inj (ordinary.step.symm.trans ordinary'.step)).1
  have cx : rcx.read r = rcx.read (attemptState k i.bits) := congrArg (fun g => g[gprIndex 1]) cur.fullCPU.regs
  have nz : rcx.read (attemptState k i.bits) ≠ 0 := cx ▸ (show rcx.read r ≠ 0 by cases op <;> exact guard.rcx)
  have decoded : row.effect (attemptState k i.bits) = op.effect releasePC (attemptState k i.bits) := by
    rw [eff]; cases op <;> simp only [stringRowEffect,repMovsStepEffect,repStosStepEffect,nz,↓reduceIte] <;> rfl
  have evaluated : (keyBodyTable w key).evaluatedWrites k i = (op.effect releasePC (attemptState k i.bits)).writes := by
    simp only [BodyTable.evaluatedWrites,BodyTable.writes_of_lookup found,Option.getD_some,decoded]
  have largeEq := op.iter_effect_eq releasePC cur.fullCPU i source
  have smallEq := op.iter_effect_eq releasePC cur.smallCPU i smallSource
  have exactR := (op.iter_rules (σ := Ram) releasePC (unitStringStride 0)).2 r rd.ram raw guard t bare
  have exactQ := (op.iter_rules (σ := Ram) releasePC (unitStringStride 0)).2 p rd.shadow shadow shadowPre q restricted
  have atReturn : t.RIP = (returnBoundary initial).rip → t.regValue .rsp = (returnBoundary initial).rsp →
      ReadyToStepAt 0 false u := by
    intro atBoundary _
    have atIP := obs.rip.symm.trans atBoundary
    have pos := held.rip
    change u.RIP = (returnBoundary initial).rip at atIP
    cases op <;> simp only [AesGcm.RepeatOp.effect,repMovsIterEffect,repStosIterEffect] at pos <;>
      split at pos <;> first | exact (outside (pos.symm.trans atIP)).elim | exact (fallthrough (pos.symm.trans atIP)).elim
  refine ⟨t,q,u,⟨bare,restricted,ordinary,obs,smallCPU,atReturn,⟨row,found,bytes,fetched,.inr (decoded ▸ held)⟩,
    ?_,?_,?_,by
      letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
      letI := LinuxUser.Attempt.translation false
      letI := LinuxUser.Attempt.delivery
      letI := LinuxUserProofs.memoryModel 0 false
      exact _root_.X86Proofs.ReadyMidRep.readyToStepCore rd.kernel⟩,⟨rt,qr,uk,flags,smallFlags⟩,rep,sameQ.trans same.symm,same.symm⟩
  · rw [evaluated,← largeEq]; exact exactR
  · rw [evaluated,← smallEq]; exact exactQ
  · rw [evaluated]
    exact op.iter_frame releasePC i _ held ext dest (fun j _ => apart.noWriteAlias _ _)

end ProvableZdr.Gate.CryptoBridge.CopyRepeat

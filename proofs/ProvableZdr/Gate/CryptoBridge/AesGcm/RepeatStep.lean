import ProvableZdr.Gate.CryptoBridge.AesGcm.Repetition
import ProvableZdr.Gate.CryptoBridge.Footprint

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Bridge

/-- With RCX zero, all six sites advance past the instruction and clear the
hardware repeat bit. Register self-writes preserve their values and the backing. -/
theorem RepeatOp.zero_step_effect [bare : Bindings] (op : RepeatOp) {r : RamState} {s : KernelState}
    {tid watch live} (p : BitVec 64) (codeR : CodeIn (codeRange p op.bytes) r)
    (readyR : ReadyMidRep r) (zero : RepZeroPre p r)
    (ref : KernelData.UserExecution s.external tid) (selected : s.external.userExecution? tid = some ref)
    (obs : Ascon.AtCPU watch r s) (flags : SameFlags live r s) (i : StepInputs)
    (readyS : ReadyMidRepAt i.tsc i.pageFaultPresent s) (codeS : CodeIn (codeRange p op.bytes) s)
    (allow : LinuxUser.Machine.refusal (Attempt.fetch s.external) s.RIP = none) (inside : Nat → Prop) :
    ∃ t u, Machine.step r = some (.next t) ∧ Ordinary tid s i u ∧ Ascon.AtCPU watch t u ∧
      SameFlags live t u ∧ ReadyMidRep t ∧ ReadyMidRepAt 0 false u ∧
      t.Repeat_String_Operation = false ∧ u.Repeat_String_Operation = false ∧
      FootprintFrame (repZeroEffect p op.bytes.length s).writes inside s u ∧
      (repZeroEffect p op.bytes.length (attemptState s i.bits)).Holds (clearRep s) (clearRep u) := by
  have ram := op.zero_rules (σ := Ram) p
  letI : Bindings := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stringModel i.tsc i.pageFaultPresent
  have process := op.zero_rules (σ := KernelData) p
  have cx : rcx.read (attemptState s i.bits) = rcx.read r := by
    change s.GPR[gprIndex 1] = r.GPR[gprIndex 1]
    rw [obs.regs]
    rfl
  have az : RepZeroPre p (attemptState s i.bits) := ⟨obs.rip.symm.trans zero.rip, cx.trans zero.rcxZero⟩
  have project : ProjectedEffects live (clearRep r) (clearRep s)
      (repZeroEffect p op.bytes.length r) (repZeroEffect p op.bytes.length (attemptState s i.bits)) := by
    refine ⟨rfl, rfl, ?_⟩
    intro f used
    exact ⟨_, rfl, congrArg some (flags f used).symm⟩
  obtain ⟨t, u, step, run, cpu, fl, rt, ru, rep, same, _, held, _, ext⟩ :=
    @paired_rep_iteration bare _ _ _ _ _ _ _ _ _ _ _ _ ram.1 ram.2 readyR codeR zero ref selected obs i readyS process.1 process.2
      codeS az allow project rfl (by simp [repZeroEffect]) (by simp [repZeroEffect])
  exact ⟨t, u, step, run, cpu, fl, rt, ru, rep, same.symm.trans rep, .of_eq ext, held⟩

/-- Number of bytes read from RSI in one nonempty iteration. STOS reads a register. -/
def RepeatOp.sourceWidth : RepeatOp → Nat
  | .movsb => 1
  | .movsq => 8
  | _ => 0

/-- The complete evaluated effects agree for a nonempty iteration. Only MOVS
needs a source-memory observation. Both the copied bytes and updated pointers
come from the concrete pre-iteration states. -/
theorem RepeatOp.iter_effect_eq (op : RepeatOp) (p : BitVec 64) {watch r s}
    (obs : Ascon.AtCPU watch r s) (i : StepInputs)
    (source : ∀ j < op.sourceWidth, watch (rsi.read r + BitVec.ofNat 64 j)) :
    op.effect p r = op.effect p (attemptState s i.bits) := by
  let a := attemptState s i.bits
  have regs : r.GPR = a.GPR := obs.regs
  have reg {n : Nat} (v : BitVec 5) : (Operand.reg v : Operand n).read r = (Operand.reg v : Operand n).read a := by
    simp only [Operand.read, regs]
  have cx : rcx.read r = rcx.read a := reg 1
  have di : rdi.read r = rdi.read a := reg 7
  have si : rsi.read r = rsi.read a := reg 6
  change op.effect p r = op.effect p a
  cases op with
  | stosb | stosq =>
    simp only [RepeatOp.effect, repStosIterEffect, cx, di, reg]
  | movsb =>
    have load : (Operand.mem (rsi.read r) : Operand 8).read r = (Operand.mem (rsi.read a) : Operand 8).read a := by
      change memLoad r.external (rsi.read r) 8 = memLoad s.external (rsi.read a) 8
      rw [← si]
      exact obs.bytes.load _ 8 source
    rw [si] at load
    simp only [RepeatOp.effect, repMovsIterEffect, cx, di, si, load]
  | movsq =>
    have load : (Operand.mem (rsi.read r) : Operand 64).read r = (Operand.mem (rsi.read a) : Operand 64).read a := by
      change memLoad r.external (rsi.read r) 64 = memLoad s.external (rsi.read a) 64
      rw [← si]
      exact obs.bytes.load _ 64 source
    rw [si] at load
    simp only [RepeatOp.effect, repMovsIterEffect, cx, di, si, load]

theorem RepeatOp.writes_full (op : RepeatOp) (p : BitVec 64) {σ : Type} [PhysicalMemory σ] (s : X86.State σ) :
    ∀ w ∈ (op.effect p s).writes, w.Full := by
  cases op <;> simp [RepeatOp.effect, repStosIterEffect, repMovsIterEffect, Write.Full, Operand.Full]

/-- The live first-try permission guard for the particular Linux REP input. -/
def RepeatOp.kernelPre (op : RepeatOp) (p : BitVec 64) (s : KernelState) (i : StepInputs) : Prop :=
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  op.pre p (attemptState s i.bits)

/-- One nonempty iteration of the six released instructions: both machines use
the actual decrement of RCX, copy the same value, and perform the same writes. -/
theorem RepeatOp.iter_step [bare : Bindings] (op : RepeatOp) {r : RamState} {s : KernelState}
    {tid watch live} (p : BitVec 64) (stride : Prelude.UnitStringStride bare)
    (readyR : ReadyMidRep r) (codeR : CodeIn (codeRange p op.bytes) r) (guardR : op.pre p r)
    (ref : KernelData.UserExecution s.external tid) (selected : s.external.userExecution? tid = some ref)
    (obs : Ascon.AtCPU watch r s) (flags : SameFlags live r s) (i : StepInputs)
    (readyS : ReadyMidRepAt i.tsc i.pageFaultPresent s) (codeS : CodeIn (codeRange p op.bytes) s)
    (guardS : op.kernelPre p s i)
    (allowed : LinuxUser.Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    (source : ∀ j < op.sourceWidth, watch (rsi.read r + BitVec.ofNat 64 j))
    (separate : ∀ wr ∈ (op.effect p r).writes, ∀ a, wr.component.Covers a →
      NoWriteAlias watch (LinuxUserProofs.Memory.space s.external) a) :
    ∃ t u, Machine.step r = some (.next t) ∧ Ordinary tid s i u ∧
      Ascon.AtCPU watch t u ∧ SameFlags live t u ∧ ReadyMidRep t ∧ ReadyMidRepAt 0 false u ∧
      t.Repeat_String_Operation = repIterFlag r ∧ t.Repeat_String_Operation = u.Repeat_String_Operation ∧
      (op.effect p (attemptState s i.bits)).Holds (clearRep s) (clearRep u) ∧
      u.external = (applyWrites s (op.effect p (attemptState s i.bits)).writes).external := by
  have ram := op.iter_rules (σ := Ram) p stride
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stringModel i.tsc i.pageFaultPresent
  have process := op.iter_rules (σ := KernelData) p (unitStringStride i.tsc)
  have eq := op.iter_effect_eq p obs i source
  have project : ProjectedEffects live (clearRep r) (clearRep s)
      (op.effect p r) (op.effect p (attemptState s i.bits)) := by
    refine ⟨congrArg Effect.rip eq, congrArg Effect.writes eq, ?_⟩
    intro f used
    cases op <;> exact ⟨_, rfl, congrArg some (flags f used).symm⟩
  have repeatEq : repIterFlag r = repIterFlag (attemptState s i.bits) := by
    have eqGpr : r.GPR = s.GPR := obs.regs
    change (!(r.GPR[gprIndex 1] - 1 == 0#64)) = (!(s.GPR[gprIndex 1] - 1 == 0#64))
    rw [eqGpr]
  obtain ⟨t, u, step, run, cpu, fl, rt, ru, rep, same, _, holds, _, ext⟩ :=
    @paired_rep_iteration bare _ _ _ _ _ _ _ _ _ _ _ _ ram.1 ram.2 readyR codeR guardR ref selected obs
      i readyS process.1 process.2 codeS guardS allowed project repeatEq (op.writes_full p r) separate
  exact ⟨t, u, step, run, cpu, fl, rt, ru, rep, same, holds, ext⟩

/-- Bytes stored at RDI in one nonempty iteration. -/
def RepeatOp.storeWidth : RepeatOp → Nat
  | .stosb | .movsb => 1
  | .stosq | .movsq => 8

/-- A nonempty REP iteration has exactly one addressed memory component, at the
pre-iteration RDI. The other writes advance its pointers and counter. -/
theorem RepeatOp.iter_frame (op : RepeatOp) (p : BitVec 64) {s u : KernelState} (i : StepInputs)
    (inside : Nat → Prop)
    (holds : (op.effect p (attemptState s i.bits)).Holds (clearRep s) (clearRep u))
    (ext : u.external = (applyWrites s (op.effect p (attemptState s i.bits)).writes).external)
    (bound : ∀ j < op.storeWidth, inside (rdi.read s + BitVec.ofNat 64 j).toNat)
    (apart : ∀ j < op.storeWidth, NoWriteAlias (fun _ => True) (LinuxUserProofs.Memory.space s.external)
      (rdi.read s + BitVec.ofNat 64 j)) :
    FootprintFrame (op.effect p (attemptState s i.bits)).writes inside s u := by
  let e := op.effect p (attemptState s i.bits)
  have onlyMem : e.components.filter Component.isMem = [.mem (rdi.read s) op.storeWidth] := by
    cases op <;> simp [e, RepeatOp.effect, RepeatOp.storeWidth, repStosIterEffect, repMovsIterEffect, Effect.components, Write.component, Operand.component] <;> rfl
  have bytes {co : Component} (member : co ∈ e.components) {addr : BitVec 64} (hit : co.Covers addr) :
      ∃ j < op.storeWidth, addr = rdi.read s + BitVec.ofNat 64 j := by
    have mem : co.isMem = true := by cases co <;> first | rfl | exact hit.elim
    have filtered := List.mem_filter.mpr ⟨member, mem⟩
    rw [onlyMem] at filtered
    obtain rfl := List.mem_singleton.mp filtered
    exact hit
  have frame : FootprintFrame e.writes inside (clearRep s) (clearRep u) := by
    apply FootprintFrame.of_effect holds (ext.trans (applyWrites_external_congr
      (show s.external = (clearRep s).external from rfl) e.writes))
    · intro co member addr hit
      obtain ⟨j,hj,rfl⟩ := bytes member hit
      exact bound j hj
    · intro addr _ co member a hit
      obtain ⟨j,hj,rfl⟩ := bytes member hit
      exact fun x _ => apart j hj x trivial
  exact ⟨frame.tables, ext, frame.addresses, frame.bytes⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm

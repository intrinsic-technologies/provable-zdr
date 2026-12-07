import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad

namespace ProvableZdr.Gate.CryptoBridge
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

/-- Integer arithmetic with a memory source and a full register destination.
ADC and SBB read the preceding CF, and all four instructions define every
status flag, including AF. -/
inductive ArithmeticLoad where
  | add | adc | sub | sbb

namespace ArithmeticLoad

def carryIn (op : ArithmeticLoad) (f : StatusFlags) : Bool :=
  match op with | .adc | .sbb => f.CF | _ => false

def usesCarry : ArithmeticLoad → Bool
  | .adc | .sbb => true
  | _ => false

def result (op : ArithmeticLoad) (carry : Bool) (a b : BitVec 64) : BitVec 64 × StatusFlags :=
  match op with
  | .add => (a+b,(addSpec a b).2)
  | .adc => (a+b+BitVec.ofNat 64 carry.toNat,(adcSpec carry a b).2)
  | .sub => (a-b,(subSpec a b).2)
  | .sbb => (a-(b+BitVec.ofNat 64 carry.toNat),(sbbSpec carry a b).2)

def effect {σ} [PhysicalMemory σ] (op : ArithmeticLoad) (x : ScalarLoad) (s : X86.State σ) : Effect :=
  let res := op.result (op.carryIn (StatusFlags.ofRFLAGS s.RFLAGS))
    ((Operand.reg x.dst : Operand 64).read s) (memLoad s.external (x.addr s) 64)
  { rip := x.pc + BitVec.ofNat 64 x.length, writes := [⟨(Operand.reg x.dst : Operand 64),res.1⟩],
    flags := some (.ofStatusFlags res.2) }

structure Registered {text} (table : BodyTable text) (x : ScalarLoad) (op : ArithmeticLoad) : Prop where
  width : x.bits = 64
  row : ∃ row, table.lookup x.pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
    row.ramGuard = DataLoadPre x.pc x.addr 8 ∧ row.guard = ForAllInputs (DataLoadPre x.pc x.addr 8) ∧
    row.ramEffect = op.effect x ∧ row.effect = op.effect x ∧ refusalFree row.bytes = true ∧
    0 < row.bytes.length ∧ row.bytes.length ≤ 15

theorem register {text} {table : BodyTable text} {x op} {row} (lookup : table.lookup x.pc.toNat = some row)
    (guards : (row.ramGuard, row.guard) = (DataLoadPre x.pc x.addr 8, ForAllInputs (DataLoadPre x.pc x.addr 8)))
    (effects : (row.ramEffect, row.effect) = ((op : ArithmeticLoad).effect x, op.effect x))
    (encoding : ScalarStore.ordinaryTag row && refusalFree row.bytes && decide (x.bits = 64 ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    Registered table x op := by
  simp only [Prod.mk.injEq] at guards effects
  simp only [Bool.and_eq_true,decide_eq_true_eq] at encoding
  refine ⟨encoding.2.1,row,lookup,?_,guards.1,guards.2,effects.1,effects.2,encoding.1.2,encoding.2.2⟩
  have tag := encoding.1.1
  unfold ScalarStore.ordinaryTag at tag
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs,re,ks,ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at tag

private theorem same {op : ArithmeticLoad} {x : ScalarLoad} {watch r k live}
    (cpu : Ascon.AtCPU watch r k) (flags : SameFlags live r k) (need : op.usesCarry = true → live .CF)
    (i : StepInputs) (watched : ∀ j < 8, watch (x.addr r + BitVec.ofNat 64 j)) :
    op.effect x r = op.effect x (attemptState k i.bits) := by
  have regs := ScalarStore.source_eq (bits := 64) (.reg x.dst) (s := attemptState k i.bits) cpu.regs
  have carry : op.carryIn (StatusFlags.ofRFLAGS r.RFLAGS) = op.carryIn (StatusFlags.ofRFLAGS (attemptState k i.bits).RFLAGS) := by
    cases op <;> first | rfl | exact flags .CF (need rfl)
  have mem := cpu.bytes.load (x.addr r) 64 watched
  simp only [ScalarStore.source] at regs
  simp only [effect,← x.addr_eq (s := attemptState k i.bits) cpu.regs,regs,carry,mem]

/-- Pair an arithmetic load on the whole-RAM, restricted-RAM and PID 1
backends using the reached word, including the incoming carry when required. -/
theorem step {h e ret state initial f g n m tick live next} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    {x op} (reg : Registered (keyBodyTable w key) x op) (need : op.usesCarry = true → live .CF)
    (base : RegisterEffect.AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick x.pc live)
    (operand : ∀ {r p k}, KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k →
      MemReadable r (x.addr r) 8 ∧ ∀ j < 8, v.watch (x.addr r + BitVec.ofNat 64 j)) :
    RegisterEffect.AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+1) (x.pc + BitVec.ofNat 64 x.length) next := by
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨row,found,rules,rg,kg,raw,process,free,len⟩ := reg.row
  obtain ⟨readable,watched⟩ := operand here
  have ready := base.paired.2 here
  have ip : k.RIP = x.pc := cur.fullCPU.rip.symm.trans (base.rip here)
  have addr : x.addr p = x.addr r := x.addr_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have addrK : x.addr (attemptState k i.bits) = x.addr r := x.addr_eq cur.fullCPU.regs.symm
  have sub := (here.rawPermissions fp _ _).1.mp readable
  have low : (x.addr r).toNat + 8 ≤ 2^47 := Nat.le_trans readable.low (by decide)
  have access := AesGcm.read_of_watch cur.fullCPU.bytes _ _ low watched
  have guard : row.guard (attemptState k i.bits) := by
    rw [kg]
    intro t pf
    letI := Platform.Profile.bindings t
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel t pf
    letI := dataModel t pf
    exact ⟨ip,addrK ▸ low,addrK ▸ access⟩
  have flags (a : RamState) : (RegisterEffect.FlagResult.write (fun _ => True)).checked (row.ramEffect a) := by
    rw [raw]
    refine ⟨_,rfl,?_⟩
    intro f _
    cases f <;> rfl
  have full := RegisterEffect.writesOfRegisters (e := row.ramEffect r) (by rw [raw]; rfl)
  have agree {a : RamState} (cpu : Ascon.AtCPU v.watch a k) (input : SameFlags live a k)
      (watch : ∀ j < 8, v.watch (x.addr a + BitVec.ofNat 64 j)) : row.ramEffect a = row.effect (attemptState k i.bits) := by
    rw [raw,process]
    exact same cpu input need i watch
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ found)
    rules free len ready.ram ready.shadow ready.kernel i (rg ▸ ⟨base.rip here,readable.low,readable.mem⟩)
    (rg ▸ ⟨cur.smallCPU.rip.trans ip,addr ▸ sub.low,addr ▸ sub.mem⟩) guard
    (RegisterEffect.project ready.flags i (agree cur.fullCPU ready.flags watched) (flags r) (fun _ _ => trivial))
    (RegisterEffect.project ready.shadowFlags i (agree cur.smallCPU ready.shadowFlags (addr ▸ watched)) (flags p) (fun _ _ => trivial))
    (fun wr mem => (full wr mem).1) (fun wr mem a hit => ((full wr mem).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,left.ramHeld.rip.trans (by rw [raw]; rfl)⟩

end ArithmeticLoad
end ProvableZdr.Gate.CryptoBridge

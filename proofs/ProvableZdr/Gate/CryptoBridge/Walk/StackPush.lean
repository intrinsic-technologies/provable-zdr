import ProvableZdr.Gate.CryptoBridge.Walk.Ordinary
import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreStep

namespace ProvableZdr.Gate.CryptoBridge.StackPush
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Proof.Crypto Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A rel32 CALL pushes its continuation. A PUSH pushes its source register.
Both write one stack word and replace RSP with its address. -/
abbrev effect {σ} [PhysicalMemory σ] (target : BitVec 64) (value : StoreSource 64) : X86.State σ → Effect :=
  pushEffect (fun _ => target) (ScalarStore.source value)

structure Registered {text} (table : BodyTable text) (pc target : BitVec 64) (value : StoreSource 64) : Prop where
  row : ∃ row, table.lookup pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
    row.ramGuard = DataPushPre pc ∧ row.guard = ForAllInputs (DataPushPre pc) ∧
    row.ramEffect = effect target value ∧ row.effect = effect target value ∧
    refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15

theorem register {text} {table : BodyTable text} {pc target value} {row}
    (found : table.lookup pc.toNat = some row)
    (shape : (row.ramGuard, row.guard, row.ramEffect, row.effect) =
      (DataPushPre pc, ForAllInputs (DataPushPre pc), effect target value, effect target value))
    (encoding : ScalarStore.ordinaryTag row && refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    Registered table pc target value := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at encoding
  obtain ⟨⟨tag, free⟩, length⟩ := encoding
  simp only [Prod.mk.injEq] at shape
  obtain ⟨rg, kg, re, ke⟩ := shape
  refine ⟨row, found, ?_, rg, kg, re, ke, free, length⟩
  unfold ScalarStore.ordinaryTag at tag
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs, re, ks, ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at tag

theorem push_eq {a b} [PhysicalMemory a] [PhysicalMemory b] {r : X86.State a} {s : X86.State b}
    (regs : r.GPR = s.GPR) : pushAddr r = pushAddr s :=
  congrArg (fun x : BitVec 64 => x - 8) (show stackPtr r = stackPtr s from congrArg (fun g => g[gprIndex 4]) regs)

theorem projected {target value watch live} {r : RamState} {k : KernelState}
    (cpu : Ascon.AtCPU watch r k) (flags : SameFlags live r k) (i : StepInputs) :
    ProjectedEffects live r k (effect target value r)
      (effect target value (attemptState k i.bits)) := by
  have sp : pushAddr r = pushAddr (attemptState k i.bits) := push_eq cpu.regs
  have source := ScalarStore.source_eq (s := attemptState k i.bits) value cpu.regs
  exact ⟨rfl, by simp only [effect, pushEffect, sp, source], fun f h => ⟨_, congrArg some (flags f h), rfl⟩⟩

theorem actualWrites {target value} (r : RamState) {inside : Nat → Prop}
    (slot : ∀ a, (Component.mem (pushAddr r) 8).Covers a → inside a.toNat) :
    ∀ wr ∈ (effect target value r).writes, wr.Full ∧ ∀ a, wr.component.Covers a → inside a.toNat := by
  intro wr member
  simp only [effect, pushEffect, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨by trivial, fun _ covers => covers.elim⟩
  · exact ⟨show 64 % 8 = 0 from rfl, by simpa only [Write.component_mem, Nat.reduceDiv] using slot⟩

/-- The word pushed by either form of CALL or by PUSH is writable on the
first Linux attempt for every allowed input. -/
theorem writeGuard {r : RamState} {k : KernelState} {inside : Nat → Prop} {pc target value}
    (ip : k.RIP = pc) (write : DataWritable r (pushAddr r) 8)
    (resident : AesGcm.ResidentFootprint (LinuxUserProofs.Memory.space k.external) inside)
    (all : ∀ wr ∈ (effect target value r).writes, wr.Full ∧ ∀ a, wr.component.Covers a → inside a.toNat)
    (i : StepInputs) (kernelSP : pushAddr (attemptState k i.bits) = pushAddr r) :
    ForAllInputs (DataPushPre pc) (attemptState k i.bits) := by
  have user : (pushAddr r).toNat + 8 ≤ 2^47 := Nat.le_trans write.low (by decide)
  let word : Write := ⟨(Operand.mem (pushAddr r) : Operand 64), ScalarStore.source value r⟩
  have mem : word ∈ (effect target value r).writes := List.mem_cons_of_mem _ List.mem_cons_self
  have access := (resident.operand (fun wr hw => (all wr hw).2) mem (show word.component = .mem (pushAddr r) 8 from by simp only [word, Write.component_mem, Nat.reduceDiv]) user).1
  intro time pf
  letI := Platform.Profile.bindings time
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel time pf
  letI := dataModel time pf
  exact ⟨ip, kernelSP ▸ user, kernelSP ▸ access, trivial⟩

/-- Pair a measured interior push or rel32 CALL. All three effects retain the
actual register value or continuation, slot address, successor RIP and RSP. -/
theorem reached {h e ret state initial f g n m j r p k live pc target value} {w : Wrapper}
    (key : (operation w).2.image ≠ .aesGcm) {args : (operation w).1}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    (registered : Registered (keyBodyTable w key) pc target value) (ip : k.RIP = pc)
    (ready : KeyReady live r p k) (write : DataWritable r (pushAddr r) 8)
    (slot : ∀ a, (Component.mem (pushAddr r) 8).Covers a →
      w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a.toNat)
    (i : StepInputs) : ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ KeyReady live t q u ∧ (effect target value r).Holds r t ∧
      (effect target value p).Holds p q ∧ (effect target value (attemptState k i.bits)).Holds k u := by
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨row, found, rules, rg, kg, re, ke, free, len⟩ := registered.row
  have small := ((here.rawPermissions fp (pushAddr r) 8).2).mp write
  have sp : pushAddr p = pushAddr r := push_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have kernelSP : pushAddr (attemptState k i.bits) = pushAddr r := push_eq cur.fullCPU.regs.symm
  have all := actualWrites (target := target) (value := value) r slot
  have resident := (here.space src) ▸ keyResidentAtEntry w v rc ep call fp
  have kernel := writeGuard ip write resident all i kernelSP
  obtain ⟨t, q, u, owned, big, sub⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ found)
    rules free len ready.ram ready.shadow ready.kernel i (rg ▸ ⟨cur.fullCPU.rip.trans ip, write⟩)
    (rg ▸ ⟨cur.smallCPU.rip.trans ip, sp ▸ small⟩) (kg ▸ kernel)
    (re ▸ ke ▸ projected cur.fullCPU ready.flags i) (re ▸ ke ▸ projected cur.smallCPU ready.shadowFlags i)
    (re ▸ fun wr hw => (all wr hw).1) (re ▸ fun wr hw => (all wr hw).2)
  exact ⟨t,q,u,owned,⟨big.ramReady,sub.ramReady,big.kernelReady,big.flags,sub.flags⟩,
    re ▸ big.ramHeld, re ▸ sub.ramHeld, ke ▸ big.kernelHeld⟩

end ProvableZdr.Gate.CryptoBridge.StackPush

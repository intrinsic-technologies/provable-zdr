import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreStep
import ProvableZdr.Gate.CryptoBridge.Walk.Ordinary

namespace ProvableZdr.Gate.CryptoBridge
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Proof.Crypto Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A zero-extending integer memory load, including a full 64-bit MOV. -/
structure ScalarLoad where
  pc : BitVec 64
  length : Nat
  mode : AddrMode
  bits : Nat
  dst : BitVec 5

namespace ScalarLoad

def addr {σ} [PhysicalMemory σ] (x : ScalarLoad) (s : X86.State σ) :=
  x.mode.addr s (x.pc + BitVec.ofNat 64 x.length)

def effect {σ} [PhysicalMemory σ] (x : ScalarLoad) (s : X86.State σ) : Effect :=
  { rip := x.pc + BitVec.ofNat 64 x.length
    writes := [⟨(Operand.reg x.dst : Operand 64), (memLoad s.external (x.addr s) x.bits).setWidth 64⟩] }

structure Checked {text} (x : ScalarLoad) (row : LinkedRule text) : Prop where
  raw : row.ramGuard = DataLoadPre x.pc x.addr (x.bits/8)
  process : row.guard = ForAllInputs (DataLoadPre x.pc x.addr (x.bits/8))
  bareEffect : row.ramEffect = x.effect
  kernelEffect : row.effect = x.effect

structure Registered {text} (table : BodyTable text) (x : ScalarLoad) : Prop where
  row : ∃ row, table.lookup x.pc.toNat = some row ∧ x.Checked row ∧ BodyTable.OrdinaryRules row ∧
    refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15

theorem register {text} {table : BodyTable text} {x : ScalarLoad} {row}
    (found : table.lookup x.pc.toNat = some row) (checked : x.Checked row)
    (encoding : ScalarStore.ordinaryTag row && refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    Registered table x := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at encoding
  obtain ⟨⟨tag, safe⟩, len⟩ := encoding
  refine ⟨row, found, checked, ?_, safe, len⟩
  unfold ScalarStore.ordinaryTag at tag
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs, re, ks, ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at tag

theorem addr_eq {α β} [PhysicalMemory α] [PhysicalMemory β] (x : ScalarLoad)
    {r : X86.State α} {s : X86.State β} (regs : r.GPR = s.GPR) : x.addr r = x.addr s :=
  ScalarStore.addr_eq ⟨x.pc, x.length, x.mode, x.bits, .move (.imm 0)⟩ regs

private theorem project {text} {x : ScalarLoad} {row : LinkedRule text} (checked : x.Checked row)
    {watch live r k} (cpu : Ascon.AtCPU watch r k) (flags : SameFlags live r k) (i : StepInputs)
    (watched : ∀ j < x.bits/8, watch (x.addr r + BitVec.ofNat 64 j)) :
    ProjectedEffects live r k (row.ramEffect r) (row.effect (attemptState k i.bits)) := by
  rw [checked.bareEffect, checked.kernelEffect]
  have addr : x.addr (attemptState k i.bits) = x.addr r := x.addr_eq cpu.regs.symm
  refine ⟨rfl, ?_, fun f hf => ⟨_, congrArg some (flags f hf), rfl⟩⟩
  simp only [effect, addr, cpu.bytes.load (x.addr r) x.bits watched]

/-- Guard, access, ready state and evaluated register writes for a reached scalar load. -/
theorem reached {h e ret state initial f g n m j r p k} {w : Wrapper}
    (key : (operation w).2.image ≠ .aesGcm) {args : (operation w).1}
    (v : EntryView e.after initial) (reachedCall : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key)
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    {x : ScalarLoad} (registered : x.Registered (keyBodyTable w key)) (pos : k.RIP = x.pc)
    (readable : MemReadable r (x.addr r) (x.bits/8))
    (watched : ∀ j < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 j))
    {live : StatusFlag → Prop} (big : SameFlags live r k) (small : SameFlags live p k)
    (rr : ReadyToStep r) (pr : ReadyToStep p) (kr : ReadyToStepAt 0 false k) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ ReadyToStep t ∧ ReadyToStep q ∧ ReadyToStepAt 0 false u ∧
      SameFlags live t u ∧ SameFlags live q u ∧ (x.effect r).Holds r t := by
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨row, lookup, checked, rules, safe, len⟩ := registered.row
  have addr : x.addr p = x.addr r := x.addr_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have addrK : x.addr (attemptState k i.bits) = x.addr r := x.addr_eq cur.fullCPU.regs.symm
  have sub := (here.rawPermissions fp _ _).1.mp readable
  have low : (x.addr r).toNat + x.bits/8 ≤ 2^47 := Nat.le_trans readable.low (by decide)
  have access := AesGcm.read_of_watch cur.fullCPU.bytes _ _ low watched
  have kp : row.guard (attemptState k i.bits) := by
    rw [checked.process]
    intro t pf
    letI := Platform.Profile.bindings t
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel t pf
    letI := dataModel t pf
    exact ⟨pos, addrK ▸ low, addrK ▸ access⟩
  have full : ∀ wr ∈ (row.ramEffect r).writes, wr.Full := by
    rw [checked.bareEffect]
    intro wr mem
    simp only [effect, List.mem_singleton] at mem
    subst wr
    trivial
  obtain ⟨t, q, u, owned, left, right⟩ := here.ordinaryRow key v reachedCall ep call machine valid fp src
    (pos ▸ lookup) rules safe len rr pr kr i (checked.raw ▸ ⟨cur.fullCPU.rip.trans pos, readable.low, readable.mem⟩)
    (checked.raw ▸ ⟨cur.smallCPU.rip.trans pos, addr ▸ sub.low, addr ▸ sub.mem⟩) kp (project checked cur.fullCPU big i watched)
    (project checked cur.smallCPU small i (addr ▸ watched)) full (by
      rw [checked.bareEffect]
      intro wr mem a hit
      simp only [effect, List.mem_singleton] at mem
      subst wr
      exact hit.elim)
  exact ⟨t, q, u, owned, left.ramReady, right.ramReady, left.kernelReady, left.flags, right.flags,
    checked.bareEffect ▸ left.ramHeld⟩

end ScalarLoad
end ProvableZdr.Gate.CryptoBridge

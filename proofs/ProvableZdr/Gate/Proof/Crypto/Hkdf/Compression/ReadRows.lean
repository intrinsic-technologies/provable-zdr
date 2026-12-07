import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.RegisterRows
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate
attribute [local instance] bodyBindings

inductive ReadOp where | mov | add32 | xor32

def ReadOp.apply (op : ReadOp) {bits} (old : BitVec 32) (word : BitVec bits) : BitVec 64 :=
  match op with
  | .mov => word.setWidth 64
  | .add32 => (old + word.setWidth 32).setWidth 64
  | .xor32 => (old ^^^ word.setWidth 32).setWidth 64

private def readWrites {σ} [PhysicalMemory σ] (op : ReadOp) (x : ScalarLoad) (s : X86.State σ) : List Write :=
  [⟨(Operand.reg x.dst : Operand 64),op.apply (s.GPR[gprIndex x.dst].setWidth 32) (memLoad s.external (x.addr s) x.bits)⟩]

/-- The SHA body uses one watched memory operand for MOV, ADD and XOR.
All three assign a full GPR and have no memory destinations. -/
structure ReadRow {text} (table : BodyTable text) (x : ScalarLoad) (op : ReadOp) : Prop where
  row : ∃ row, table.lookup x.pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
    row.ramGuard = DataLoadPre x.pc x.addr (x.bits/8) ∧ row.guard = ForAllInputs (DataLoadPre x.pc x.addr (x.bits/8)) ∧
    (∀ r, ((row.ramEffect r).rip,(row.ramEffect r).writes) = (x.pc + BitVec.ofNat 64 x.length,readWrites op x r)) ∧
    (∀ k, ((row.effect k).rip,(row.effect k).writes) = (x.pc + BitVec.ofNat 64 x.length,readWrites op x k)) ∧
    refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15

theorem ReadRow.register {text} {table : BodyTable text} {x op row} (found : table.lookup x.pc.toNat = some row)
    (guards : (row.ramGuard,row.guard) = (DataLoadPre x.pc x.addr (x.bits/8), ForAllInputs (DataLoadPre x.pc x.addr (x.bits/8))))
    (ram : ∀ r, ((row.ramEffect r).rip,(row.ramEffect r).writes) = (x.pc + BitVec.ofNat 64 x.length,readWrites op x r))
    (kernel : ∀ k, ((row.effect k).rip,(row.effect k).writes) = (x.pc + BitVec.ofNat 64 x.length,readWrites op x k))
    (tag : ScalarStore.ordinaryTag row && refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    ReadRow table x op := by
  simp only [Prod.mk.injEq] at guards
  simp only [Bool.and_eq_true,decide_eq_true_eq] at tag
  obtain ⟨⟨ordinary,safe⟩,size⟩ := tag
  refine ⟨row,found,?_,guards.1,guards.2,ram,kernel,safe,size⟩
  unfold ScalarStore.ordinaryTag at ordinary
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs,re,ks,ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at ordinary

macro "check_sha_read" : tactic => `(tactic| exact ReadRow.register rfl rfl (fun _ => rfl) (fun _ => rfl) rfl)

/-- The selected, restricted and process machines can read the same watched
operand, including after arbitrary peer events. -/
theorem operandGuards {e : Edge} {initial f g n m j r p k w inside}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) inside (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    (x : ScalarLoad) (ip : k.RIP = x.pc) (read : MemReadable r (x.addr r) (x.bits/8))
    (watched : ∀ j < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 j)) (i : StepInputs) :
    DataLoadPre x.pc x.addr (x.bits/8) r ∧ DataLoadPre x.pc x.addr (x.bits/8) p ∧
    ForAllInputs (DataLoadPre x.pc x.addr (x.bits/8)) (attemptState k i.bits) ∧
    ∀ j < x.bits/8, v.watch (x.addr p + BitVec.ofNat 64 j) := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have addrP : x.addr p = x.addr r := x.addr_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have addrK : x.addr (attemptState k i.bits) = x.addr r := x.addr_eq cur.fullCPU.regs.symm
  have sub := (here.rawPermissions fp _ _).1.mp read
  have low : (x.addr r).toNat + x.bits/8 ≤ 2^47 := Nat.le_trans read.low (by decide)
  have access := AesGcm.read_of_watch cur.fullCPU.bytes _ _ low watched
  have kernel : ForAllInputs (DataLoadPre x.pc x.addr (x.bits/8)) (attemptState k i.bits) := by
    intro t pf
    letI := Platform.Profile.bindings t
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel t pf
    letI := dataModel t pf
    exact ⟨ip,addrK ▸ low,addrK ▸ access⟩
  exact ⟨⟨cur.fullCPU.rip.trans ip,read.low,read.mem⟩,
    ⟨cur.smallCPU.rip.trans ip,addrP ▸ sub.low,addrP ▸ sub.mem⟩,kernel,addrP ▸ watched⟩

theorem ReadRow.reached {w h e ret state initial f g n m j r p k x op args}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after j r p k) (reg : ReadRow (keyBodyTable w key) x op) (ip : k.RIP = x.pc)
    (read : MemReadable r (x.addr r) (x.bits/8)) (watched : ∀ j < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 j))
    (ready : KeyReady deadFlags r p k) (i : StepInputs) : ∃ t q u,
    KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ KeyReady deadFlags t q u := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨row,found,rules,rg,kg,raw,proc,safe,len⟩ := reg.row
  have project {a} (cpu : Ascon.AtCPU v.watch a k) (watch : ∀ j < x.bits/8, v.watch (x.addr a + BitVec.ofNat 64 j)) :
      ProjectedEffects deadFlags a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    have addr : x.addr (attemptState k i.bits) = x.addr a := x.addr_eq cpu.regs.symm
    have regs : a.GPR = (attemptState k i.bits).GPR := cpu.regs
    obtain ⟨ripR,wrR⟩ := Prod.mk.inj (raw a)
    obtain ⟨ripK,wrK⟩ := Prod.mk.inj (proc (attemptState k i.bits))
    refine ⟨ripR.trans ripK.symm,wrR.trans (Eq.trans ?_ wrK.symm),fun _ h => h.elim⟩
    simp only [readWrites,addr,regs,cpu.bytes.load (x.addr a) x.bits watch]
  obtain ⟨fullPre,smallPre,kernel,shadowWatch⟩ := operandGuards key v fp src here x ip read watched i
  have writes : (row.ramEffect r).writes = readWrites op x r := congrArg Prod.snd (raw r)
  have full (wr) (inside : wr ∈ (row.ramEffect r).writes) : wr.Full ∧ ∀ a, ¬ wr.component.Covers a := by
    rw [writes] at inside
    cases List.mem_singleton.mp inside
    exact ⟨by trivial,fun _ h => h.elim⟩
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v dep ep call machine valid fp src (ip ▸ found)
    rules safe len ready.ram ready.shadow ready.kernel i (rg ▸ fullPre) (rg ▸ smallPre) (kg ▸ kernel)
    (project cur.fullCPU watched) (project cur.smallCPU shadowWatch)
    (fun wr mem => (full wr mem).1) (fun wr mem a hit => ((full wr mem).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression

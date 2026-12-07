import ProvableZdr.Gate.Proof.Sub.Pid1Table.StateTransport

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census
open Pid1Entries.State

/-- A list of concrete byte stores cannot introduce a value absent from all of its stores. -/
private theorem backing_store_values (sp : AddressSpace) (xs : List (Nat × UInt8))
    (back : BackingStore) {page off value} (bound : off < BackingStore.pageSize)
    (miss : ∀ x ∈ xs, x.2 ≠ value) (old : back.read page off ≠ value) :
    (Cleanup.applyByteStores sp back xs).read page off ≠ value := by
  induction xs generalizing back with
  | nil => exact old
  | cons x xs ih =>
    change (Cleanup.applyByteStores sp (LinuxUserProofs.Memory.writeByte sp back x.1 x.2) xs).read page off ≠ value
    apply ih _ (fun y mem => miss y (List.mem_cons_of_mem _ mem))
    have ne := miss x List.mem_cons_self
    unfold LinuxUserProofs.Memory.writeByte LinuxUserProofs.Memory.location AddressSpace.resolve
    cases found : sp.mappingAt? x.1 with
    | none => simpa [found] using old
    | some m =>
      cases slot : m.backing with
      | none => simpa [found,slot] using old
      | some p =>
        simp only [slot,Option.map_some,Option.bind]
        rw [LinuxUserProofs.Memory.read_write _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) bound]
        split <;> assumption

private theorem state_store_values {h s u} (m : Control.MachineControl h s) (on : Control.selected s)
    {xs : List (Nat × UInt8)} (miss : xs.all (fun x => x.2 != 2) = true)
    (ext : u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing xs})
    (old : Control.gateByte s stateAddr ≠ some 2) : Control.gateByte u stateAddr ≠ some 2 := by
  obtain ⟨ref,_,sid⟩ := m.user on
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_,_,_,sp,_,vm,_⟩ := m.images.source
  have chosen : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,on.1,task,sid,vm]
  rw [chosen] at ext
  unfold Control.gateByte at old ⊢
  rw [ext]
  simp only [KernelData.task?] at task old ⊢
  simp only [KernelData.space?] at vm old ⊢
  simp only [task,bind,Option.bind,sid,vm] at old ⊢
  change sp.readByte? _ .read stateAddr ≠ some 2 at old ⊢
  unfold AddressSpace.readByte? AddressSpace.resolve at old ⊢
  cases found : sp.mappingAt? stateAddr with
  | none => simp
  | some m =>
    cases slot : m.backing with
    | none => simp [slot]
    | some p =>
      simp only [found,slot,Option.map_some,bind,Option.bind] at old ⊢
      split at old
      · rename_i perm
        rw [ite_eq_left perm]
        intro hit
        exact backing_store_values sp xs _ (Nat.mod_lt _ (by decide))
          (fun x mem => bne_iff_ne.mp (List.all_eq_true.mp miss x mem))
          (fun eq => old (congrArg some eq)) (Option.some.inj hit)
      · rename_i perm
        rw [ite_eq_right perm]
        exact fun h => nomatch h

def NoStateTwo (pc : BitVec 64) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es → Control.gateByte s stateAddr ≠ some 2 → Control.gateByte u stateAddr ≠ some 2

def excludesTwo {n} (v : BitVec n) : Bool :=
  (List.range (n / 8)).all (fun j => UInt8.ofNat (v.toNat >>> (8*j)) != 2)

private theorem checked_bytes (e : X86Proofs.Effect) {n} (v : BitVec n)
    (checked : excludesTwo v = true) (shape : ∃ b, e.writes = [⟨.mem b,v⟩]) :
    (e.writes.flatMap writeBytes).all (fun x => x.2 != 2) = true := by
  obtain ⟨b,eq⟩ := shape
  simpa [eq,writeBytes,List.all_map,excludesTwo] using checked

theorem noTwo_fast (r : FastEffectSite) {n} (v : BitVec n) (checked : excludesTwo v = true)
    (shape : ∀ st, ∃ b, (r.effect st).writes = [⟨.mem b,v⟩]) : NoStateTwo r.pc := by
  intro h s w i u es inv _ on ip run
  exact state_store_values inv.endpoint.refined.machine on (checked_bytes _ v checked (shape _))
    (WriteCensus.fastStepExactBacking r inv.endpoint.refined.machine on ip run).2

theorem noTwo_gate (r : GateEffectSite) {n} (v : BitVec n) (checked : excludesTwo v = true)
    (shape : ∀ st, ∃ b, (r.effect st).writes = [⟨.mem b,v⟩]) : NoStateTwo r.pc := by
  intro h s w i u es inv _ on ip run
  exact state_store_values inv.endpoint.refined.machine on (checked_bytes _ v checked (shape _))
    (WriteCensus.gateStepExactBacking r inv.endpoint.refined.machine on ip run).2

/-- The final close path's byte store is addressed through the session base. -/
theorem model_state_three {h s w i u es g} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4032bb) (run : Engine.step P s (.run i) = .next u es)
    (next : Control.MachineControl g u) : Control.gateByte u stateAddr = some 3 := by
  have rb := Sub.Kept.Session.Src.rbx_at _ (Nat.le_refl _) inv src (ThreadContext.capture s)
    (Sub.Kept.here_capture on) ⟨⟨0x403111,0x4032bb,[]⟩,by decide +kernel,
      by change _ ≤ s.RIP.toNat; rw [pc]; decide,by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  have word : memLoad u.external (WriteCensus.gpr64 s 3 + 0x1030a0) 8 = 3 :=
    (F4011a0P08.row4032bb.step inv.endpoint.refined.machine on pc run).1.writes
  change WriteCensus.gpr64 s 3 = 0x44e040 at rb
  rw [rb] at word
  have row := (F4011a0P08.step4032bb inv on pc run).1
  exact Receive.weights_bss_word_byte next ⟨row.current.trans on.1,row.task ▸ on.2⟩
    0x5510e0 (3 : BitVec 8) word 0 (by decide) (by decide) (by decide)

end ProvableZdr.Gate.Proof.Sub.Pid1Table

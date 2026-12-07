import ProvableZdr.Gate.CryptoBridge.AesGcm.PartialMemory

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUserProofs Prelude

local instance keyWatchBindings : Bindings := Platform.Profile.bindings 0
open CryptoBridge.AesGcm

/-- The raw runner reads its identity page tables during translation. Retain those pages
alongside the caller's watch; only the latter is observed in the process. -/
def keepForRunner (watch : BitVec 64 → Prop) (a : BitVec 64) : Prop :=
  watch a ∨ (0x1000 ≤ a.toNat ∧ a.toNat < 0x3000)

noncomputable def runnerRAM {s r} (v : EntryView s r) : RamState :=
  watchedRAM r (keepForRunner v.watch)

theorem runnerRAM_read {s r im} {v : EntryView s r} (fp : Footprint v im)
    (a : BitVec 64) (low : a.toNat < 2^32) : (runnerRAM v).external[a]? = r.external[a]? := by
  by_cases keep : keepForRunner v.watch a
  · exact watchedRAM_read keep
  · have apart : a.toNat < 0x1000 ∨ 0x3000 ≤ a.toNat := by
      unfold keepForRunner at keep
      omega
    cases cell : r.external[a]? with
    | some b => exact False.elim (keep (.inl (fp.ram a low apart (by simp [cell]))))
    | none =>
      cases left : (runnerRAM v).external[a]? with
      | none => rfl
      | some b => exact False.elim (keep (watchedRAM_present
          (r := r) (Option.isSome_iff_exists.mpr ⟨b, left⟩)))

theorem runnerRAM_operand {s r} {v : EntryView s r} {a : BitVec 64}
    (cell : (runnerRAM v).external[a]?.isSome) (apart : a.toNat < 0x1000 ∨ 0x3000 ≤ a.toNat) :
    v.watch a := by
  obtain h | ⟨lo, hi⟩ := watchedRAM_present cell
  · exact h
  · omega

noncomputable def runnerView {s r} (v : EntryView s r) : EntryView s (runnerRAM v) :=
  { v with
    bytes := fun a h => by
      obtain ⟨lo, m, hm, perm, cell⟩ := v.bytes a h
      exact ⟨lo, m, hm, perm, (watchedRAM_read (watch := keepForRunner v.watch) (.inl h)).trans cell⟩ }

/-- The filtered machine still admits the actual bare stepper, including its two levels
of page-table lookup. All other readiness conditions concern the processor or CPU fields. -/
theorem runnerRAM_ready {s r} (v : EntryView s r) (ready : MachineReady r) :
    MachineReady (runnerRAM v) := by
  obtain ⟨decode, cpu, sse, mapping, run⟩ := ready
  have ctl : SameControls r (runnerRAM v) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨bit, report⟩ := decode.leadingZeroCount
  refine ⟨⟨decode.smrr, writeBackMemoryType_of_sameControls ctl decode.memoryType, decode.stringStride,
      ⟨bit, reportsCPUFeature_of_sameControls ctl report⟩⟩,
    ⟨cpu.cs, cpu.ss, cpu.ds, cpu.es, cpu.cpl, cpu.cr0, cpu.cr4, cpu.efer,
     cpu.maxPhysical, cpu.early, reportsCPUFeature_of_sameControls ctl cpu.lam, reportsCPUFeature_of_sameControls ctl cpu.lass, cpu.debug, cpu.aet⟩,
    ⟨reportsCPUFeature_of_sameControls ctl sse.feature, sse.cr0, sse.cr4⟩, ⟨mapping.cr3, ?_, ?_⟩,
    ⟨run.event, run.active, run.sti, run.movss, run.singleStep, run.taskSwitch,
     run.breakpoint, run.busLock, run.tf, run.rf, run.repeatClear, run.msr⟩⟩
  · intro i
    exact (watchedRAM_read (watch := keepForRunner v.watch) (.inr (by
      have := i.isLt
      simp only [BitVec.toNat_ofNat]
      omega))).trans (mapping.tables.1 i)
  · intro p i
    exact (watchedRAM_read (watch := keepForRunner v.watch) (.inr (by
      have := p.isLt
      have := i.isLt
      simp only [BitVec.toNat_ofNat]
      omega))).trans (mapping.tables.2 p i)

theorem runnerRAM_allocated {s r im reg} {v : EntryView s r} (fp : Footprint v im)
    (bound : MemoryRegion.Bounded reg) (alloc : reg.Allocated r.external) :
    reg.Allocated (runnerRAM v).external := by
  intro a member
  have ⟨_, hi⟩ := member
  change reg.start + reg.size < 2^32 at bound
  rw [runnerRAM_read fp a (by omega)]
  exact alloc a member

theorem runnerRAM_bytes {s r im reg bs} {v : EntryView s r} (fp : Footprint v im)
    (bound : MemoryRegion.Bounded reg) (val : reg.HasBytes r.external bs) :
    reg.HasBytes (runnerRAM v).external bs := by
  refine ⟨val.1, fun i => ?_⟩
  have size : bs.size = reg.size := val.1
  have := i.isLt
  change reg.start + reg.size < 2^32 at bound
  rw [runnerRAM_read fp _ (by simp only [BitVec.toNat_ofNat]; omega)]
  exact val.2 i

theorem runnerRAM_word {s r im reg value} {v : EntryView s r} (fp : Footprint v im)
    (bound : MemoryRegion.Bounded reg) (word : reg.Word64At r.external value) :
    reg.Word64At (runnerRAM v).external value := by
  have octets := _root_.AesGcm.CFG.Refine.bytes_of_word64At word
  refine ⟨word.1, X86Proofs.Bytes.loadBytes64 ?_⟩
  intro i hi
  have size : 8 = reg.size := word.1
  change reg.start + reg.size < 2^32 at bound
  rw [← BitVec.ofNat_add, runnerRAM_read fp _ (by simp only [BitVec.toNat_ofNat]; omega), BitVec.ofNat_add]
  exact octets i hi

theorem runnerRAM_stack {s r im n} {v : EntryView s r} (fp : Footprint v im)
    (stack : Stack.Valid r n) : Stack.Valid (runnerRAM v) n :=
  ⟨stack.1, runnerRAM_allocated fp stack.1 stack.2.1, stack.2.2⟩

end ProvableZdr.Gate.Proof.Crypto

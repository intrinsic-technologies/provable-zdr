import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Words
import ProvableZdr.Gate.Proof.ReceiveWeightsWord
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400400
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4005f0
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P0
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P08
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P09
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10

/-! # The thirteen descriptor-word clears

Each store writes all ones to one machine word. The write census gives its
footprint, even for the three pointer-based loops. Inside that footprint,
the measured store and the next source's mapping give the actual byte.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus

def descriptorClears : List (BitVec 64 × WriteKind) :=
  [(0x400487, (.regDisp 0 0x0 4)),
   (0x400699, (.regDisp 0 0x0 4)),
   (0x4006e8, (.const 0x5510dc 4)),
   (0x400b20, (.const 0x5510dc 4)),
   (0x400b2a, (.const 0x451080 8)),
   (0x400b35, (.const 0x451088 8)),
   (0x400b40, (.const 0x451090 8)),
   (0x40329e, (.regDisp 3 0x10309c 4)),
   (0x4033f6, (.regDisp 3 0x3044 4)),
   (0x4037ca, (.regDisp 3 0x3040 4)),
   (0x4037ee, (.regDisp 3 0x304c 4)),
   (0x403812, (.regDisp 3 0x3054 4)),
   (0x403a1a, (.regDisp 0 0x0 4))]

private theorem word_byte {h s} (m : Control.MachineControl h s) (on : Control.selected s)
    {base : BitVec 64} {n} {v : BitVec n} (word : memLoad s.external base n = v)
    (bytes : ∀ j < n / 8, storedByte v j = 255) {a : Nat} (lo : 0x408000 ≤ a) (hi : a < 0x554728)
    (inside : ∃ j < n / 8, a = (base + BitVec.ofNat 64 j).toNat) : Control.gateByte s a = some 255 := by
  obtain ⟨j,lt,rfl⟩ := inside
  obtain ⟨t,_,_⟩ := m.user on
  obtain ⟨b,got⟩ := Option.isSome_iff_exists.mp (m.images.gateBssReadable (Option.get_mem t.present) lo hi)
  have val := (privconst% ProvableZdr.Gate.Proof.ReceiveWeightsWord
    ProvableZdr.Gate.Proof.Receive.selected_byte) on got
  rw [← storedByte_memLoad s.external base j lt,word,bytes j lt] at val
  exact got.trans (congrArg some val.symm)

private theorem ones32 : ∀ j < 32 / 8, storedByte (0xffffffff : BitVec 32) j = 255 := by decide
private theorem ones64 : ∀ j < 64 / 8, storedByte (0xffffffffffffffff : BitVec 64) j = 255 := by decide

/-- The value of any BSS byte after one of the measured clears. -/
theorem descriptor_clear {h s w i u es k} (inv : Invariant installed h s w)
    (on : Control.selected s) (row : (s.RIP,k) ∈ descriptorClears)
    (step : Engine.step P s (.run i) = .next u es) {g} (after : Control.MachineControl g u)
    (active : Control.selected u) (a : Nat) (lo : 0x408000 ≤ a) (hi : a < 0x554728) :
    (k.MayWrite s a → Control.gateByte u a = some 255) ∧
      (¬ k.MayWrite s a → Control.gateByte u a = Control.gateByte s a) := by
  simp only [descriptorClears,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩ | ⟨pc,rfl⟩
  · have word : memLoad u.external (gpr64 s 0 + 0x0) 32 = 0xffffffff :=
      (F400400.row400487.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones32 lo hi,(W400400.write400487 inv on pc step).1 a⟩
  · have word : memLoad u.external (gpr64 s 0 + 0x0) 32 = 0xffffffff :=
      (F4005f0.row400699.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones32 lo hi,(W4005f0.write400699 inv on pc step).1 a⟩
  · have word : memLoad u.external (0x5510dc) 32 = 0xffffffff :=
      (F4005f0.row4006e8.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones32 lo hi,(W4005f0.write4006e8 inv on pc step).1 a⟩
  · have word : memLoad u.external (0x5510dc) 32 = 0xffffffff :=
      (F400980P0.row400b20.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones32 lo hi,(W400980P0.write400b20 inv on pc step).1 a⟩
  · have word : memLoad u.external (0x451080) 64 = 0xffffffffffffffff :=
      (F400980P0.row400b2a.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones64 lo hi,(W400980P0.write400b2a inv on pc step).1 a⟩
  · have word : memLoad u.external (0x451088) 64 = 0xffffffffffffffff :=
      (F400980P0.row400b35.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones64 lo hi,(W400980P0.write400b35 inv on pc step).1 a⟩
  · have word : memLoad u.external (0x451090) 64 = 0xffffffffffffffff :=
      (F400980P0.row400b40.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones64 lo hi,(W400980P0.write400b40 inv on pc step).1 a⟩
  · have word : memLoad u.external (gpr64 s 3 + 0x10309c) 32 = 0xffffffff :=
      (F4011a0P08.row40329e.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones32 lo hi,(W4011a0P08.write40329e inv on pc step).1 a⟩
  · have word : memLoad u.external (gpr64 s 3 + 0x3044) 32 = 0xffffffff :=
      (F4011a0P08.row4033f6.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones32 lo hi,(W4011a0P08.write4033f6 inv on pc step).1 a⟩
  · have word : memLoad u.external (gpr64 s 3 + 0x3040) 32 = 0xffffffff :=
      (F4011a0P09.row4037ca.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones32 lo hi,(W4011a0P09.write4037ca inv on pc step).1 a⟩
  · have word : memLoad u.external (gpr64 s 3 + 0x304c) 32 = 0xffffffff :=
      (F4011a0P09.row4037ee.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones32 lo hi,(W4011a0P09.write4037ee inv on pc step).1 a⟩
  · have word : memLoad u.external (gpr64 s 3 + 0x3054) 32 = 0xffffffff :=
      (F4011a0P09.row403812.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones32 lo hi,(W4011a0P09.write403812 inv on pc step).1 a⟩
  · have word : memLoad u.external (gpr64 s 0 + 0x0) 32 = 0xffffffff :=
      (F4011a0P10.row403a1a.step inv.endpoint.refined.machine on pc step).1.writes
    exact ⟨word_byte after active word ones32 lo hi,(W4011a0P10.write403a1a inv on pc step).1 a⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources

import ProvableZdr.Gate.Proof.Crypto.Memory
import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

inductive Literal where
  | markerPath | nsmPath | heartbeat

def Literal.offset : Literal → Nat
  | .markerPath => 0xf2 | .nsmPath => 0xfc | .heartbeat => 0x14e

def Literal.bytes : Literal → ByteArray
  | .markerPath => "/.zdr-eif".toUTF8.push 0
  | .nsmPath => "/dev/nsm".toUTF8.push 0
  | .heartbeat => octets [0xb7]

private theorem literal_bytes (label : Literal) :
    ∀ i : Fin label.bytes.toList.length,
      Qemu.image.byte (0x2a000 + (label.offset + i.val)) = label.bytes.toList[i] := by
  cases label <;> decide +kernel

/-- Read a boot literal from the loaded read-only ELF segment in PID 1's
actual address space at this endpoint. -/
theorem literal_at {h s task} (layout : Control.ImageLayout h s)
    (found : s.external.task? pid1 = some task) (label : Literal) :
    bytesAt s (0x407000 + label.offset) label.bytes := by
  let ro : Loader.LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩
  have member : ro ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨_,_,_,space,_,vm,_⟩ := layout.source
  have bound : label.offset + label.bytes.toList.length ≤ 0x318 := by cases label <;> decide +kernel
  have full := (Crypto.readPrefix_bytes (space := space) (backing := s.external.backing)
    label.bytes.toList (0x407000 + label.offset)).2 (by
      intro i
      have off : label.offset + i.val < ro.memsz := by change _ < 0x318; have := i.isLt; omega
      obtain ⟨_,_,_,get,_,_,_,_,read⟩ := layout.segment member off
      cases Option.some.inj (get.symm.trans vm)
      refine ⟨decide_eq_true (show 0x407000 + label.offset + i.val < 2^47-4096 by omega),?_⟩
      rw [Nat.add_assoc]
      exact (read (by decide) off).trans (congrArg some (literal_bytes label i)))
  have size : label.bytes.toList.length = label.bytes.size := by cases label <;> decide +kernel
  rw [size] at full
  simp only [bytesAt,memory,found,layout.taskSpace task found,vm,bind,Option.bind,full,size]
  cases label <;> decide +kernel

end ProvableZdr.Gate.Proof.Boot

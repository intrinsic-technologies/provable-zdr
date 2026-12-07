import ProvableZdr.Llama2c.ChatLoop.Prompt.RefillRequest
import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec.Llama2c Composition Pipe

/-- In the scalar musl refill, byte i of the reported prefix is the original
    queue byte even if the pipe also copied an unreported suffix. -/
theorem reportedByte {l s e as t q copied value} {r : PipeRequest l s e}
    (copy : ReadCopy r as t q copied value) (reading : r.writing = false)
    (buffers : r.buffers = [⟨0x4177e8,1024⟩])
    (inj : AllInjective t.external) (i : Nat) (hi : i < value.toNat) :
    ∃ b, (pipeBytes s l.ports.source)[i]? = some b ∧
      Memory.byte r.space t.external.backing (0x4177e8+i) = b := by
  let xs := (pipeBytes s l.ports.source).take copied
  let stores := bufferWrites 0x4177e8 xs
  have offered := copy.offered
  rw [buffers] at offered
  simp only [Pipe.peek,List.length_take,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at offered
  have source : pipeBytes s l.ports.source = q.buffers.flatMap (·.bytes) := by simp [pipeBytes,copy.queue]
  have report := copy.reported_le_copied
  have fits : xs.length ≤ 1024 := by simp only [xs,List.length_take]; omega
  have inside : i < xs.length := by simp only [xs,List.length_take,source]; omega
  have count : stores.length = xs.length := by simp [stores,bufferWrites]
  have bound : i < stores.length := count ▸ inside
  have address (j) (hj : j < stores.length) :
      stores[j] = (0x4177e8+j,xs[j]'(count ▸ hj)) := by simp [stores,bufferWrites,List.getElem_zipIdx]
  have order : sourceWrites r copied = stores.take i ++ (0x4177e8+i,xs[i]) :: stores.drop (i+1) := by
    have flat : sourceWrites r copied = stores := by
      simp [sourceWrites,buffers,scatterWrites,xs,stores,List.take_of_length_le fits]
    rw [flat,←address i bound,←List.drop_eq_getElem_cons bound,List.take_append_drop]
  obtain ⟨cell,loc⟩ := copy.located reading (0x4177e8+i,xs[i]) (by simp [order])
  refine ⟨xs[i],?_,?_⟩
  · rw [List.getElem?_eq_getElem (by simp only [xs,List.length_take] at inside; omega)]
    simp [xs,List.getElem_take]
  apply copy.lastByte _ _ _ _ order loc loc
  intro w mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  rw [List.getElem_drop,address _ _]
  have space : Memory.space t.external = r.space := by simp [Memory.space,copy.selected]
  rw [←space] at loc ⊢
  exact inj _ _ trivial trivial (by omega) cell loc
/-- The native callback can load each reported byte at its actual x86 address. -/
theorem reportedLoad {l s e as t q copied value} {r : PipeRequest l s e}
    (copy : ReadCopy r as t q copied value) (reading : r.writing = false)
    (buffers : r.buffers = [⟨0x4177e8,1024⟩])
    (inj : AllInjective t.external) (i : Nat) (hi : i < value.toNat) :
    ∃ b, (pipeBytes s l.ports.source)[i]? = some b ∧
      memLoad t.external (0x4177e8 + BitVec.ofNat 64 i) 8 = b.toBitVec := by
  obtain ⟨b, found, byte⟩ := reportedByte copy reading buffers inj i hi
  have offered := copy.offered
  rw [buffers] at offered
  simp only [Pipe.peek,List.length_take,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at offered
  have report := copy.reported_le_copied
  have small : i < 1024 := by omega
  have addr : ((0x4177e8 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x4177e8 + i := by
    change (4290536 + i % 18446744073709551616) % 18446744073709551616 = 4290536 + i
    omega
  have low : 0x4177e8 + i < Memory.userLimit := by
    have limit : 0x4177e8 + 1024 < Memory.userLimit := by decide
    omega
  have selected : Memory.space t.external = r.space := by simp [Memory.space,copy.selected]
  refine ⟨b,found,?_⟩
  have bound : ((0x4177e8 : BitVec 64) + BitVec.ofNat 64 i).toNat < Memory.userLimit := addr ▸ low
  simp only [memLoad]
  simpa [memLoad] using congrArg UInt8.toBitVec ((memByte_kernel _ _ bound).trans (by simpa only [selected,addr] using byte))

end ProvableZdr.Llama2c.ChatLoop.Prompt

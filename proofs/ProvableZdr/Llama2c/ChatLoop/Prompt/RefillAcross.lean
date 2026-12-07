import ProvableZdr.Llama2c.ChatLoop.Prompt.RefillBytes
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileFrame

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec.Llama2c Composition Pipe Musl.Stdio

/-- The scalar pipe transfer changes only the requested buffer. This is the
    memory precondition shared by the positive and errno __stdio_read paths. -/
theorem acrossScalarRead {l s e as t q copied value c prior tid} {r : PipeRequest l s e}
    (copy : ReadCopy r as t q copied value) (buffers : r.buffers = [⟨0x4177e8,1024⟩])
    (times : TimersExpired (ReadRequest.prepared c 0x4177e8) prior)
    (phase : PhaseChanged prior s.external tid) (current : s.external.current = some tid) :
    ReadFile.Across c 0x4177e8 t.external := by
  obtain ⟨selected,backing⟩ := phase.memory (phase.current.symm.trans current)
  have initialSpace := selected.trans times.memory.1
  have initialBacking := backing.trans times.memory.2.1
  have before : Memory.space s.external = Memory.space c.mem :=
    (congrArg (·.getD {}) initialSpace).trans (ReadRequest.frame c 0x4177e8).space
  have inputSpace : Memory.space s.external = r.space := by simp [Memory.space,r.selected]
  have outputSpace : Memory.space t.external = r.space := by simp [Memory.space,copy.selected]
  refine ⟨outputSpace.trans (inputSpace.symm.trans before),?_⟩
  intro p n low away
  apply Eq.trans _ (Musl.memLoad_of_memory initialSpace initialBacking p n)
  apply memLoad_congr
  intro i hi
  have addr := toNat_add_ofNat low hi
  have small : (p + BitVec.ofNat 64 i).toNat < Memory.userLimit := by omega
  rw [memByte_kernel _ _ small,memByte_kernel _ _ small,outputSpace,inputSpace]
  apply copy.outside
  intro w member cell target hit
  let xs := ((pipeBytes s l.ports.source).take copied).take 1024
  have stores : sourceWrites r copied = bufferWrites 0x4177e8 xs := by
    simp [sourceWrites,buffers,scatterWrites,xs]
  rw [stores] at member
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp member
  have bound : j < 1024 := by simp [bufferWrites,xs] at hj; omega
  have loc : ((0x4177e8 : Ptr) + BitVec.ofNat 64 j).toNat = 0x4177e8+j := by
    change (4290536 + j % 18446744073709551616) % 18446744073709551616 = 4290536+j
    omega
  have apart := away (0x4177e8,1024) (by simp [ReadFile.kernelWrites])
  rw [←inputSpace,before] at hit
  apply apart i hi j bound cell hit
  rw [←before,inputSpace,loc]
  simpa [bufferWrites,List.getElem_zipIdx] using target

end ProvableZdr.Llama2c.ChatLoop.Prompt

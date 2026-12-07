import ProvableZdr.Llama2c.Musl.Stdio.ReadFilePositive
import ProvableZdr.Llama2c.ChatLoop.Prompt.RefillBytes
import ProvableZdr.Llama2c.Musl.Stdio.ReadBuffered
import ProvableZdr.Llama2c.Musl.Stdio.ReadLineFrame

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec.Llama2c Composition Pipe Musl.Stdio

/-- A positive scalar refill gives one byte to __uflow. Its FILE retains the
    rest of the reported prefix, followed by the physically unconsumed queue. -/
theorem windowAfterReportedRead {l s e as t q copied value} {r : PipeRequest l s e}
    {out W} (copy : ReadCopy r as t q copied value) (reading : r.writing = false)
    (buffers : r.buffers = [⟨0x4177e8,1024⟩]) (inj : AllInjective t.external)
    (positive : 0 < value.toNat)
    (queue : pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop value.toNat)
    (frame : KeptBytes t.external out W)
    (pos : field out stdin 8 64 = 0x4177e9)
    (last : field out stdin 16 64 = 0x4177e8 + BitVec.ofNat 64 value.toNat)
    (read : Readable t.external (0x4177e8 : Ptr) 1024)
    (apart : ∀ i < value.toNat, 0 < i → ∀ w ∈ W,
      Apart t.external (0x4177e8 + BitVec.ofNat 64 i) 1 w.1 w.2) :
    PipeInputWindow l {t with external := out} ((pipeBytes s l.ports.source).drop 1) := by
  let xs := pipeBytes s l.ports.source
  let prefix_ := xs.take value.toNat
  have source : xs = q.buffers.flatMap (·.bytes) := by simp [xs,pipeBytes,copy.queue]
  have offered := copy.offered
  rw [buffers] at offered
  simp only [Pipe.peek,List.length_take,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at offered
  have report := copy.reported_le_copied
  have fits : value.toNat ≤ 1024 := by omega
  have size : prefix_.length = value.toNat := by
    simp only [prefix_,List.length_take,source]
    omega
  refine ⟨prefix_.drop 1,⟨?_,?_,?_⟩,?_⟩
  · rw [pos,last,List.length_drop,size]
    change (4290536 + value.toNat % 18446744073709551616) % 18446744073709551616 = 4290537 + (value.toNat - 1)
    omega
  · intro _
    rw [pos,List.length_drop,size]
    exact frame.readable (read.sub (by decide) (by change 4290537 + (value.toNat-1) ≤ 4290536+1024; omega))
  · intro i hi
    rw [List.length_drop,size] at hi
    have j : i+1 < value.toNat := by omega
    obtain ⟨b,found,loaded⟩ := reportedLoad copy reading buffers inj (i+1) j
    have ix : i+1 < prefix_.length := size ▸ j
    have atIndex : prefix_[i+1] = b := by
      have within : i+1 < xs.length := by rw [source]; omega
      rw [List.getElem?_eq_getElem (show i+1 < (pipeBytes s l.ports.source).length from within)] at found
      simpa only [prefix_,List.getElem_take,xs] using Option.some.inj found
    have element : (prefix_.drop 1)[i] = b := by simpa only [List.getElem_drop,Nat.add_comm 1 i] using atIndex
    rw [pos,element]
    have addr : (0x4177e9 : Ptr) + BitVec.ofNat 64 i = 0x4177e8 + BitVec.ofNat 64 (i+1) := by bv_omega
    rw [addr]
    apply Eq.trans (frame.load (n := 8) ?_ (apart (i+1) j (by omega)))
    · exact loaded
    · change (4290536 + (i+1) % 18446744073709551616) % 18446744073709551616 + 1 ≤ Memory.userLimit
      have limit : 4290536+1024 ≤ Memory.userLimit := by decide
      omega
  · obtain ⟨_,eq⟩ := frame.eq
    have same : pipeBytes {t with external := out} l.ports.source = pipeBytes t l.ports.source := by rw [eq]; rfl
    rw [same,queue]
    change prefix_.drop 1 ++ xs.drop value.toNat = xs.drop 1
    have split := congrArg (List.drop 1) (List.take_append_drop value.toNat xs)
    change (prefix_ ++ xs.drop value.toNat).drop 1 = xs.drop 1 at split
    simpa [List.drop_append,size,Nat.sub_eq_zero_of_le positive] using split

/-- The positive __stdio_read epilogue sets both cursors, consumes the first
    byte into its caller's slot, and preserves every remaining refill byte. -/
theorem windowAfterScalarReturn {l s e as t q copied value} {r : PipeRequest l s e}
    {c v o} (copy : ReadCopy r as t q copied value) (reading : r.writing = false)
    (buffers : r.buffers = [⟨0x4177e8,1024⟩]) (inj : AllInjective t.external)
    (positive : 0 < value.toNat)
    (queue : pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop value.toNat)
    (native : ReadFile.Positive c true ReadLine.buffer v t.external o)
    (count : word c.args 2 = 1) (file : word c.args 7 = Musl.Stdio.stdin)
    (sp : word v 4 = c.rsp-56) (reported : (word v 0).toNat = value.toNat)
    (read : Readable t.external ReadLine.buffer 1024)
    (apart : ∀ i < value.toNat, 0 < i → ∀ w ∈ ReadLine.userWrites c,
      Apart t.external (ReadLine.buffer + BitVec.ofNat 64 i) 1 w.1 w.2) :
    word o.values 0 = 1 ∧
      (∃ b, (pipeBytes s l.ports.source)[0]? = some b ∧ memLoad o.store (ReadReply.lastByte c) 8 = b.toBitVec) ∧
      PipeInputWindow l {t with external := o.store} ((pipeBytes s l.ports.source).drop 1) := by
  have more : ¬ (word v 0).toNat ≤ ReadRequest.directLength c := by
    simp only [ReadRequest.directLength,count,BitVec.sub_self,BitVec.toNat_zero,reported]; omega
  unfold ReadFile.Positive at native
  simp only [more,ite_false,count,BitVec.sub_self,BitVec.sub_zero] at native
  obtain ⟨rv,store,pos,last,dest⟩ := native
  have buf : ReadLine.buffer = (0x4177e8 : Ptr) := by decide
  obtain ⟨b,first,byte⟩ := reportedLoad copy reading buffers inj 0 positive
  refine ⟨rv,⟨b,first,dest.trans (by simpa [buf] using byte)⟩,?_⟩
  have frame := store ▸ ReadLine.filledFrame c v t.external (word v 0 + ReadLine.buffer) sp
  apply windowAfterReportedRead copy reading buffers inj positive queue frame
  · simpa [field,file,buf] using pos
  · have raw : word v 0 = BitVec.ofNat 64 value.toNat := by rw [←reported]; simp
    simpa [field,file,buf,raw,BitVec.add_comm] using last
  · exact read
  · exact apart

end ProvableZdr.Llama2c.ChatLoop.Prompt

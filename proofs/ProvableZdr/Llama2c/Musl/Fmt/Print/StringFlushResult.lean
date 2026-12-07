import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFlushInput

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

set_option maxRecDepth 4096

abbrev flushWrites (B D : BitVec 64) (L : Nat) : List Range :=
  [(B+344#64,56),(stringCookie B,16),(stringFile B,232),(D,L+1)]

structure SnFlushed (B D : BitVec 64) (bs : Bytes) (m m' : KernelData) : Prop where
  kept : KeptBytes m m' (flushWrites B D bs.length)
  data : chunk m' D bs.length=bs
  nul : memLoad m' (D+u64 bs.length) 8=0
  pos : field m' (stringFile B) 40 64=snBuffer B
  flags : memLoad m' (stringFile B) 32=memLoad m (stringFile B) 32

theorem flushResult {vf : Call} {mid : Output} {inner : Call} {B D k q} {bs : Bytes} {o : Output}
    (h : SnFile B D bs.length k q mid.store) (sum : k+q=bs.length)
    (child : Vfprintf.FlushAt vf mid inner) (stream : Vfprintf.stream vf=stringFile B)
    (link : Vfprintf.coreSlot vf=B+392#64)
    (bytes : snBytes D (stringFile B) mid.store=bs)
    (r : SnResult inner (B+344#64) (stringCookie B) (snBuffer B) (D+u64 k) q (2147483646-k) o) :
    SnFlushed B D bs mid.store o.store := by
  have low := h.frame.low
  have outLow := h.out.low
  have small := h.small
  have cnt : snCount inner=0 := by unfold snCount; rw [child.count]; rfl
  have fp := child.file.trans stream
  have pushed : KeptBytes mid.store inner.mem [(B+392#64,8)] := by
    rw [child.memory,link]; exact KeptBytes.store ..
  have kept := pushed.trans r.frame
  have dstN := offNat outLow k (by omega)
  have last : snLast inner (D+u64 k) q=D+u64 bs.length := by
    unfold snLast; rw [cnt,Nat.add_zero,←sum]; unfold u64; rw [BitVec.ofNat_add,BitVec.add_assoc]
  have endN := offNat outLow bs.length (Nat.lt_succ_self _)
  have allWrites : ∀ w∈ [(B+392#64,8)]++(snWrites inner (B+344#64) (stringCookie B) (D+u64 k) q++
      snResetWrites (word inner.args 7) (snLast inner (D+u64 k) q)),
      (B.toNat+344≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+400) ∨
      (B.toNat+832≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+848) ∨
      (B.toNat+888≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+912) ∨
      (D.toNat+k≤w.1.toNat ∧ w.1.toNat+w.2≤D.toNat+bs.length+1) := by
    intro w hw
    simp only [snWrites,snResetWrites,snCapacity,cnt,Nat.add_zero,fp,last,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> sn_arith low
  have wall : KeptBytes mid.store o.store (flushWrites B D bs.length) := by
    apply (KeptBytes.refl ..).absorb kept
    intro w hw
    rcases allWrites w hw with g|g|g|g
    · exact ⟨(B+344#64,56),by simp [flushWrites],by sn_arith low,by sn_arith low,by sn_arith low⟩
    · exact ⟨(stringCookie B,16),by simp [flushWrites],by sn_arith low,by sn_arith low,by sn_arith low⟩
    · exact ⟨(stringFile B,232),by simp [flushWrites],by sn_arith low,by sn_arith low,by sn_arith low⟩
    · exact ⟨(D,bs.length+1),by simp [flushWrites],by dsimp only; omega,by dsimp only; omega,outLow⟩
  have completed : chunk o.store D k=chunk mid.store D k := by
    apply chunkKept kept (by omega)
    intro w hw
    have inFrame (lo : B.toNat≤w.1.toNat) (hi : w.1.toNat+w.2≤B.toNat+1328) :
        Apart mid.store D k w.1 w.2 :=
      ((h.frame.apartIn h.apart lo hi).sub outLow (Nat.le_refl _) (by omega)).symm
    rcases allWrites w hw with g|g|g|g
    all_goals first | exact inFrame (by omega) (by omega) | exact h.out.apartNat (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  have pending : chunk inner.mem (snBuffer B) q=chunk mid.store (snBuffer B) q := by
    apply chunkKept pushed (by sn_arith low)
    intro w hw; obtain rfl := List.mem_singleton.mp hw; apply h.frame.apartNat <;> sn_arith low
  have moved := r.bytes
  simp only [snContent,cnt,Nat.add_zero,chunkZero,List.append_nil,pending] at moved
  refine ⟨wall,?_,last ▸ r.nul,fp ▸ r.pos,?_⟩
  · apply Eq.trans _ (h.bytes.symm.trans bytes)
    rw [←sum,chunkAppend,completed,moved]
  · apply frameLoad h.frame h.apart outLow kept (by sn_arith low) (by sn_arith low)
    intro w hw
    rcases allWrites w hw with g|g|g|g
    all_goals first | (left; constructor <;> (try constructor) <;> sn_arith low) | (right; constructor <;> omega)

theorem flushedString {m D bs} (rd : Readable m D (bs.length+1)) (nz : 0∉bs)
    (data : chunk m D bs.length=bs) (nul : memLoad m (D+u64 bs.length) 8=0) : ProvableZdr.Llama2c.CString m D bs := by
  refine ⟨nz,rd,?_⟩
  intro i hi
  by_cases lt : i<bs.length
  · rw [List.getElem_append_left lt]
    have eq : (chunk m D bs.length)[i]'(by rw [data]; exact lt)=bs[i] := by simp only [data]
    simpa only [chunk,WriteRequest.chunk,List.getElem_ofFn,BitVec.ofNat_toNat,BitVec.setWidth_eq] using congrArg UInt8.toBitVec eq
  · have end_ : i=bs.length := by simp only [List.length_append,List.length_cons,List.length_nil] at hi; omega
    subst i; simpa using nul

end ProvableZdr.Llama2c.Musl.Fmt.Print

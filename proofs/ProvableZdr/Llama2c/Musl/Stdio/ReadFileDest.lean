import ProvableZdr.Llama2c.Musl.Stdio.ReadFileStream

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86Proofs LinuxUser LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

private theorem directLast {a : Activation} (r : TimerReady a) :
    Apart a.caller.mem (word a.caller.args 6) (directLength a.caller) (ReadReply.lastByte a.caller) 1 := by
  let c := a.caller
  have low := a.source.left.writable.1
  have positive := r.input.positive
  apply a.source.left.injective.apart low r.layout.destination.1
  apply Or.inl
  change (word c.args 6).toNat+(word c.args 2-1).toNat≤(word c.args 6+word c.args 2-1).toNat
  change (word c.args 6).toNat+(word c.args 2-1).toNat≤0x800000000000 at low
  bv_omega

private theorem cell {c : Call} {x buf len i} (r : Layout c buf) (f : FileAccess c.mem (word c.args 7))
    (w : (x,len) ∈ kernelWrites c buf) (low : x.toNat+len≤Memory.userLimit) (hi : i<len)
    (last : Apart c.mem x len (ReadReply.lastByte c) 1) :
    ∀ q ∈ fillWrites c, Apart c.mem (x+BitVec.ofNat 64 i) 1 q.1 q.2 := by
  have addr := toNat_add_ofNat low hi
  have one {p n} (h : Apart c.mem x len p n) : Apart c.mem (x+BitVec.ofNat 64 i) 1 p n :=
    (h.symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm
  intro q hq
  simp only [fillWrites,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact one (r.slots 8 _ w).symm
  · exact one (f.apartFrame (r.file _ w) 8 16 (by decide) (by decide))
  · exact one (f.apartFrame (r.file _ w) 8 8 (by decide) (by decide))
  · exact one last

/-- At the callback's hardware return the destination contains the bytes
from the original file offset, including the final byte taken from the FILE
buffer when the direct iovec was exhausted. -/
theorem Returned.destinationAfterTimers {a : Activation} {raw v m o n} (r : TimerReady a)
    (h : Returned a.caller a.buf raw v m o) (view : Memory.space m=Memory.space a.caller.mem)
    (rc : raw=BitVec.ofNat 64 n) (nz : 0<n) (fits : n≤requested a.caller) (src : Nat → BitVec 8)
    (direct : ∀ i < min (directLength a.caller) n, memLoad m (word a.caller.args 6+BitVec.ofNat 64 i) 8=src i)
    (first : directLength a.caller<n → memLoad m a.buf 8=src (directLength a.caller)) :
    ∀ i < (word o.values 0).toNat, memLoad o.store (word a.caller.args 6+BitVec.ofNat 64 i) 8=src i := by
  have got := positiveCount h rc nz fits a.source.small r.input.positive
  obtain ⟨ax,sp,_,act⟩ := h
  have limit := a.source.small
  have maxSmall : maxRwCount < 2^63 := by decide
  have rawNat : raw.toNat=n := by rw [rc]; exact Nat.mod_eq_of_lt (by omega)
  have pos : 0<raw.toInt := by rw [BitVec.toInt_eq_toNat_of_lt (by rw [rawNat]; omega),rawNat]; omega
  rw [ite_eq_left pos] at act
  unfold Positive at act
  have count : directLength a.caller+1=(word a.caller.args 2).toNat := by have nonzero := r.input.positive; unfold directLength; change word a.caller.args 2≠0 at nonzero; bv_omega
  have sz : (word v 0).toNat=n := ax ▸ rawNat
  have low := a.source.left.writable.1
  intro i hi
  rw [got] at hi
  have byte (bound : i<directLength a.caller) {ws : List Range} (frame : KeptBytes m o.store ws)
      (sub : ∀ w∈ws, w∈fillWrites a.caller) : memLoad o.store (word a.caller.args 6+BitVec.ofNat 64 i) 8=src i := by
    have addr := toNat_add_ofNat low bound
    apply (frame.load (n:=8) (by rw [addr]; omega) ?_).trans (direct i (by omega))
    intro w hw
    exact Apart.of_space' view (cell r.layout r.input.file List.mem_cons_self low bound (directLast r) _ (sub w hw))
  split at act
  · rename_i short
    rw [sz] at short
    have frame : KeptBytes m o.store [(linkSlot a.caller,8)] := by
      rw [act.2]; change KeptBytes m _ [(StackWords.slot a.caller (8 : EpilogueSlot),8)]
      rw [←spillSlot sp]; exact KeptBytes.store _ _ _
    apply byte (by omega) frame
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact List.mem_cons_self
  · rename_i long
    rw [sz] at long
    by_cases initial : i<directLength a.caller
    · apply byte initial (ws:=fillWrites a.caller) _ (fun _ h => h)
      rw [act.2.1]; exact fillFrame sp
    · change i<min n (word a.caller.args 2).toNat at hi
      obtain eq : i=directLength a.caller := by omega
      subst i
      have address : word a.caller.args 6+BitVec.ofNat 64 (directLength a.caller)=ReadReply.lastByte a.caller := by
        unfold directLength ReadReply.lastByte; bv_omega
      rw [address]; exact act.2.2.2.2.trans (first (by omega))

theorem Returned.destination {a : Activation} {raw v m o n} (r : Ready a)
    (h : Returned a.caller a.buf raw v m o) (view : Memory.space m=Memory.space a.caller.mem)
    (rc : raw=BitVec.ofNat 64 n) (nz : 0<n) (fits : n≤requested a.caller) (src : Nat → BitVec 8)
    (direct : ∀ i < min (directLength a.caller) n, memLoad m (word a.caller.args 6+BitVec.ofNat 64 i) 8=src i)
    (first : directLength a.caller<n → memLoad m a.buf 8=src (directLength a.caller)) :
    ∀ i < (word o.values 0).toNat, memLoad o.store (word a.caller.args 6+BitVec.ofNat 64 i) 8=src i :=
  h.destinationAfterTimers ⟨r.input,r.layout,r.scratch,r.ret,r.quiet,r.handler⟩ view rc nz fits src direct first

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile

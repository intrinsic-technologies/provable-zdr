import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempState
import ProvableZdr.Llama2c.Musl.Stdio.WriteDelivered

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The null caller vector contributes zero bytes. Only the pending part
of the temporary buffer reaches writev, as it stood after the formatter. -/
theorem flushBytes {c mid} {a : WriteRequest.Activation} (sub : FlushAt c mid a.caller) (win : TemporaryWindow c a.caller.mem)
    (file : FileAccess mid.store (stream c)) (apart : Apart mid.store (coreSlot c) 8 (stream c) fileBytes)
    (low : (scratchBuffer c).toNat+80≤Memory.userLimit) (away : Apart mid.store (coreSlot c) 8 (scratchBuffer c) 80) :
    WriteRequest.outputBytes a.caller=WriteRequest.chunk mid.store ⟨(field mid.store (stream c) 56 64).toNat,pending mid.store (stream c)⟩ := by
  let p := stream c
  let pos := field mid.store p 40 64
  let base := field mid.store p 56 64
  have wb : WriteRequest.base a.caller=base := by unfold WriteRequest.base WriteRequest.file; rw [sub.file]; exact sub.field file apart 56 64 (by decide) (by decide)
  have wp : WriteRequest.pos a.caller=pos := by unfold WriteRequest.pos WriteRequest.file; rw [sub.file]; exact sub.field file apart 40 64 (by decide) (by decide)
  have count : WriteRequest.count a.caller=0 := sub.count
  have len := flushBudget sub win file apart
  simp only [WriteRequest.byteCount,count] at len
  change (WriteRequest.buffered a.caller).toNat=pending mid.store p at len
  have fr : KeptBytes mid.store a.caller.mem [(coreSlot c,8)] := sub.memory ▸ KeptBytes.store _ _ _
  have eq : WriteRequest.chunk a.caller.mem (WriteRequest.bufferVec a.caller)=
      WriteRequest.chunk mid.store ⟨base.toNat,pending mid.store p⟩ := by
    unfold WriteRequest.bufferVec; rw [wb,len]
    unfold WriteRequest.chunk
    congr 1; funext i
    have hit := i.isLt
    change i.val<pos.toNat-base.toNat at hit
    have bounds := win.bounds
    have atBase := sub.field file apart 56 64 (by decide) (by decide)
    have atPos := sub.field file apart 40 64 (by decide) (by decide)
    rw [atBase,atPos] at bounds
    rcases bounds with ⟨z,zero,_⟩|⟨bottom,order,end_,top⟩
    · change base=0 at z; change pos=0 at zero
      rw [z,zero] at hit; contradiction
    · change (scratchBuffer c).toNat≤base.toNat at bottom
      change base.toNat≤pos.toNat at order
      have upper : pos.toNat≤(scratchBuffer c).toNat+80 := Nat.le_trans end_ top
      have addr := toNat_add_ofNat (a:=base) (n:=pos.toNat-base.toNat) (by omega) hit
      change (⟨memLoad a.caller.mem (BitVec.ofNat 64 base.toNat+BitVec.ofNat 64 i.val) 8⟩ : UInt8)=_
      simp only [BitVec.ofNat_toNat,show base.setWidth 64=base by simp]
      congr 1; apply fr.load (by change (base+BitVec.ofNat 64 i.val).toNat+1≤Memory.userLimit; omega)
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact (away.sub low (by omega) (by omega)).symm
  have nil : WriteRequest.chunk a.caller.mem (WriteRequest.callerVec a.caller)=[] := by
    simp [WriteRequest.chunk,WriteRequest.callerVec,count]
  unfold WriteRequest.outputBytes WriteRequest.entries
  by_cases idle : WriteRequest.pos a.caller=WriteRequest.base a.caller
  · have zero : pending mid.store p=0 := by
      rw [wp,wb] at idle; change pos.toNat-base.toNat=0; rw [idle]; omega
    simp only [ite_eq_left idle,List.flatMap_cons,List.flatMap_nil,nil,List.append_nil]
    change []=WriteRequest.chunk mid.store ⟨base.toNat,pending mid.store p⟩
    rw [zero]; rfl
  · simpa [idle,nil] using eq

theorem flushSink {c mid a after_ rs s tty} (sub : FlushAt c mid a.caller) (win : TemporaryWindow c a.caller.mem)
    (file : FileAccess mid.store (stream c)) (apart : Apart mid.store (coreSlot c) 8 (stream c) fileBytes)
    (low : (scratchBuffer c).toNat+80≤Memory.userLimit) (away : Apart mid.store (coreSlot c) 8 (scratchBuffer c) 80)
    (ready : WriteRequest.Ready a) (post : WriteRequest.Post a after_ rs) (target : a.tty=s.pty)
    (seen : mid.store.tty? s.pty=some tty) (sent : field after_.store (stream c) 40 64≠0) :
    (fileSink s).Emits (stream c) [] mid.store (restored c (unbuffer c after_.store)) := by
  have link : KeptBytes mid.store a.caller.mem [(coreSlot c,8)] := sub.memory ▸ KeptBytes.store _ _ _
  obtain ⟨_,push⟩ := link.eq
  have found : a.caller.mem.tty? a.tty=some tty := by rw [target,push]; exact seen
  have fp : WriteRequest.file a.caller=stream c := sub.file
  have write := post.delivered ready found (fp ▸ sent)
  rw [target,flushBytes sub win file apart low away] at write
  have out := WriteRequest.fileAccessOfSpace file ((post.boundary ready).2.1.trans link.space)
  have z := unbuffered (c:=c) out
  have zero : pending (restored c (unbuffer c after_.store)) (stream c)=0 := by unfold pending; rw [z.pos,z.base]; rfl
  obtain ⟨_,store⟩ := (finalFrame (c:=c) out).eq
  have ttyEq : (restored c (unbuffer c after_.store)).tty? s.pty=after_.store.tty? s.pty := by rw [store]; rfl
  have final_ := ttyEq.trans write
  change streamContents s (stream c) _=streamContents s (stream c) _++[]
  simp [streamContents,final_,seen,zero,WriteRequest.chunk]

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf

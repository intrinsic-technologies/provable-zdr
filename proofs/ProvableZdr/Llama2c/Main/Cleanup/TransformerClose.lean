import ProvableZdr.Llama2c.Main.Cleanup.CloseRegular
import ProvableZdr.Llama2c.Calls.HeapHere
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapWrites
import ProvableZdr.Llama2c.RunState.Constructor.ByteFrame

namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Llama2c.Calls

private theorem expiryProcess {m k : KernelData} (times : TimersExpired m k) :
    k.currentProcess?=m.currentProcess? := by
  induction times with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem expirySame {m k : KernelData} (times : TimersExpired m k) : SameMem m k := by
  refine ⟨times.memory.1,times.memory.2.1,?_⟩
  induction times with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem afterClose {a b : KernelData} {args val} (out : CloseOutcome a args val b) (r : CallsReady a) :
    CallsReady b ∧ b.currentProcess?=a.currentProcess? ∧ b.current=a.current := by
  obtain ⟨cur,tasks,_,_⟩ := out.kept r.kvm
  have ps := out.processes r.kvm
  have taskAt : b.task?=a.task? := by funext t; unfold KernelData.task?; rw [tasks]
  have procAt : b.process?=a.process? := by funext p; unfold KernelData.process?; rw [ps]
  have curr : b.currentTask?=a.currentTask? := by unfold KernelData.currentTask?; rw [cur,taskAt]
  refine ⟨⟨r.quiet.of_tasks cur tasks,?_,fun t u found => r.noHandler t u ?_⟩,?_,cur⟩
  · cases out with
    | badf => exact r.kvm
    | closed => exact (closeKernel_releaseKept r.kvm _ _ _).noKvm
  · unfold HandlerAt at found ⊢; rwa [taskAt,procAt] at found
  · unfold KernelData.currentProcess?; rw [curr,procAt]

/-- The file-table change and every interleaved timer expiry leave the
    allocator ready for the subsequent free_run_state tail calls. -/
theorem RegularSteps.heapAfter {v m k inode E H tp keep sp below above} (steps : RegularSteps v m k inode)
    (h : HeapHere E H tp keep m sp below above)
    (within_ : ∀ off∈([16,24,32] : List Nat),
      InWindow sp below above (word v 4-BitVec.ofNat 64 off,8)) :
    HeapHere E H tp keep k sp below above := by
  obtain ⟨tid,cp,initial,site,dst,resume,middle,cur,pre,before,issue,nk,_,out,back,after_,last,stored,times⟩ := steps
  have preHeap := h.kept pre (by
    intro r member
    rcases List.mem_cons.mp member with rfl|tail
    · exact within_ 16 (by decide)
    rcases List.mem_cons.mp tail with rfl|tail
    · exact within_ 24 (by decide)
    obtain rfl := List.mem_singleton.mp tail
    exact within_ 32 (by decide))
  have atIssue := before.memory.2.2.1.trans cur
  obtain ⟨_,phaseReady,phaseProcess⟩ := phaseSame issue atIssue
  have start := CallsReady.expiryKeeps.along before preHeap.sys.ready
  obtain ⟨dstReady,dstProcess,dstCurrent⟩ := afterClose out (phaseReady start)
  obtain ⟨_,backReady,backProcess⟩ := phaseSame back (dstCurrent.trans (issue.current.trans atIssue))
  obtain ⟨space,backing,files⟩ := closeMemory cur before issue nk out back after_
  have midHeap := preHeap.same ⟨space,backing,files⟩ (CallsReady.expiryKeeps.along after_ (backReady dstReady))
    ((expiryProcess after_).trans (backProcess.trans (dstProcess.trans (phaseProcess.trans (expiryProcess before)))))
  have lastHeap := midHeap.kept stored (fun _ mem => List.mem_singleton.mp mem ▸ within_ 16 (by decide))
  exact lastHeap.same (expirySame times) (CallsReady.expiryKeeps.along times lastHeap.sys.ready) (expiryProcess times)

private theorem sameBytes {a b R} (same : SameMem a b)
    (low : ∀ r∈R, r.1.toNat+r.2≤Memory.userLimit) : Mallocng.BytesKept a b R := by
  intro r hr i hi
  have addr := toNat_add_ofNat (low r hr) hi
  have fits : (r.1+BitVec.ofNat 64 i).toNat<Memory.userLimit := by rw [addr]; have := low r hr; omega
  rw [memByte_kernel _ _ fits,memByte_kernel _ _ fits]
  unfold Memory.byte
  rw [same.mspace,same.backing]

/-- Kept transformer fields and live allocations retain their bytes through
    close. The final return-address push reuses the first wrapper stack slot. -/
theorem RegularSteps.bytes {v m k inode R} (steps : RegularSteps v m k inode) (injective : AllInjective m)
    (low : ∀ r∈R, r.1.toNat+r.2≤Memory.userLimit)
    (stackLow : ∀ w∈beforeWrites v, w.1.toNat+w.2≤Memory.userLimit)
    (apart : ∀ r∈R, ∀ w∈beforeWrites v, NumDisjoint r w) : Mallocng.BytesKept m k R := by
  obtain ⟨tid,cp,initial,site,dst,resume,middle,cur,pre,before,issue,nk,_,out,back,after_,last,stored,times⟩ := steps
  obtain ⟨space,backing,files⟩ := closeMemory cur before issue nk out back after_
  have same : SameMem cp middle := ⟨space,backing,files⟩
  have midInjective := same.injective (injective.of_space pre.space)
  have slot {w} (mem : w∈[(word v 4-16,8)]) : w∈beforeWrites v := List.mem_singleton.mp mem ▸ List.mem_cons_self
  have initialBytes := Llama2c.RunState.ByteFrame.keptApart pre injective low stackLow apart
  have finalBytes := Llama2c.RunState.ByteFrame.keptApart stored midInjective low (fun _ mem => stackLow _ (slot mem))
    (fun r hr _ mem => apart r hr _ (slot mem))
  exact Llama2c.RunState.ByteFrame.keptTrans (Llama2c.RunState.ByteFrame.keptTrans initialBytes (sameBytes same low))
    (Llama2c.RunState.ByteFrame.keptTrans finalBytes (sameBytes (expirySame times) low))

end ProvableZdr.Llama2c.Main.Cleanup.Close

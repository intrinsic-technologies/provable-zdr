import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Basic.Space
import LinuxUserProofs.Musl.Close.Proof

namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl

/-- Physical semantics for the close row. The writes are virtual byte ranges
in the entry space. The cell conclusion ranges over all backing pages. -/
structure Physical (entry after_ : KernelData) (writes : List Range) : Prop where
  space : Memory.space after_=Memory.space entry
  files : after_.fileSystem=entry.fileSystem
  nextPage : after_.backing.nextPage=entry.backing.nextPage
  cells : ∀ page off, off<BackingStore.pageSize →
    (∀ r∈writes, ∀ j<r.2, Memory.location (Memory.space entry) (r.1+BitVec.ofNat 64 j).toNat≠some (page,off)) →
    after_.backing.read page off=entry.backing.read page off

theorem Physical.allocated {a b W} (h : Physical a b W) (old : Basic.Space.Allocated a) : Basic.Space.Allocated b :=
  ⟨fun p hp => h.nextPage ▸ old.files p (h.files ▸ hp),
   fun x p off found => h.nextPage ▸ old.mapped x p off (h.space ▸ found)⟩

/-- This applies in particular to a file page left without a virtual
mapping after the checkpoint munmap. -/
theorem Physical.unmapped {a b W} (h : Physical a b W) {p : Nat}
    (absent : ∀ x off, Memory.location (Memory.space a) x≠some (p,off)) :
    ∀ off<BackingStore.pageSize, b.backing.read p off=a.backing.read p off :=
  fun off valid => h.cells p off valid (fun _ _ _ _ => absent _ _)

theorem Physical.ofKept {a b W} (h : KeptBytes a b W) : Physical a b W :=
  ⟨h.space,by obtain ⟨_,rfl⟩ := h.eq; rfl,h.nextPage,h.cells⟩

theorem Physical.trans {a b c U V} (h : Physical a b U) (g : Physical b c V) : Physical a c (U++V) := by
  refine ⟨g.space.trans h.space,g.files.trans h.files,g.nextPage.trans h.nextPage,?_⟩
  intro p off valid away
  have left := h.cells p off valid (fun r hr => away r (List.mem_append_left _ hr))
  have right := g.cells p off valid (fun r hr j hj => h.space ▸ away r (List.mem_append_right _ hr) j hj)
  exact right.trans left

theorem Physical.expired {a b W} (h : Physical a b W) {file st dl} (time : TimeState) :
    Physical a (expiredKernel b file st dl time) W := by
  exact ⟨h.space,h.files,h.nextPage,h.cells⟩

/-- Memory between the last pre-syscall store and the return to user code
for either accepted close reply, including the intervening timer steps. -/
theorem closeMemory {cp initial s dst resume middle : KernelData} {tid args raw}
    (cur : cp.current=some tid) (before : TimersExpired cp initial) (enter : PhaseChanged initial s tid)
    (nokvm : NoKvm s) (effect : CloseOutcome s args raw dst)
    (leave : PhaseChanged dst resume tid) (after_ : TimersExpired resume middle) :
    middle.currentSpace?=cp.currentSpace? ∧ middle.backing=cp.backing ∧ middle.fileSystem=cp.fileSystem := by
  have k := effect.kept nokvm
  have current := before.memory.2.2.1.trans cur
  have first := enter.memory current
  have last := leave.memory (k.1.trans (enter.current.trans current))
  have kernelSpace : dst.currentSpace?=s.currentSpace? := by
    obtain ⟨h,t,sp,_⟩ := k
    unfold KernelData.currentSpace? KernelData.currentTask? KernelData.task? KernelData.space?
    rw [h,t,sp]
  have timerFiles {x y : KernelData} (t : TimersExpired x y) : y.fileSystem=x.fileSystem := by
    induction t with | refl => rfl | expire _ _ _ _ _ ih => exact ih
  have phaseFiles {x y : KernelData} {id} (t : PhaseChanged x y id) : y.fileSystem=x.fileSystem := by
    obtain ⟨_,_,_,_,_,rfl⟩ := t; rfl
  exact ⟨after_.memory.1.trans (last.1.trans (kernelSpace.trans (first.1.trans before.memory.1))),
    after_.memory.2.1.trans (last.2.trans (k.2.2.2.trans (first.2.trans before.memory.2.1))),
    (timerFiles after_).trans ((phaseFiles leave).trans ((close_outcome_resources nokvm effect).2.1.trans
      ((phaseFiles enter).trans (timerFiles before))))⟩

end ProvableZdr.Llama2c.Main.Cleanup.Close

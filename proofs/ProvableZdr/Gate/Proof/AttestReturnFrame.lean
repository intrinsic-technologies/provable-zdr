import ProvableZdr.Gate.Contracts.Receive.AttestDrawReturnState
import ProvableZdr.Gate.Contracts.Receive.AttestIoctlReturnState

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire

/-- The returned user context keeps the children, existing process domain
and unreadable low pages required by refinement and machine cuts. -/
structure AttestReturnFrame (s u : KernelState) : Prop where
  tasks : ∀ tid : Tid, 1 < tid.val → u.external.task? tid = s.external.task? tid
  processes : u.external.processes = s.external.processes
  taskDomain : ∀ tid, tid ∈ u.external.tasks → tid ∈ s.external.tasks
  low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none

private theorem resume_frame {h s w} (inv : Invariant installed h s w) {k : KernelData}
    (q : KernelData.PendingSyscall k pid1) (tasks : k.tasks = s.external.tasks) (groups : k.processes = s.external.processes)
    (spaces : k.spaces = s.external.spaces)
    (v : BitVec 64) : AttestReturnFrame s (Engine.resumeSyscall {s with external := k} q (Engine.returnFromSyscall q.entry v)) := by
  let u := Engine.resumeSyscall {s with external := k} q (Engine.returnFromSyscall q.entry v)
  have hit : k.task? pid1 = some q.task := Option.get_mem q.present
  have before : s.external.task? pid1 = some q.task := by simpa only [KernelData.task?,tasks] using hit
  have after : u.external.task? pid1 = some {q.task with phase := .user} := by
    simp [u,Engine.resumeSyscall,task?_setTask]
  refine ⟨?_,groups,?_,?_⟩
  · intro tid child
    have off : tid ≠ pid1 := by rintro rfl; exact (by decide : ¬1 < pid1.val) child
    change (k.setTask pid1 _).task? tid = _
    rw [task?_setTask,ite_eq_right (Ne.symm off)]
    simp only [KernelData.task?,tasks]
  · intro tid member
    change tid ∈ k.tasks.insert pid1 _ at member
    rcases Std.TreeMap.mem_insert.mp member with same | other
    · obtain rfl : pid1 = tid := Std.LawfulEqCmp.eq_of_compare same
      exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some before)
    · exact tasks ▸ other
  · intro a lo hi
    let copied := {s with external := {s.external with backing := k.backing}}
    have absent := Control.gateByte_none_of_backing (s := s) (u := copied) (backing := k.backing) rfl
      (inv.endpoint.memory.lowPagesClear a lo hi)
    change Control.gateByte u a = none
    unfold Control.gateByte at absent ⊢
    rw [show copied.external.task? pid1 = some q.task from before] at absent
    rw [after]
    have vm : u.external.space? q.task.space = copied.external.space? q.task.space := by
      change k.spaces.get? _ = s.external.spaces.get? _; rw [spaces]
    simpa only [Option.bind_eq_bind,Option.bind_some,vm,show u.external.backing = copied.external.backing from rfl] using absent

/-- Both ATTEST completions induce the same frame of the child and low-page
invariants. The draw's complete answer packet may select any writable prefix. -/
theorem attest_return_frame (issued : SavedEntryIssue) {h s w d u es c}
    (edge : AttestReturnEdge MachineInv h s w d u es c)
    (header : c.nr = 16 → AttestIoctlHistory h s)
    (buffer : c.nr = 318 → 0x408000 ≤ c.args.arg1.toNat ∧
      c.args.arg1.toNat + (Getrandom.Arguments.decode c.args).count ≤ 0x554728) :
    AttestReturnFrame s u := by
  rcases edge.number with nr | nr
  · obtain ⟨_,_,request,_,b,v,q,rfl⟩ := Receive.attest_ioctl_return_state edge nr (header nr)
    exact resume_frame edge.inv q rfl rfl rfl v
  · have pid := attest_actor edge.site c.tid (call_actor edge.call)
    obtain ⟨⟨answers,rfl⟩,_⟩ := Receive.attest_draw_reply_active issued edge.inv edge.machine edge.step edge.call pid nr
    obtain ⟨_,ready,b,v,q,rfl⟩ := Receive.attest_draw_return_state edge.inv edge.machine edge.step edge.call pid nr
      (buffer nr).1 (buffer nr).2
    exact resume_frame edge.inv q rfl rfl rfl v

end ProvableZdr.Gate.Proof

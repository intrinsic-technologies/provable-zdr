import ProvableZdr.Mallocng.ScratchDepth.Interior.ShiftedCursor
import ProvableZdr.Mallocng.ScratchDepth.Interior.Expiry
import ProvableZdr.Mallocng.ScratchDepth.Interior.ActualReply
import ProvableZdr.Mallocng.ScratchDepth.Interior.ImageLayout
import ProvableZdr.Mallocng.ScratchDepth.Interior.ReplyPrefix

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img

/-- Fix the contract, caller frames and entry address throughout a physical
    invocation, including while a reply or timer decision is pending. -/
structure Invocation where
  spec : CallsSpec false
  ctx : spec.Ctx
  tid : Tid
  outer : List (Frame KernelData)
  sp : BitVec 64
  selected : Option Tid
  rule : KernelState × Decision → Prop
  trace : ∀ o rs, spec.post ctx o rs → HeapTrace selected rule rs
  noExit : ∀ t rs, ¬ spec.exit ctx tid t rs

abbrev recordReply (s : KernelState) (d : Decision) := [(s,d)]
abbrev Invocation.End (i : Invocation) :=
  CallsEnd (K := instrs.knows) image i.spec i.ctx i.outer i.tid recordReply []
abbrev Invocation.Suffix (i : Invocation) (n : Nat) (acc : List (KernelState × Decision)) (t : Thread KernelData) :=
  CallSteps instrs.lifting i.tid recordReply ExpiryKeeps i.End n acc t

theorem Invocation.returned (i : Invocation) {acc t} (stop : i.End acc t) :
    ∃ o, ReturnThread image i.outer o t := by
  rcases stop with ⟨F,o,_,fn,last,stack,ret,_⟩ | ⟨_,rs,exit,_⟩
  · exact ⟨o,F,fn,last,stack,ret⟩
  · exact (i.noExit _ rs exit).elim

theorem Invocation.usable (i : Invocation) {source actual root s n acc} (shift : Shifted source actual)
    (rel : ThreadAt instrs root actual s) (tail : i.Suffix n acc source) : Permits imageLayout actual :=
  shift.permits (permits_of_walk (registeredClassifies allocatorRegistered) (shift.boundary rel)
    (fun _ _ stop => ⟨i.outer,i.returned stop⟩) tail)

inductive WalkState (i : Invocation) (x : State image) : Prop where
  | user {source actual n acc} (ag : Agrees instrs.lifting x) (run : Running x i.tid actual)
      (only : OnlyTask x.machine i.tid) (facts : CallFacts x.machine.external)
      (shift : Shifted source actual) (tail : i.Suffix n acc source)
      (active : Active imageLayout i.sp i.outer actual x.machine)
      (callers : Callers imageLayout.member i.outer actual.stack)
  | pending {n acc args F f site cont stack P regs k₀}
      (facts : CallFacts x.machine.external) (keeps : ExpiryKeeps P)
      (atCall : CallAt instrs.lifting i.tid args F f site cont stack P x regs k₀)
      (reply : ∀ y regs k, CallAt instrs.lifting i.tid args F f site cont stack P y regs k → ReplyEvery instrs.knows i.tid y)
      (tail : ∀ y regs k answers z u, CallAt instrs.lifting i.tid args F f site cont stack P y regs k →
        (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] → Running z i.tid u →
        i.Suffix n (acc ++ recordReply y.machine (.reply answers)) u)
      (held : Suspended imageLayout i.sp i.outer f cont stack x.machine)
      (callers : Callers imageLayout.member i.outer stack)

theorem WalkState.bound {i x} (h : WalkState i x) : (rsp x.machine).toNat ≤ i.sp.toNat := by
  cases h with
  | user _ _ _ _ _ _ active _ => exact active.le
  | pending _ _ _ _ _ held _ => exact held.le

theorem WalkState.trigger {i x z file answers} (h : WalkState i x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next z []) : WalkState i z := by
  cases h with
  | user ag run only facts shift tail active callers =>
    rcases ag.trigger_every file answers with reject | ⟨opened,st,dl,tm,found,target,armed,next,_⟩
    · rw [reject] at go; contradiction
    rw [next] at go; cases go
    have store := (running_relation ag run).store
    have run' := run.expired file st dl tm
    rw [←store] at run'
    exact .user (ag.expired file st dl tm) run' (onlyTask_expiredKernel only file st dl tm)
      (facts.expiry ..) (shift.afterTimer tm (store.symm ▸ found) target armed) tail
      (active.expiry file st dl tm) callers
  | pending facts keeps atCall reply tail held callers =>
    rcases atCall.agrees.trigger_every file answers with reject | ⟨opened,st,dl,tm,found,target,armed,next,_⟩
    · rw [reject] at go; contradiction
    rw [next] at go; cases go
    exact .pending (facts.expiry ..) keeps (atCall.expired instrs keeps tm found target armed) reply tail (held.withRsp rfl) callers

theorem WalkState.reply {i x z n acc args F f site cont stack P regs k₀ answers}
    (facts : CallFacts x.machine.external) (call : CallAt instrs.lifting i.tid args F f site cont stack P x regs k₀)
    (reply : ReplyEvery instrs.knows i.tid x)
    (remaining : ∀ u, Running z i.tid u → i.Suffix n (acc ++ recordReply x.machine (.reply answers)) u)
    (held : Suspended imageLayout i.sp i.outer f cont stack x.machine) (callers : Callers imageLayout.member i.outer stack)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z []) : WalkState i z := by
  rcases reply.every answers with reject | ⟨y,u,next,run,solo,_⟩
  · rw [reject] at go; contradiction
  rw [go] at next; cases next
  have ag := call.agrees.reply go
  have suffix := remaining u run
  have history := heapReply_of_prefix i.trace i.noExit suffix ag run solo
    (List.mem_append_right acc (List.mem_cons_self ..))
  obtain ⟨⟨scope,entered⟩,same,env⟩ := acceptedHeap call.agrees call.pending go run facts history
  have known := i.usable (Shifted.start u) (running_relation ag run).boundary suffix
  have resumed := held.resume same entered known
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some entered
  exact .user ag run solo env (.start _) suffix resumed callers

end ProvableZdr.Mallocng.ScratchDepth.Interior

import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Parts.Chat Certificates.ChatCode.RegisteredExt Mallocng.ScratchDepth.Interior

namespace WalkSyscallEntry

private def outsideBack (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun k =>
    e.place.base + BitVec.ofNat 64 k != Cut.chatBack.pc

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem checked : Img.entries.all (fun e => e.fn.name == "main" || outsideBack e) = true := by
  decide +kernel

theorem runningOutside {l ds x u} (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid u) (member : chatAllocMember u.fn) :
    ¬ RowStop l .chat (atPrefix l ds) x.machine := by
  intro stop
  have ne : u.fn ≠ "main" := by
    intro eq
    rw [eq] at member
    exact (by unfold chatAllocMember; decide +kernel : ¬ chatAllocMember "main") member
  obtain ⟨e, found, rip⟩ := (running_relation ag run).boundary.rip
  obtain ⟨listed, name⟩ := Image.ofList_entry_eq_some found
  have cert := List.all_eq_true.mp checked e listed
  simp only [Bool.or_eq_true, beq_iff_eq, name, ne, false_or] at cert
  have outside := bne_iff_ne.mp (List.all_eq_true.mp cert _
    (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ (e.fn.code.firsts.get u.label + u.index))))
  exact outside (rip.symm.trans stop.1.1.1.rip)

theorem stepPrefix {l ds H p x y d} (inv : ChatWalkInv l ds H p x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) :
    (Ladder.trace Spec.P l.initial (ds ++ (p ++ [d]))).ending = .exhausted ∧
    atPrefix l (ds ++ (p ++ [d])) = y.machine := by
  have edge : Engine.step Spec.P (atPrefix l (ds ++ p)) d = .next y.machine [] := by
    rw [inv.machine]
    exact (step_next go).1
  simpa only [List.append_assoc] using rowPrefixNext inv.exhausted edge

end WalkSyscallEntry

/-- Transport a non-pipe reply. -/
theorem walkNonPipeReply :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  ∀ {p x y a}, Parts.Chat.ChatWalkInv l ds H p x →
    Parts.Chat.ChatWalkLedger l ds H (p ++ [.reply a]) y →
    Parts.Chat.ChatRequests l x →
    ¬ RowStop l .chat (atPrefix l ds) x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x (.reply a) = .next y [] →
    PipeEffects l x.machine (.reply a) y.machine →
    ¬ PipeReplyAt l x.machine (.reply a) →
    Parts.Chat.ChatWalkInv l ds H (p ++ [.reply a]) y := by
  intro l device ds H cut here exhausted calls p x y a inv ledger requests before go eff nonpipe
  obtain ⟨n, acc, bound, history, rank⟩ := inv.progress.resolve_left before
  cases rank with
  | running ag run alone suffix =>
    obtain ⟨task, found, user⟩ := run.user
    rw [vm_reject (engine_reply_user a run.current found user)] at go
    contradiction
  | pending keeps call every resume =>
    rcases (every _ _ _ call).every a with reject | ⟨z, u, next, run, alone, _⟩
    · rw [go] at reject
      contradiction
    cases next.symm.trans go
    obtain ⟨task, e, found, phase, _⟩ := call.pending.entry
    have taskEntry := And.intro found phase
    have other := requests.other e ⟨_, _, _, _, _, call.pending⟩
      (fun hp => nonpipe ⟨e, hp⟩) ⟨task, taskEntry⟩
    obtain ⟨phys, _, rip⟩ := nonPipeReply_step inv.phys inv.agrees call.pending other
      ⟨task, taskEntry⟩ go run
    have entered := settled_block call.pending go run rip
    have member : chatAllocMember u.fn := by
      have m := inv.pendingMember call.pending
      obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some entered
      exact m
    have ag := inv.agrees.of_step Img.instrs.runRule go
    obtain ⟨ex, atY⟩ := WalkSyscallEntry.stepPrefix inv go
    refine ⟨.step inv.reach before go eff, phys, ag, ex, atY,
      fun h => (WalkSyscallEntry.runningOutside ag run member h).elim,
      ?_, ?_, ?_, ?_, ledger⟩
    · intro e hp
      obtain ⟨r, _⟩ := (PipeRow.ofUser phys.pipe run.user).pending e hp
      exact ⟨r⟩
    · intro f site cont stk regs pending
      cases run.position.symm.trans pending.position
    · intro _ t other
      exact (other.thread_eq run).symm ▸ member
    · refine .inr ⟨_, _, ?_, ?_, .running ag run alone (resume _ _ _ a _ _ call go run)⟩
      · omega
      · have log := history.step (.reply a)
        rw [inv.machine] at log
        simpa only [List.append_assoc, replyAfter, ReplyHistory] using log

end ProvableZdr.Llama2c.Parts.Chat

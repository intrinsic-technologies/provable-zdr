import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TimerStep
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

namespace EncodeTransport

open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

theorem noEntryOne {l now d} (away : ¬ publicAt l now) :
    OrdinaryTravel.NoEntry l now (now ++ [d]) := by
  intro e left _ lt
  simp only [List.length_append, List.length_singleton] at lt
  obtain rfl := left.eq_of_length_le (by omega)
  exact away

theorem noReturnAppend {l before turns more}
    (h1 : NoReturn l before turns) (h2 : NoReturn l (before ++ turns) more) :
    NoReturn l before (turns ++ more) := by
  intro entry stop rest eq lt n
  by_cases le : stop.length ≤ (before ++ turns).length
  · have pre : stop <+: before ++ turns :=
      List.prefix_of_prefix_length_le ⟨rest, by simpa only [List.append_assoc] using eq.symm⟩
        (List.prefix_append (before ++ turns) more) le
    obtain ⟨rest', eq'⟩ := pre
    exact h1 entry stop rest' eq'.symm lt n
  · exact h2 entry stop rest (by simpa only [List.append_assoc] using eq) (by omega) n

theorem accountNext {l ds H J fixed visits q z} {y : State Img.image} {d} (cut : CutState l .chat ds H)
    (acct : Account l ds J fixed visits q z)
    (away : ¬ publicAt l (ds ++ q))
    (phys' : Parts.Chat.ChatPhysInv l y.machine)
    (go : (linuxUserVM Img.image Img.instrs.knows).step z d = .next y [])
    (noReply : ∀ rs, replyAfter rs (atPrefix l (ds ++ q)) d = rs) :
    Account l ds J fixed visits (q ++ [d]) y := by
  have path := rowPrefixNext acct.exhausted (acct.machine.symm ▸ (step_next go).1)
  have noEnt : OrdinaryTravel.NoEntry l (ds ++ q) ((ds ++ q) ++ [d]) := noEntryOne away
  have stepGap : NoReturn l (ds ++ q) [d] :=
    OrdinaryTravel.noReturn noEnt
      (OrdinaryTravel.OutsideHeap.noCrossing (acct.closed.receipts.closed cut.closed))
  obtain ⟨rs, hrep, hholds⟩ := acct.history
  obtain ⟨a, turns, rfl, paid, gap⟩ := acct.anchor
  refine ⟨⟨by simpa only [List.append_assoc] using path.1,
    by simpa only [List.append_assoc] using path.2,
    acct.agrees.of_step Img.instrs.runRule go,
    phys',
    ⟨rs, by simpa only [List.append_assoc, noReply rs] using hrep.step d, hholds⟩⟩,
    ⟨a, turns ++ [d], List.append_assoc a turns [d], paid,
      noReturnAppend gap (by simpa only [List.append_assoc] using stepGap)⟩,
    by simpa only [List.append_assoc] using acct.pages.afterGap stepGap,
    by simpa only [List.append_assoc] using acct.closed.gap (List.prefix_append _ _) noEnt⟩

theorem userRequests {l x u} (run : Running x l.tid u) : ChatRequests l x := by
  have noSyscall {e} (pending : ∃ task, x.machine.external.task? l.tid = some task ∧ task.phase = .syscall e) :
      False := by
    obtain ⟨a, found, user⟩ := run.user
    obtain ⟨b, stored, sys⟩ := pending
    cases Option.some.inj (found.symm.trans stored)
    rw [user] at sys
    contradiction
  exact ⟨fun _ h => (noSyscall h.2.1).elim, fun _ _ _ h => (noSyscall h).elim⟩

theorem reachedPointOf {l ds H J fixed visits q z u}
    (acct : Account l ds J fixed visits q z)
    (cap : paidPageCap fixed visits ≤ chatPageCap 512)
    (ru : Running z l.tid u) (member : Certificates.ChatCode.RegisteredExt.chatAllocMember u.fn)
    (reach : Certificates.ChatCode.ReachExt.chatReach u.fn u.label) (stack : ChatStack u.stack)
    (inside : u.fn ≠ "main")
    (pc : MallocReach.ordinaryPC z.machine.RIP = true)
    (decode : ChatDecode l z) (writes : ChatWrites l z) (pureLocal : ChatPureLocal) :
    ChatReachedPoint l ds H q z := by
  have pcAt : MallocReach.ordinaryPC (atPrefix l (ds ++ q)).RIP = true := acct.machine ▸ pc
  have away : ¬ publicAt l (ds ++ q) := MallocReach.noPublic pcAt
  have notBack : ∀ out, ¬ Running z l.tid (Llama2c.Main.LegPlans.Site.chat.back out []) := by
    intro out back
    exact inside (congrArg Thread.fn (ru.thread_eq back))
  obtain ⟨a, turns, split, paid, gap⟩ := acct.anchor
  have ledger : ChatWalkLedger l ds H q z := {
    log := ⟨[], ⟨by simp, by simp, fun _ => acct.closed⟩, by simp⟩
    selected := ⟨a, turns, J, fixed, visits, split, paid.selected, gap⟩
    encodeCharges := fun K ns k h => Nat.le_trans (acct.pages K ns k h) cap
    site := MallocReach.ordinarySites pcAt
    returned := fun out back => (notBack out back).elim }
  exact ⟨⟨ledger, userRequests ru, decode, writes,
    ChatReplay.ofLabels pureLocal acct.agrees (fun _ {_} other => by
      cases other.thread_eq ru
      exact ⟨member, reach, stack⟩),
    .inl ⟨away, acct.closed⟩⟩,
    fun ⟨out, back⟩ => (notBack out back).elim⟩

end EncodeTransport

end ProvableZdr.Llama2c.Parts.Encode

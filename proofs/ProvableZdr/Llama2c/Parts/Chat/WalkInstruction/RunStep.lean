import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Chat.WalkInstruction

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform
open Certificates.ChatCode.Closure Certificates.ChatCode.RegisteredExt
open Mallocng.ScratchDepth.Interior

private def outsideBack (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun k =>
    e.place.base + BitVec.ofNat 64 k != Cut.chatBack.pc

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem checked : Img.entries.all (fun e => e.fn.name == "main" || outsideBack e) = true := by
  decide +kernel

private theorem runningOutside {l ds x u} (ag : Agrees Img.instrs.lifting x)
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

/-! ## Shared preservation lemma for ordinary non-return, non-pending `.run i` steps -/

/-- Preserve `ChatWalkInv` across any non-return, non-pending `.run i` step once the
    successor thread's function membership in `chatAllocMember` is established. -/
theorem stepRunInvOfMember
    {l : Launch} {ds : List Decision} {H : HeapState}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    {p : List Decision} {x y : State Img.image} {i : StepInputs}
    (inv : Parts.Chat.ChatWalkInv l ds H p x)
    (ledgerY : Parts.Chat.ChatWalkLedger l ds H (p ++ [.run i]) y)
    (writesX : Parts.Chat.ChatWrites l x)
    (notStop : ¬ RowStop l .chat (atPrefix l ds) x.machine)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [])
    (eff : PipeEffects l x.machine (.run i) y.machine)
    (notBack : ¬ (∃ out, Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])))
    (notPending : ¬ Parts.Chat.ChatPending l y)
    (memberNext : ∀ {u v}, Running x l.tid u → u.step Img.image = .next v → Running y l.tid v →
      chatAllocMember v.fn) :
    Parts.Chat.ChatWalkInv l ds H (p ++ [.run i]) y := by
  have hpath := rowPrefixNext inv.exhausted (inv.machine.symm ▸ (step_next go).1)
  have exY : (Ladder.trace Spec.P l.initial (ds ++ (p ++ [.run i]))).ending = .exhausted := by
    simpa only [List.append_assoc] using hpath.1
  have atY : atPrefix l (ds ++ (p ++ [.run i])) = y.machine := by
    simpa only [List.append_assoc] using hpath.2
  rcases inv.progress with hstop | ⟨n, acc, hn, hrep, rank⟩
  · exact (notStop hstop).elim
  cases rank with
  | pending _ call _ _ =>
    obtain ⟨tk, e, htk, hph, _⟩ := call.pending.entry
    rw [vm_reject (engine_run_pending i call.pending.current htk hph)] at go
    cases go
  | @running m _ _ u ag run alone suffix =>
    cases suffix with
    | stop endAt =>
      rcases endAt with (⟨F, out, rs, hf, last, st, fin, post, _⟩ | ⟨_, _, hExit, _⟩) | ⟨_, rs, hFault, _⟩
      · have retWord := chatEntryReturnWord cut here
        have htag : out.tag = some ⟨64, Llama2c.Main.LegPlans.Site.chat.pc⟩ :=
          post.returned.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64, pc⟩ : Value)) retWord)
        have hpop : Thread.ret Img.image mainCaller out = .next (Llama2c.Main.LegPlans.Site.chat.back out []) :=
          Llama2c.Main.LegPlans.Site.chat.ret (outer := []) htag
        have hretTh : ReturnThread Img.image mainCaller out u := ⟨F, hf, last, st, fin⟩
        have hinst : u.step Img.image = .next (Llama2c.Main.LegPlans.Site.chat.back out []) :=
          hretTh.step.trans hpop
        obtain ⟨y', hvm', hrun', _⟩ := Img.instrs.run_step hinst ag run i
        rw [hvm'] at go
        cases go
        exact (notBack ⟨out, hrun'⟩).elim
      · exact hExit.elim
      · obtain ⟨_, ⟨f⟩, _, _⟩ := hFault
        by_cases hclear : f.task.clearChildTid = 0
        · obtain ⟨_, hvm', _⟩ := f.retired ag run hclear i
          change LinuxUserProofs.VM.step Img.image Img.instrs.knows x (.run i) = .next y [] at go
          rw [hvm'] at go
          cases go
        · obtain ⟨_, hvm', _⟩ := f.staged ag run hclear i
          change LinuxUserProofs.VM.step Img.image Img.instrs.knows x (.run i) = .next y [] at go
          rw [hvm'] at go
          cases go
    | call _ _ hstep hsite _ _ _ =>
      obtain ⟨y', hvm', _, _, _, hPend, _, _⟩ := ag.run_call Img.instrs run hstep hsite i
      rw [hvm'] at go
      cases go
      exact (notPending ⟨_, _, _, _, _, hPend⟩).elim
    | @step m' _ _ v hinst tail =>
      obtain ⟨y', hvm', hrun', hag'⟩ := Img.instrs.run_step hinst ag run i
      rw [hvm'] at go
      cases go
      have honlyY : OnlyTask y.machine l.tid := by
        rcases ag.lone_running Img.instrs run alone hinst (.run i) with
          hrej | ⟨heq, _⟩ | ⟨_, y'', _, hvm'', _, _, ho'', _⟩ | ⟨_, _, heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩ |
          ⟨_, heq, _⟩
        · rw [hrej] at hvm'; cases hvm'
        · cases heq
        · rw [hvm''] at hvm'; cases hvm'; exact ho''
        · cases heq
        · cases heq
        · cases heq
        · cases heq
      have hstoreX : u.cursor.store = x.machine.external := (running_relation ag run).store
      have hstoreY : v.cursor.store = y.machine.external := (running_relation hag' hrun').store
      have hBackEq : y.machine.external = { x.machine.external with backing := y.machine.external.backing } := by
        rw [← hstoreY, ← hstoreX]
        exact thread_step_store hinst
      have hNextEq : y.machine.external.backing.nextPage = x.machine.external.backing.nextPage := by
        rw [← hstoreY, ← hstoreX]
        exact Llama2c.Main.BuildTokenizerSampler.threadNextPage hinst
      have hFiles : Ladder.FileSystemUnchanged x.machine y.machine := writesX run hinst hvm'
      have hPhysY : ChatLoop.ChatPhysInv l y.machine := inv.phys.of_userStep hBackEq hNextEq hFiles
      have hvMem : chatAllocMember v.fn := memberNext run hinst hrun'
      have hrepY : NativeReplies l ds (ds ++ (p ++ [.run i])) acc := by
        simpa only [List.append_assoc, replyAfter, ReplyHistory, List.append_nil] using hrep.step (.run i)
      refine ⟨inv.reach.step notStop hvm' eff, hPhysY, hag', exY, atY, ?_, ?_, ?_, ?_, ?_, ledgerY⟩
      · intro hstop
        exact (runningOutside hag' hrun' hvMem hstop).elim
      · intro e hp
        obtain ⟨_, ⟨tk1, h1, hph1⟩, _⟩ := hp
        obtain ⟨tk2, h2, huser2⟩ := hrun'.user
        cases Option.some.inj (h1.symm.trans h2)
        rw [hph1] at huser2
        cases huser2
      · intro f site cont stk regs pendY
        exact (notPending ⟨f, site, cont, stk, regs, pendY⟩).elim
      · intro _ w hrunW
        exact (hrunW.thread_eq hrun') ▸ hvMem
      · exact .inr ⟨m' + 1, acc, by omega, hrepY, .running hag' hrun' honlyY tail⟩

end ProvableZdr.Llama2c.Parts.Chat.WalkInstruction

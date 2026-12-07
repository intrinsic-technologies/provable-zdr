import ProvableZdr.Llama2c.Parts.ChatStages
import ProvableZdr.Llama2c.ChatLoop.PromptTurns
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocInterior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage

namespace ProvableZdr.Llama2c.Parts.Chat.NativePrompt
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio

open Llama2c.Main.BuildTokenizerSampler

/-- The selected heap may be temporarily unavailable inside a libc frame. Its paid
    anchor, the exact page bound and the empty receipt stack survive every decision. -/
structure Cursor (l : Launch) (ds : List Decision) (J : HeapState) (visits : Nat)
    (p : List Decision) (x : State Img.image) : Prop where
  exhausted : (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted
  machine : atPrefix l (ds ++ p) = x.machine
  agrees : Agrees Img.instrs.lifting x
  phys : Parts.Chat.ChatPhysInv l x.machine
  history : ∃ rs, NativeReplies l ds (ds ++ p) rs ∧ Public.history.holds rs
  anchor : ∃ a turns, p = a ++ turns ∧ ChatPaid l ds (ds ++ a) J (loopFixed visits) visits ∧
    NoReturn l (ds ++ a) turns
  pages : ReceiptPagesAt l (ds ++ p) (paidPageCap (loopFixed visits) visits)
  closed : RowReceiptLog l ds (ds ++ p) []

/-- Select the visit counter once at a loop handoff. -/
structure Mark (l : Launch) (ds : List Decision) (J : HeapState) (visits : Nat)
    (p : List Decision) (x : State Img.image) : Prop extends ChatCheckpoint l ds p x where
  paid : ChatPaid l ds (ds ++ p) J (loopFixed visits) visits
  sorted : visits = 0 ↔ memLoad x.machine.external (mainBase (atPrefix l ds) + 384) 64 = 0

theorem Mark.loopCut {l ds J visits p x pos} (m : Mark l ds J visits p x) (h : visits ≤ pos) :
    LoopCut l ds p x J pos := ⟨m.toChatCheckpoint, visits, h, m.paid, m.sorted⟩

theorem Mark.cursor {l ds J visits p x} (m : Mark l ds J visits p x) : Cursor l ds J visits p x :=
  ⟨m.exhausted, m.machine, m.agrees, m.phys, m.history,
    ⟨p, [], (List.append_nil _).symm, m.paid, by
      intro entry stop rest eq lt
      have h : stop <+: ds ++ p := ⟨rest, by simpa using eq.symm⟩
      exact False.elim (Nat.not_lt_of_ge h.length_le lt)⟩, m.paid.pages, m.paid.closed⟩

theorem Cursor.mark {l ds J visits p x} (cur : Cursor l ds J visits p x)
    (per : ChatPersistent l (atPrefix l ds) x.machine.external)
    (inv : HeapInv (heapEnv l) x.machine.external J)
    (slot : visits = 0 ↔ memLoad x.machine.external (mainBase (atPrefix l ds) + 384) 64 = 0) :
    Mark l ds J visits p x := by
  obtain ⟨a, turns, rfl, paid, gap⟩ := cur.anchor
  have heap := paid.selected.travel gap (by simpa only [List.append_assoc, cur.machine] using inv)
  exact ⟨⟨cur.exhausted, cur.machine, cur.agrees, cur.phys, per, cur.history⟩,
    ⟨by simpa only [List.append_assoc] using heap, cur.pages, cur.closed⟩, slot⟩

structure Labels (l : Launch) (x : State Img.image) : Prop where
  user : ∀ {u}, Running x l.tid u → Certificates.ChatCode.RegisteredExt.chatAllocMember u.fn ∧
    Certificates.ChatCode.ReachExt.chatReach u.fn u.label ∧ ChatStack u.stack
  ordinary : MallocReach.ordinaryPC x.machine.RIP = true
  inside : ∀ out, ¬ Running x l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])

/-- Local annotations at the source of an ordinary instruction, syscall, reply,
    schedule or timer decision. A pending source needs its own physical request. -/
structure Source (l : Launch) (x : State Img.image) : Prop extends Labels l x where
  requests : ChatRequests l x
  decode : ChatDecode l x
  writes : ChatWrites l x
  phase : (∃ u, Running x l.tid u) ∨ ChatPending l x
  noStdinSeek : ∀ e, ChatPending l x → ¬ PendingPipe l x.machine e →
    (∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall e) →
    e.context.get .rax &&& 0xffffffff = 8 → (pipeArgs e).arg1 ≠ 0
  /-- An eventless run can succeed on a grown stack even if the original thread
      is stuck. In that case `writes` gives no information about the successor. -/
  residualRun : ∀ {u i y}, Agrees Img.instrs.lifting x → Running x l.tid u →
    (∀ v, u.step Img.image ≠ .next v) →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    Parts.Chat.ChatPhysInv l y.machine

/-- Physical transport for the run decision in `Advance`. -/
theorem Source.runPhys {l ds J visits p x i y} (s : Source l x) (cur : Cursor l ds J visits p x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y []) :
    Parts.Chat.ChatPhysInv l y.machine := by
  rcases s.phase with ⟨u, run⟩ | ⟨_, _, _, _, _, pending⟩
  · by_cases next : ∃ v, u.step Img.image = .next v
    · obtain ⟨v, inst⟩ := next
      obtain ⟨_, actual, after, agrees⟩ := Img.instrs.run_step inst cur.agrees run i
      rw [go] at actual
      cases actual
      have beforeStore := (ScratchDepth.Interior.running_relation cur.agrees run).store
      have afterStore := (ScratchDepth.Interior.running_relation agrees after).store
      apply cur.phys.of_userStep _ _ (s.writes run inst go)
      · rw [← afterStore, ← beforeStore]
        exact thread_step_store inst
      · rw [← afterStore, ← beforeStore]
        exact threadNextPage inst
    · exact s.residualRun cur.agrees run (fun v step => next ⟨v, step⟩) go
  · obtain ⟨_, _, found, phase, _⟩ := pending.entry
    rw [vm_reject (engine_run_pending i pending.current found phase)] at go
    contradiction

def Advance (l : Launch) (ds : List Decision) : Prop :=
  ∀ {J visits p x d y}, Cursor l ds J visits p x → Source l x →
    ¬ RowStop l .chat (atPrefix l ds) x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] →
    PipeEffects l x.machine d y.machine → Cursor l ds J visits (p ++ [d]) y

theorem Cursor.point {l ds J visits p x H} (c : Cursor l ds J visits p x)
    (s : Source l x) (cap : visits ≤ 512) (pureLocal : ChatPureLocal) :
    ChatReachedPoint l ds H p x := by
  have pc := c.machine ▸ s.ordinary
  have phase := MallocReach.noPublic (l := l) (now := ds ++ p) pc
  obtain ⟨a, turns, span, paid, gap⟩ := c.anchor
  have ledger : ChatWalkLedger l ds H p x := {
    log := ⟨[], ⟨by simp, by simp, fun _ => c.closed⟩, by simp⟩
    selected := ⟨a, turns, J, loopFixed visits, visits, span, paid.selected, gap⟩
    encodeCharges := by
      intro K ns n h
      apply Nat.le_trans (c.pages K ns n h)
      unfold paidPageCap chatPageCap loopFixed Llama2c.Main.BuildTokenizerSampler.afterSamplerPages
      have mul := Nat.mul_le_mul_right (Budget.need 57) cap
      split <;> simp <;> omega
    site := MallocReach.ordinarySites pc
    returned := fun out back => (s.inside out back).elim }
  exact ⟨⟨ledger, s.requests, s.decode, s.writes,
    ChatReplay.ofLabels pureLocal c.agrees (fun _ {_} run => s.user run), .inl ⟨phase, c.closed⟩⟩,
    fun ⟨out, back⟩ => (s.inside out back).elim⟩

abbrev Leg (l : Launch) (ds : List Decision) (H : HeapState) (dest : ChatPred) :=
  ChatSlice l ds (ChatReachedPoint l ds H) dest

/-- Concatenate two covered segments at their actual decision-indexed boundary. -/
theorem bind {l ds point mid dest p x} (first : ChatSlice l ds point mid p x)
    (next : ∀ {q y}, mid q y → ChatSlice l ds point dest q y) : ChatSlice l ds point dest p x := by
  obtain ⟨live, atStart, step⟩ := first
  refine ⟨fun q y => live q y ∨ ChatSlice l ds point dest q y, .inl atStart, ?_⟩
  rintro q y (h | ⟨tail, h, run⟩)
  · refine ⟨(step h).1, fun stop go eff => ?_⟩
    rcases (step h).2 stop go eff with more | hand
    · exact .inl (.inl more)
    · exact .inl (.inr (next hand))
  · refine ⟨(run h).1, fun stop go eff => ?_⟩
    rcases (run h).2 stop go eff with more | hand
    · exact .inl (.inr ⟨tail, more, run⟩)
    · exact .inr hand

theorem stageEnd {l ds H s p x} (leg : Leg l ds H (StageAt l ds H s) p x) : NativeSlice l ds H p x := by
  obtain ⟨live, here, step⟩ := leg
  refine ⟨live, here, fun h => ⟨(step h).1, fun stop go eff => ?_⟩⟩
  exact ((step h).2 stop go eff).imp_right (fun done_ => ⟨s, done_⟩)

end ProvableZdr.Llama2c.Parts.Chat.NativePrompt

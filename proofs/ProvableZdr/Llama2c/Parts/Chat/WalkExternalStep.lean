import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.Parts.Chat.WalkExternalStep.Stop
import ProvableZdr.Llama2c.Parts.Chat.WalkExternalStep.Fault

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Img Musl.Stdio.Interior Parts.Chat

namespace WalkExternalStep

private theorem unitProductive (d : Decision) : Ladder.productive [d] ≤ 1 := by
  cases d <;> simp [Ladder.productive]

end WalkExternalStep

open WalkExternalStep

/-- A chat syscall other than a pipe call is neither `read` nor `readv`. -/
theorem _root_.ProvableZdr.Llama2c.ChatLoop.ChatNonPipeSyscall.notRead {l : Launch}
    {s : KernelState} {e : SyscallEntry} (h : ChatNonPipeSyscall l s e) :
    pipeNumber e ≠ 0 ∧ pipeNumber e ≠ 19 := by
  have key (n : BitVec 64) (num : e.context.get .rax &&& 0xffffffff = n)
      (ne : n.toNat ≠ 0 ∧ n.toNat ≠ 19) : pipeNumber e ≠ 0 ∧ pipeNumber e ≠ 19 := by
    unfold pipeNumber; rw [num]; exact ne
  rcases h with ⟨num, -, -⟩ | ⟨num, -, -⟩ | ⟨num, -⟩ | ⟨num, -⟩ | ⟨num, -, -⟩ | ⟨num, -⟩ <;>
    exact key _ num (by decide)

/-- In the chat walk a pending `read`/`readv` is the stdin pipe read: every other pending
    call is a `ChatNonPipeSyscall`. -/
theorem walkReads {l : Launch} {ds : List Decision} {H : HeapState} {p : List Decision}
    {x : State Img.image} (inv : ChatWalkInv l ds H p x) (requests : ChatRequests l x)
    (before : ¬ RowStop l .chat (atPrefix l ds) x.machine) : PendingReadOpen x.machine l.tid := by
  rcases inv.progress with stop | ⟨_, _, _, _, rank⟩
  · exact (before stop).elim
  cases rank with
  | running _ run _ _ =>
    obtain ⟨_, found, user⟩ := run.user
    exact PendingReadOpen.of_user found user
  | pending _ call _ _ =>
    exact PendingReadOpen.of_pipeFrame_other inv.phys.pipe fun e phase notPipe =>
      (requests.other e ⟨_, _, _, _, _, call.pending⟩ notPipe phase).notRead

/-- A chat syscall other than a pipe call meets the completed-call rules: `ioctl(1, TIOCGWINSZ)`,
    `lseek(0, _, SEEK_CUR)`, and mallocng's `brk`, `mprotect(_, _, PROT_RW)`, anonymous `mmap`
    and `munmap`. -/
theorem _root_.ProvableZdr.Llama2c.ChatLoop.ChatNonPipeSyscall.callArgsOk {l : Launch}
    {s : KernelState} {e : SyscallEntry} (h : ChatNonPipeSyscall l s e) :
    CallArgsOk s (pipeNumber e) (pipeArgs e) := by
  have key (n : BitVec 64) (num : e.context.get .rax &&& 0xffffffff = n)
      (ne : n.toNat ≠ Spec.Llama2c.SYS_open) (ok : Spec.Llama2c.argsOk n.toNat (pipeArgs e) = true) :
      CallArgsOk s (pipeNumber e) (pipeArgs e) := by
    unfold pipeNumber; rw [num]; exact CallArgsOk.of_argsOk ok ne
  cases h with
  | ioctl num fd cmd =>
    refine key _ num (by decide) ?_
    rw [show (16 : BitVec 64).toNat = 16 from rfl]
    simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open,
      Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mprotect,
      Spec.Llama2c.SYS_munmap, Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_ioctl, pipeArgs, fd, cmd]
  | lseek num fd mode =>
    refine key _ num (by decide) ?_
    rw [show (8 : BitVec 64).toNat = 8 from rfl]
    simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open,
      Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, pipeArgs, fd, mode]
  | brk num _ =>
    refine key _ num (by decide) ?_
    rw [show (12 : BitVec 64).toNat = 12 from rfl]
    simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open,
      Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mprotect,
      Spec.Llama2c.SYS_munmap, Spec.Llama2c.SYS_brk]
  | mprotect num page =>
    refine key _ num (by decide) ?_
    rw [show (10 : BitVec 64).toNat = 10 from rfl]
    simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open,
      Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mprotect,
      Spec.Llama2c.PROT_RW, pipeArgs, page.protection]
  | mmap num args _ =>
    refine key _ num (by decide) ?_
    rw [show (9 : BitVec 64).toNat = 9 from rfl]
    obtain ⟨prot, anon, fd, off⟩ := args
    have anon' : (pipeArgs e).arg4 = 0x22 ∨ (pipeArgs e).arg4 = 0x32 := anon
    rcases prot with prot | prot <;> rcases anon' with anon' | anon' <;>
      simp [Spec.Llama2c.argsOk, Spec.Llama2c.mmapOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write,
        Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap,
        Spec.Llama2c.PROT_NONE, Spec.Llama2c.PROT_RW, Spec.Llama2c.PROT_READ,
        Spec.Llama2c.MAP_PRIVATE_ANON, Spec.Llama2c.MAP_PRIVATE_ANON_FIXED, Spec.Llama2c.fdNone,
        pipeArgs, prot, anon', fd, off] <;> decide
  | munmap num _ =>
    refine key _ num (by decide) ?_
    rw [show (11 : BitVec 64).toNat = 11 from rfl]
    simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open,
      Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mprotect,
      Spec.Llama2c.SYS_munmap]

/-- In the chat walk every pending call meets the completed-call rules: a pipe call by its
    `PipeRequest`, every other by its `ChatNonPipeSyscall` shape. -/
theorem walkCalls {l : Launch} {ds : List Decision} {H : HeapState} {p : List Decision}
    {x : State Img.image} (inv : ChatWalkInv l ds H p x) (requests : ChatRequests l x)
    (before : ¬ RowStop l .chat (atPrefix l ds) x.machine) : PendingCallAllowed x.machine l.tid := by
  rcases inv.progress with stop | ⟨_, _, _, _, rank⟩
  · exact (before stop).elim
  cases rank with
  | running _ run _ _ =>
    obtain ⟨_, found, user⟩ := run.user
    exact PendingCallAllowed.of_user found user
  | pending _ call _ _ =>
    intro caller
    obtain ⟨_, t, found, phase⟩ := pendingSyscall_phase caller
    rw [syscallNumber_toNat_eq]
    by_cases pipe : PendingPipe l x.machine caller.entry
    · obtain ⟨r⟩ := requests.pipe _ pipe
      exact r.callArgsOk
    · exact (requests.other _ ⟨_, _, _, _, _, call.pending⟩ pipe ⟨t, found, phase⟩).callArgsOk

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
/-- External decisions reject or give a bounded expiry continuation. -/
theorem walkExternalStep :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  Parts.Chat.RankExpiry l ds H → Parts.Chat.FaultExpiry l →
  (∀ {p x}, Parts.Chat.ChatWalkReach l ds p x → Parts.Chat.ChatWalkInv l ds H p x) →
  (∀ {p x y d}, Parts.Chat.ChatWalkReach l ds p x → ¬ RowStop l .chat (atPrefix l ds) x.machine →
    ¬ PipeReplyAt l x.machine d → (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] →
    Observed l x.machine d) →
  (∀ {p x}, Parts.Chat.ChatWalkReach l ds p x → ¬ RowStop l .chat (atPrefix l ds) x.machine →
    PendingReadOpen x.machine l.tid) →
  (∀ {p x}, Parts.Chat.ChatWalkReach l ds p x → ¬ RowStop l .chat (atPrefix l ds) x.machine →
    PendingCallAllowed x.machine l.tid) →
  ∀ {p x d}, (Parts.Chat.ChatWalkInv l ds H) p x → CallLegs.External d → Engine.step P x.machine d = .reject ∨
        ∃ f a y, d = .trigger f a ∧ (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] ∧
          ExpiryContinuation l (RowStop l .chat (atPrefix l ds)) y.machine (Parts.Chat.walkBudget l) := by
  intro l device ds H cut here exhausted calls restart fault strengthen observe reads pendingCalls
  let Inv := ChatWalkInv l ds H
  let S := Public.spec ((chatCosts l).toPublic l)
  let c := chatActivationAt l ds H
  let n := callsBudget Img.image "chat" S 0
  let stop := RowStop l .chat (atPrefix l ds)
  let B := walkBudget l
  have invStep {p x y d} (inv : Inv p x) (before : ¬ stop x.machine)
      (go : (linuxUserVM image instrs.knows).step x d = .next y [])
      (eff : PipeEffects l x.machine d y.machine) : Inv (p ++ [d]) y :=
    strengthen (.step inv.reach before go eff)
  have pipeRowOf {p x} (inv : Inv p x) : PipeRow l x.machine := by
    refine ⟨inv.phys.pipe, fun e pend => ?_⟩
    obtain ⟨r⟩ := inv.pipeRequest e pend
    exact ⟨r, device.transfer pend inv.phys.pipe inv.phys.safe inv.phys.kernel.pipeQuiet r⟩
  have obsOf : ∀ {p x y d}, Inv p x → ¬ stop x.machine →
      (linuxUserVM image instrs.knows).step x d = .next y [] → Observed l x.machine d :=
    fun {p x y d} inv before go => by
      by_cases atPipe : PipeReplyAt l x.machine d
      · cases d <;> try contradiction
        rename_i answers
        obtain ⟨e, pending⟩ := atPipe
        obtain ⟨r, returned⟩ := (pipeRowOf inv).effects (step_next go).1 e pending
        obtain ⟨_, _, completed, _, _, _, allowed, _⟩ := returned.completed
        exact ⟨by simpa [Composition.callAt, completed] using allowed, by simp [Composition.decodeAt]⟩
      · exact observe inv.reach before atPipe go
  have replyAdvOf : ∀ {p x a y}, Inv p x → ¬ stop x.machine →
      (linuxUserVM image instrs.knows).step x (.reply a) = .next y [] → Advance x.machine :=
    fun {p x a y} inv before go => by
      by_cases atPipe : ∃ e, PendingPipe l x.machine e
      · obtain ⟨e, pending⟩ := atPipe
        obtain ⟨_, turn⟩ := (pipeRowOf inv).pending e pending
        exact turn.advance
      · exact advanceOfProductive (step_next go).1 rfl
  have splitEnd {p x acc u} (inv : Inv p x)
      (run : Running x l.tid u)
      (endAt : CallsEnd (K := instrs.knows) image S c mainCaller l.tid ReplyHistory [] acc u) :
      (∃ o rs, ReturnThread image mainCaller o u ∧ Public.Normal c o rs) ∨
      (∃ E : ExpiryInvariant l stop, E.live x.machine 5) := by
    rcases endAt with (⟨F, o, rs, hf, last, st, fin, post, _⟩ | ⟨_, _, hexit, _⟩) |
      ⟨_, rs, hfault, _⟩
    · exact .inl ⟨o, rs, ⟨F, hf, last, st, fin⟩, post⟩
    · exact hexit.elim
    · exact .inr (faultRank inv.phys inv.agrees run hfault stop fault)
  have activeMove : ∀ {p x k acc}, Inv p x → ¬ stop x.machine →
      ScopedRankMayFault l S c mainCaller k acc x →
      (∃ E : ExpiryInvariant l stop, E.live x.machine 5) ∨
      (Advance x.machine ∧ ∀ d, NoOutsidePipeActions d → ¬ External d →
        Engine.step P x.machine d = .reject ∨
        (∃ tid, d = .schedule tid ∧ (linuxUserVM image instrs.knows).step x d = .next x []) ∨
        ∃ y, (linuxUserVM image instrs.knows).step x d = .next y [] ∧
          (armedCount y.machine.external ≤ armedCount x.machine.external) ∧
          (stop y.machine ∨
            ∃ j < k, ScopedRankMayFault l S c mainCaller j (replyAfter acc x.machine d) y)) := by
    intro p x k acc inv before rank
    cases rank with
    | @running steps _ _ u ag run alone suffix =>
      cases suffix with
      | stop endAt =>
        rcases splitEnd inv run endAt with ⟨o, rs, ret, post⟩ | hterm
        · right
          have tag : o.tag = some ⟨64, Llama2c.Main.LegPlans.Site.chat.pc⟩ :=
            post.returned.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64, pc⟩ : Value)) (chatEntryReturnWord cut here))
          have pop := Llama2c.Main.LegPlans.Site.chat.ret (outer := []) tag
          have inst := ret.step.trans pop
          obtain ⟨_, enabled, _⟩ := instrs.run_step inst ag run {}
          refine ⟨advanceOfProductive (step_next enabled).1 rfl, fun d passive other => ?_⟩
          rcases ag.lone_running instrs run alone inst d with rej | ⟨rfl, sched⟩ |
            ⟨i, y, rfl, go, hr, ha, ho, same⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact .inl (step_reject.mp rej)
          · exact .inr (.inl ⟨_, rfl, sched⟩)
          · have invY := invStep inv before go ((pipeRowOf inv).effects (step_next go).1)
            have r := invY.ledger.atMainReturn cut hr post ha invY.phys invY.exhausted invY.machine
            exact .inr (.inr ⟨y, go, by simp only [armedCount, armedTimers, same.openFiles, Nat.le_refl], .inl r.1⟩)
          all_goals first | exact (other trivial).elim | exact passive.elim
        · exact .inl hterm
      | step inst tail =>
        right
        obtain ⟨_, enabled, _⟩ := instrs.run_step inst ag run {}
        refine ⟨advanceOfProductive (step_next enabled).1 rfl, fun d passive other => ?_⟩
        rcases ag.lone_running instrs run alone inst d with rej | ⟨rfl, sched⟩ |
          ⟨i, y, rfl, go, hr, ha, ho, same⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact .inl (step_reject.mp rej)
        · exact .inr (.inl ⟨_, rfl, sched⟩)
        · exact .inr (.inr ⟨y, go, by simp only [armedCount, armedTimers, same.openFiles, Nat.le_refl], .inr ⟨_, Nat.lt_succ_self _, .running ha hr ho tail⟩⟩)
        all_goals first | exact (other trivial).elim | exact passive.elim
      | @call m _ _ args store f fn site' cont frames pred keep inst sys ready every tail =>
        right
        obtain ⟨_, enabled, _⟩ := ag.run_call instrs run inst sys {}
        refine ⟨advanceOfProductive (step_next enabled).1 rfl, fun d passive other => ?_⟩
        rcases ag.lone_call instrs run alone inst sys d with rej | ⟨rfl, sched⟩ |
          ⟨i, y, rfl, go, ha, ho, phase, regs, pending, number, values⟩ |
          ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact .inl (step_reject.mp rej)
        · exact .inr (.inl ⟨_, rfl, sched⟩)
        · obtain ⟨task, found, user⟩ := run.user
          have stored := ((ag.tasks l.tid _ run.position).user found user).2.2.2.2.2
          have atCall : CallAt instrs.lifting l.tid args fn f site' cont frames pred y regs x.machine.external :=
            ⟨ha, pending, number, values, ho, stored ▸ ready, phase⟩
          have hfiles : y.machine.external.openFiles = x.machine.external.openFiles := by
            obtain ⟨_, _, _, _, _, heq⟩ := phase
            rw [heq]; rfl
          exact .inr (.inr ⟨y, go, by simp only [armedCount, armedTimers, hfiles, Nat.le_refl], .inr ⟨m + 2, Nat.lt_succ_self _, .pending keep atCall every tail⟩⟩)
        all_goals first | exact (other trivial).elim | exact passive.elim
    | @pending m _ _ args fn f site' cont frames pred regs mem keep call every tail =>
      right
      obtain ⟨a₀, z₀, enabled⟩ := (every _ _ _ call).some
      refine ⟨replyAdvOf inv before enabled, fun d passive other => ?_⟩
      rcases call.pending.any call.agrees d with rej | ⟨rfl, sched⟩ | ⟨a, rfl⟩ |
        ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact .inl (step_reject.mp rej)
      · exact .inr (.inl ⟨_, rfl, sched⟩)
      · rcases (every _ _ _ call).every a with rej | ⟨z, u, go, run, solo, armed, _⟩
        · exact .inl (step_reject.mp rej)
        exact .inr (.inr ⟨z, go, armed,
          .inr ⟨m + 1, Nat.lt_succ_self _,
            .running (call.agrees.of_step instrs.runRule go) run solo (tail _ _ _ a z u call go run)⟩⟩)
      all_goals first | exact (other trivial).elim | exact passive.elim
  have expContOf : ∀ {p x k acc}, Inv p x →
      NativeReplies l ds (ds ++ p) acc → ScopedRankMayFault l S c mainCaller k acc x →
      k ≤ n + 1 → ExpiryContinuation l stop x.machine B := by
    intro p x k acc inv log rank hk
    -- Five ordinary steps cover a terminal store fault and its staged cleanup.
    let live (s : KernelState) (m : Nat) : Prop :=
      stop s ∨
      (∃ (tail : ExpiryInvariant l stop) (j : Nat), j ≤ m ∧ tail.live s j) ∨
      ∃ p' x' acc' ord, m = 5 + ord ∧ x'.machine = s ∧ Inv p' x' ∧
        NativeReplies l ds (ds ++ p') acc' ∧ ScopedRankMayFault l S c mainCaller ord acc' x'
    let E : ExpiryInvariant l stop := {
      live := live
      facts := by
        rintro _ _ (done_ | ⟨tail, _, _, held⟩ | ⟨_, _, _, _, rfl, rfl, inv, _, rank⟩) before
        · exact (before done_).elim
        · exact tail.facts held before
        have read := reads inv.reach before
        cases rank with
        | running ag run _ _ => exact StateFacts.of_running ag run
        | pending _ call _ _ =>
          exact StateFacts.of_pendingCall_reads call.pending read (pendingCalls inv.reach before)
      turn := by
        rintro s m (done_ | ⟨tail, j, hjm, hlive⟩ | ⟨p', x', acc', ord, rfl, rfl, inv', log', rnk'⟩)
        · exact .inl done_
        · rcases tail.turn hlive with done_ | ⟨hs, adv, steps⟩
          · exact .inl done_
          refine .inr ⟨hs, adv, fun d plain passive => ?_⟩
          have st := steps d plain passive
          by_cases rej : RejectExternal d = true
          · simpa only [ite_eq_left rej] using st
          rw [ite_eq_right rej] at st ⊢
          obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hjm
          exact st.extend (extra := extra) (fun _ i h => .inr (.inl ⟨tail, i, by omega, h⟩))
        by_cases hstop : stop x'.machine
        · exact .inl hstop
        rcases activeMove inv' hstop rnk' with ⟨tail, hlive⟩ | ⟨adv, mot⟩
        · rcases tail.turn hlive with done_ | ⟨hs, adv, steps⟩
          · exact .inl done_
          refine .inr ⟨hs, adv, fun d plain passive => ?_⟩
          have st := steps d plain passive
          by_cases rej : RejectExternal d = true
          · simpa only [ite_eq_left rej] using st
          rw [ite_eq_right rej] at st ⊢
          have hjle : 5 ≤ 5 + ord := by omega
          obtain ⟨extra, heq⟩ := Nat.exists_eq_add_of_le hjle
          rw [heq]
          exact st.extend (extra := extra) (fun _ i h => .inr (.inl ⟨tail, i, by omega, h⟩))
        · refine .inr ⟨inv'.phys.safe, adv, fun d nontrig passive => ?_⟩
          by_cases ext : RejectExternal d = true
          · rw [ite_eq_left ext]
            cases d <;> first | contradiction |
              exact engine_reap_noExternalZombie _ (inv'.phys.noExternalZombie) |
              exact engine_network_absent _ _ (inv'.phys.kernel.socketAbsent _)
          rw [ite_eq_right ext]
          have other : ¬ External d := by
            cases d <;> try exact id
            case trigger f a => exact (nontrig f a rfl).elim
            all_goals contradiction
          rcases mot d passive other with rej | ⟨tid, rfl, sched⟩ | ⟨y, go, _, done_ | ⟨j, lt, rnk''⟩⟩
          · simp [Step, rej]
          · have eff := (pipeRowOf inv').effects (step_next sched).1
            simp only [Step, (step_next sched).1, Ladder.exitStatus?, List.findSome?_nil,
              Option.isSome_none, Bool.false_eq_true, ite_false]
            exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt], .inl trivial,
              5 + ord,
              .inr (.inr ⟨p' ++ [.schedule tid], x', acc', ord, rfl, rfl,
                invStep inv' hstop sched eff,
                by simpa only [List.append_assoc, replyAfter] using log'.step (.schedule tid),
                rnk'⟩), by simp [Ladder.productive]⟩
          · have seen := obsOf inv' hstop go
            simp only [Step, (step_next go).1, Ladder.exitStatus?, List.findSome?_nil,
              Option.isSome_none, Bool.false_eq_true, ite_false]
            exact ⟨seen.1, seen.2, .inl trivial, 0, .inl done_,
              by have := unitProductive d; have := rnk'.positive; omega⟩
          · have seen := obsOf inv' hstop go
            have eff := (pipeRowOf inv').effects (step_next go).1
            have log'' := log'.step d
            rw [inv'.machine] at log''
            simp only [Step, (step_next go).1, Ladder.exitStatus?, List.findSome?_nil,
              Option.isSome_none, Bool.false_eq_true, ite_false]
            exact ⟨seen.1, seen.2, .inl trivial, 5 + j,
              .inr (.inr ⟨p' ++ [d], y, replyAfter acc' x'.machine d, j, rfl, rfl,
                invStep inv' hstop go eff,
                by simpa only [List.append_assoc] using log'', rnk''⟩),
              by have := unitProductive d; omega⟩
      count := by
        rintro s m d y es (done_ | ⟨tail, j, _, hlive⟩ | ⟨p', x', acc', ord, rfl, rfl, inv', log', rnk'⟩) plain go
        · exact chatRowStop_count done_ plain go
        · exact tail.count hlive plain go
        by_cases hstop : stop x'.machine
        · exact chatRowStop_count hstop plain go
        rcases activeMove inv' hstop rnk' with ⟨tail, hlive⟩ | ⟨_, mot⟩
        · exact tail.count hlive plain go
        by_cases ext : External d
        · have rej : Engine.step P x'.machine d = .reject := by
            cases d <;> try contradiction
            case trigger f a => exact (plain f a rfl).elim
            case reapExternal pid => exact engine_reap_noExternalZombie pid (inv'.phys.noExternalZombie)
            case network id ev => exact engine_network_absent id ev (inv'.phys.kernel.socketAbsent _)
          rw [rej] at go; contradiction
        rcases mot d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next go) ext with rej | ⟨_, rfl, sched⟩ | ⟨z, moved, count, _⟩
        · rw [rej] at go; contradiction
        · rw [(step_next sched).1] at go; cases go; exact Nat.le_refl _
        · rw [(step_next moved).1] at go; cases go
          exact count
      expiry := by
        rintro s m f a y (done_ | ⟨tail, j, hjm, hlive⟩ | ⟨p', x', acc', ord, rfl, rfl, inv', log', rnk'⟩) go
        · exact .inl (chatRowStop_trigger done_ go)
        · exact .inr (.inl ⟨tail, j, hjm, tail.expiry hlive go⟩)
        by_cases hstop : stop x'.machine
        · exact .inl (chatRowStop_trigger hstop go)
        rcases rnk'.agrees.trigger_every f a with rej | ⟨_, _, _, _, _, _, _, fired, _⟩
        · rw [step_reject.mp rej] at go; contradiction
        have eqn := (step_next fired).1
        rw [go] at eqn; cases eqn
        have eff := (pipeRowOf inv').effects (step_next fired).1
        exact .inr (.inr ⟨p' ++ [.trigger f a], _, acc', ord, rfl, rfl,
          invStep inv' hstop fired eff,
          by simpa only [List.append_assoc, replyAfter] using log'.step (.trigger f a),
          restart inv' hstop log' rnk' fired⟩)
    }
    have hab := inv.phys.kernel.armedBound
    change ExpiryContinuation l stop x.machine (5 + n + 1 + armedCount l.initial.external)
    exact ⟨E, 5 + k, .inr (.inr ⟨p, x, acc, k, rfl, rfl, inv, log, rank⟩), by omega⟩
  intro p x d inv ext
  rcases inv.progress with stopped | ⟨k, acc, hk, log, rank⟩
  · exact chatRowStop_external (by unfold walkBudget; omega) stopped inv.agrees ext
  by_cases hstop : stop x.machine
  · exact chatRowStop_external (by unfold walkBudget; omega) hstop inv.agrees ext
  cases d with
  | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid inv.phys.noExternalZombie)
  | network id ev => exact .inl (engine_network_absent id ev (inv.phys.kernel.socketAbsent id))
  | trigger f a =>
    rcases inv.agrees.trigger_every f a with rej | ⟨_, _, _, _, _, _, _, fired, _⟩
    · exact .inl (step_reject.mp rej)
    have invY := invStep inv hstop fired ((pipeRowOf inv).effects (step_next fired).1)
    exact .inr ⟨f, a, _, rfl, fired, expContOf invY
      (by simpa only [List.append_assoc, replyAfter] using log.step (.trigger f a))
      (restart inv hstop log rank fired) hk⟩
  | _ => contradiction

end ProvableZdr.Llama2c.Parts.Chat

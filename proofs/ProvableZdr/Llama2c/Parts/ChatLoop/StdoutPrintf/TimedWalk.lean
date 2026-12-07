import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Replay
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Dispatch

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img ScratchDepth.Interior

/-- Move a finite initial expiry history to the end of the nominal walk.
    Ordinary instructions preserve open-file descriptions, so the same timer
    identities and deadlines witness the endpoint's history. -/
private theorem retimeWalk {t u n m} (walk : LocalExpiry.Walk image n t u)
    (elapsed : TimersExpired t.cursor.store m) :
    ∃ z, TimersExpired u.cursor.store z ∧ StepsN image n (t.withStore m) (u.withStore z) := by
  generalize eq : t.cursor.store = initial at elapsed
  induction elapsed generalizing t u with
  | refl =>
    exact ⟨u.cursor.store, .refl _, by
      rw [Thread.withStore_eq_self eq, Thread.withStore_eq_self rfl]
      exact walk.steps⟩
  | @expire initial _ f opened s dl tm found target armed rest ih =>
    subst initial
    have shifted := walk.expire f s dl tm
    obtain ⟨z, later, steps⟩ := ih shifted rfl
    have kept := congrArg KernelData.openFiles (stepsN_store walk.steps)
    have files : u.cursor.store.openFiles = t.cursor.store.openFiles := kept
    exact ⟨z, .expire tm (files ▸ found) target armed later, steps⟩

private theorem filesBefore {m k} (time : TimersExpired m k) (apart : Basic.Space.FilesApart k) :
    Basic.Space.FilesApart m := by
  have view : Memory.space k = Memory.space m := congrArg (·.getD {}) time.memory.1
  have files := (expiredFileFrame time).1
  intro addr mp pg mapped wr bk
  exact files ▸ apart addr mp pg (view ▸ mapped) wr bk

/-- A pure prefix may start after earlier timers elapsed in the format scan.
    Continue at its retimed endpoint with a single history from the original
    writer entry to the stored operands of the next call. -/
theorem followTimedSteps {l ds J visits p x t u n st entry rs dest}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs) (walk : StepsN image n t u)
    (member : t.fn ∈ functions) (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label)
    (frames : Frames t.stack) (stack : ChatStack st)
    (time : TimersExpired t.cursor.store x.machine.external)
    (run : Running x l.tid ((t.withStore x.machine.external).withStack (t.stack ++ st)))
    (next : ∀ {q y}, Cursor l ds J visits q y → NativeReplies l entry (ds ++ q) rs →
      TimersExpired u.cursor.store y.machine.external →
      Running y l.tid ((u.withStack (u.stack ++ st)).withStore y.machine.external) →
      Chunk .output l ds J visits dest q y) :
    Chunk .output l ds J visits dest p x := by
  have pos := (running_relation cur.agrees run).boundary
  have walks := formatterExpiryWalk (outer := st) walk pos member reach frames
    (filesBefore time cur.phys.kernel.filesApart)
  obtain ⟨z, elapsed, shifted⟩ := retimeWalk walks.1 time
  apply followSteps pure cur log shifted member reach frames stack run
  intro q y here records last actual
  exact next here records (transTime elapsed last) actual

private theorem returnedThread {u o} (done_ : Thread.step image u = .done o) :
    ReturnThread image [] o u := by
  obtain ⟨F, found⟩ := Thread.step_func done_ (by simp)
  by_cases inside : u.index + 1 < (F.counts u.label).length
  · rw [Thread.step_inside found inside] at done_
    split at done_ <;> contradiction
  · rw [Thread.step_last found inside] at done_
    obtain ⟨empty, transfer⟩ := Thread.transfer_eq_done done_
    exact ⟨F, found, inside, empty, transfer⟩

/-- Execute an independently checked leaf starting from a retimed native
    entry. Its result names the output before any of the initial or later
    timer expiries. -/
theorem finishTimed {l ds J visits p x t st entry rs dest B o}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs) (exec : ExecWithin image B t o)
    (member : t.fn ∈ functions) (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label)
    (empty : t.stack = []) (stack : ChatStack st) (time : TimersExpired t.cursor.store x.machine.external)
    (run : Running x l.tid ((t.withStore x.machine.external).withStack st))
    (accept : ∀ m, TimersExpired o.store m → ∃ v, Thread.ret image st {o with store := m} = .next v)
    (next : ∀ {q y u}, Cursor l ds J visits q y → NativeReplies l entry (ds ++ q) rs →
      TimersExpired o.store y.machine.external →
      Thread.ret image st {o with store := y.machine.external} = .next u →
      Running y l.tid u → dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨n, u, bound, steps, done_⟩ := exec
  have full : Running x l.tid ((t.withStore x.machine.external).withStack (t.stack ++ st)) := by
    simpa only [empty, List.nil_append] using run
  obtain ⟨w, loc⟩ := formatterExpiryWalk (outer := st) steps (running_relation cur.agrees full).boundary
    member reach (by rw [empty]; simp [Frames]) (filesBefore time cur.phys.kernel.filesApart)
  obtain ⟨z, elapsed, shifted⟩ := retimeWalk w time
  obtain ⟨k, later, out⟩ := CallReturn.returnedAfterExpiries (returnedThread done_) loc elapsed
  have e : ExecWithin image B (t.withStore x.machine.external) {o with store := k} :=
    ⟨n, _, bound, shifted, out.step⟩
  obtain ⟨v, ret⟩ := accept k later
  apply finishPureEnd pure cur log e member reach empty stack run ret
  intro q y u here records endTime returned running
  exact next here records (transTime later endTime) returned running

/-- The fitting branch discharges the renderer's native call obligation even
    when the preceding scan has delivered timers. -/
theorem fittingRunner {l ds J c} (pure : PureTransport l ds) (room : Fwritex.FittingRoom c) :
    WriteActionRunner l ds J c "__fwritex"
      ((Output.Direction.pureFileWithTimers Fwritex.fittingSpec Call.args (fun a => (Fwritex.count a).toNat)).post c) := by
  intro visits p x st t cur stack elapsed en run _ accept
  obtain ⟨a, o, start, path, post⟩ := Fwritex.fittingWithin c c.args c.mem ⟨⟨rfl, rfl⟩, room⟩
  obtain ⟨F, body, found, block, rfl⟩ := Thread.enterFn_eq_some start
  have df := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen found block path
  have timed := Llama2c.Main.Exit.enterOn start x.machine.external
  rw [Thread.enterFn_stack (stack := []) st, timed] at en
  cases Option.some.inj en
  apply finishTimed pure cur (entry := ds ++ p) .start path (by decide : "__fwritex" ∈ functions)
    (by trivial) rfl stack elapsed run
  · exact fun m h => accept {o with store := m} [] ⟨rfl, df, o, post, rfl, h⟩
  · intro q y u here records time ret running
    exact ⟨{o with store := y.machine.external}, [], u, records, ⟨rfl, df, o, post, rfl, time⟩, ret, running, here⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

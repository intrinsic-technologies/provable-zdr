import ProvableZdr.Llama2c.Parts.ChatNative

namespace ProvableZdr.Llama2c.Parts.Chat
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop ScratchDepth.Interior

/-- One native post and one paid return heap for the same output. -/
structure ChatClosed (l : Launch) (row q : List Decision) (r : ChatRoot)
    (out : Public.Out) (rs : Public.Replies) (J : HeapState) : Prop where
  paid : ChatPaid l row q J (r.site.afterFixed r.visits) (r.site.afterVisits r.visits)
  trace : HeapTrace r.call.call.mem.current replyRule rs
  store : out.store = (atPrefix l q).external
  post : HeapPost r.call out J (if r.site.request.isSome then stackScratch else freeScratch) r.site.request
  memory : if r.site.request.isSome then BytesKept r.call.call.mem out.store r.call.H.allocs ∧
      ((word out.values 0 = 0 ∧ J.allocs = r.call.H.allocs) ∨
        NewAlloc r.call.E out.store r.call.H J (word out.values 0) (word r.call.call.args 7).toNat)
    else J.allocs = r.call.H.allocs.filter (·.1 != word r.call.call.args 7) ∧
      BytesKept r.call.call.mem out.store J.allocs

def StartBody (l : Launch) (row : List Decision) : Prop :=
  ∀ r : ChatRoot, r.Admitted l row →
    ChatBody l row r.invocation.key.entry r.invocation.start r []

def TravelBody (l : Launch) (row : List Decision) : Prop :=
  ∀ {q x r active d y}, ChatBody l row q x r active → ¬ Llama2c.Main.BuildTokenizerSampler.publicAt l q →
    ¬ AllocatorRetDecision l r.invocation.stack x d →
    (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] →
    ChatBody l row (q ++ [d]) y r active

def PushBody (l : Launch) (row : List Decision) : Prop :=
  ∀ {q x r active d y}, ChatBody l row q x r active → Llama2c.Main.BuildTokenizerSampler.publicAt l q →
    ¬ AllocatorRetDecision l r.invocation.stack x d →
    (linuxUserVM Img.image Img.instrs.knows).step x d = .next y [] →
    ∃ a : HeapInvocation, a.key.entry = q ∧ a.start = x ∧ a.Live l q x ∧
      (∀ t : InvocationReturn, t.call = a → t.First l → t.Physical l) ∧
      (a.key.request = some 57 → ChatPages l q 511) ∧ ChatBody l row (q ++ [d]) y r (a :: active)

def CloseBody (l : Launch) (row : List Decision) : Prop :=
  ∀ {q x r active u out i y}, ChatBody l row q x r active →
    Running x l.tid u → ReturnThread Img.image r.invocation.stack out u →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    ∃ rs J, NativeReplies l r.invocation.key.entry q rs ∧ ChatClosed l row (q ++ [.run i]) r out rs J

def BodyLedger (l : Launch) (row : List Decision) (H : HeapState) : Prop :=
  ∀ {p x r active}, ChatBody l row (row ++ p) x r active → ChatWalkLedger l row H p x

/-- The free and cleanup unmaps and the replacing mmap guard use the
    region selected by this invocation. Neither targets the ELF header page. -/
def AllocatorHeaderOutside (l : Launch) (row : List Decision) : Prop :=
  ∀ {r : ChatRoot} {q x task e}, r.Admitted l row →
    AllocatorInterior l Img.instrs r.invocation.key.entry r.invocation.start r.invocation.stack q x →
    x.machine.external.task? l.tid = some task → task.phase = .syscall e →
    let raw := Engine.syscallArguments e.context
    let nr := e.context.get .rax &&& 0xffffffff
    (nr = Syscalls.Memory.Munmap.number ∨
      nr = Syscalls.Memory.Mmap.number ∧ (Syscalls.Memory.Mmap.Arguments.decode raw).replaces = true) →
    Basic.Space.Outside (raw.arg1.toNat / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount raw.arg2) 0x400000

/-- Low pages at every decision prefix before this invocation's RET, and in
    the raw kernel returned by brk or mmap before the VM changes task phase. -/
def AllocatorLowPages (l : Launch) (row : List Decision) : Prop :=
  ∀ {r : ChatRoot} {q x}, r.Admitted l row →
    AllocatorInterior l Img.instrs r.invocation.key.entry r.invocation.start r.invocation.stack q x →
    LaunchState.LowPages (Memory.space x.machine.external) ∧
      ∀ {task e}, x.machine.external.task? l.tid = some task → task.phase = .syscall e →
        let nr := e.context.get .rax &&& 0xffffffff
        nr = Syscalls.Memory.Brk.number ∨ nr = Syscalls.Memory.Mmap.number →
        ∀ answers val dest, Syscalls.execute x.machine.external nr (Engine.syscallArguments e.context)
          answers profileCpu = .ok ⟨.returns val, dest, []⟩ → LaunchState.LowPages (Memory.space dest)

def BodyRequests (l : Launch) (row : List Decision) : Prop :=
  ∀ {q x r active}, ChatBody l row q x r active → ChatRequests l x

def BodyUser (l : Launch) (row : List Decision) : Prop :=
  ∀ {q x r active}, ChatBody l row q x r active → ChatDecode l x ∧ ChatWrites l x ∧ ChatReplay l row x

def TailPoint (l : Launch) (row : List Decision) (H : HeapState)
    (point : ChatPred := ChatPoint l row H) : Prop :=
  ∀ {p x r active u out i y rs J}, ChatBody l row (row ++ p) x r active → r.site = .tail →
    Running x l.tid u → ReturnThread Img.image r.invocation.stack out u →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out []) →
    ChatClosed l row ((row ++ p) ++ [.run i]) r out rs J →
    point (p ++ [.run i]) y ∧
      ∃ t sorted, Public.MainFrame (heapEnv l) l.ports.model 0x418078 J out t sorted

/-- Reassemble the public post before the tail owner and the free post leave scope. -/
theorem ChatClosed.tailNormal {l row q r out rs J H t sorted}
    (closed : ChatClosed l row q r out rs J) (admits : r.Admitted l row) (tail : r.site = .tail)
    (frame : Public.MainFrame (heapEnv l) l.ports.model 0x418078 J out t sorted) :
    Public.Normal (chatActivationAt l row H) out rs := by
  obtain ⟨owner, _, keep, tp⟩ := admits.tail tail
  obtain ⟨v, tokens, epilogue, allocated, _⟩ := owner.frame
  let c : HeapCall := ⟨r.call.call, heapEnv l, r.call.H, 0x418078, chatFinalKeep (atPrefix l row)⟩
  have callEq : r.call = c := by
    change r.call = ⟨r.call.call, _, r.call.H, _, _⟩
    rw [← admits.env, ← tp, ← keep]
  have hp : HeapPost c out J freeScratch none := by
    rw [← callEq]
    simpa only [tail, ChatCallSite.request, Option.isSome, Bool.false_eq_true, ite_false] using closed.post
  have mem := closed.memory
  simp only [tail, ChatCallSite.request, Option.isSome, Bool.false_eq_true, ite_false] at mem
  have streams := chatFinalKeep_streams (atPrefix l row)
  have spent := Output.Epilogue.spentAfterHeap l hp (streams _ (by decide)) (streams _ (by decide))
  have bounded : Loop.pipeSpent l out.store ≤ Spec.Llama2c.outMax := by
    rw [spent]
    exact owner.stdio.budget
  have input : Public.RemainingAtFree l c := Public.RemainingAtFree.ofWindow
    owner.stdio.input owner.stdio.staticIn (chatFinalKeep_stdinBuf _)
  exact ⟨epilogue.returned hp.returns, closed.trace.allowed, bounded,
    input.afterFree hp (streams _ (by decide)), r.call.call, r.call.H, tokens, [], rs, J, t, sorted,
    rfl, allocated, epilogue.arg, closed.trace, hp, mem.1, mem.2, frame,
    owner.persistent, owner.stdio, owner.owner.inv, epilogue.stack⟩

theorem TailPoint.withNormal {l row H} (tailPoint : TailPoint l row H) :
    TailPoint l row H (ChatReachedPoint l row H) := by
  intro p x r active u out i y rs J body tail run ret go back closed
  obtain ⟨point, t, sorted, frame⟩ := tailPoint body tail run ret go back closed
  exact ⟨⟨point, fun _ => ⟨out, rs, back, closed.tailNormal body.admitted tail frame⟩⟩,
    t, sorted, frame⟩

/-- The caller resumes only after the first RET for this recorded stack.
    Internal RETs, including memcpy/get_meta, remain in the same body. -/
def AllocSlice (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {r : ChatRoot} {p x} (next : ChatPred), r.Admitted l ds →
    r.invocation.key.entry = ds ++ p → r.invocation.start = x →
    (∀ {p' z active u out i y rs J}, ChatBody l ds (ds ++ p') z r active →
      Running z l.tid u → ReturnThread Img.image r.invocation.stack out u →
      (linuxUserVM Img.image Img.instrs.knows).step z (.run i) = .next y [] →
      NativeReplies l r.invocation.key.entry (ds ++ p') rs →
      ChatClosed l ds ((ds ++ p') ++ [.run i]) r out rs J → next (p' ++ [.run i]) y) →
    ChatSlice l ds (ChatReachedPoint l ds H) next p x

theorem allocSliceOf {l ds H} (start : StartBody l ds) (travel : TravelBody l ds)
    (push : PushBody l ds) (close : CloseBody l ds) (ledger : BodyLedger l ds H)
    (request : BodyRequests l ds) (user : BodyUser l ds) : AllocSlice l ds H := by
  intro r p x next admits entry atX resume
  refine ⟨fun q z => ∃ active, ChatBody l ds (ds ++ q) z r active,
    ⟨[], entry ▸ atX ▸ start r admits⟩, ?_⟩
  rintro q z ⟨active, body⟩
  have point : ChatPoint l ds H q z :=
    ⟨ledger body, request body, (user body).1, (user body).2.1, (user body).2.2, .inr ⟨r, active, body⟩⟩
  refine ⟨⟨point, ?_⟩, ?_⟩
  · rintro ⟨out, back⟩
    obtain ⟨inv, tid, _, _, states⟩ := body.walked
    rw [← tid] at back
    cases (states body.inside).1 with
    | user _ running _ _ _ _ active _ =>
      have member := active.member
      rw [running.thread_eq back] at member
      exact False.elim ((by decide : "main" ∉ allocatorNames) member)
    | pending _ _ call _ _ _ _ => cases call.pending.position.symm.trans back.position
  · intro d y _ go _
    by_cases ret : AllocatorRetDecision l r.invocation.stack z d
    · obtain ⟨i,u,out,rfl,run,returned⟩ := ret
      obtain ⟨rs,J,history,closed⟩ := close body run returned go
      exact .inr (resume body run returned go history closed)
    · apply Or.inl
      by_cases entryPC : Llama2c.Main.BuildTokenizerSampler.publicAt l (ds ++ q)
      · obtain ⟨a, _, _, _, _, _, updated⟩ := push body entryPC ret go
        exact ⟨a :: active, by simpa only [List.append_assoc] using updated⟩
      · exact ⟨active, by simpa only [List.append_assoc] using travel body entryPC ret go⟩

/-- Expiry of a represented terminal cursor, with its original reply history. -/
def FaultExpiry (l : Launch) : Prop :=
  ∀ {u : Thread KernelData} {rs}, ExpiryLocal Img.code u.cursor.body →
    u.cursor.store.current = some l.tid → LaunchState.LowPages (Memory.space u.cursor.store) →
    ChatFault l Img.instrs.knows l.tid u rs →
    ∀ file st dl tm, ChatFault l Img.instrs.knows l.tid
      (u.withStore (expiredKernel u.cursor.store file st dl tm)) rs

def RankExpiry (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {p x y k acc file answers}, ChatWalkInv l ds H p x →
    ¬ RowStop l .chat (atPrefix l ds) x.machine → NativeReplies l ds (ds ++ p) acc →
    Musl.Stdio.Interior.ScopedRankMayFault l (Public.spec ((chatCosts l).toPublic l))
      (chatActivationAt l ds H) mainCaller k acc x →
    (linuxUserVM Img.image Img.instrs.knows).step x (.trigger file answers) = .next y [] →
    Musl.Stdio.Interior.ScopedRankMayFault l (Public.spec ((chatCosts l).toPublic l))
      (chatActivationAt l ds H) mainCaller k acc y

end ProvableZdr.Llama2c.Parts.Chat

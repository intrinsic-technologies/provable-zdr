import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectVsock

/-! # Boot ledger: the kernel walk of PID 1's `connect` (42)

`connect_exec_end`: the first run of `Connect.execute` on an AF_VSOCK descriptor whose address
bytes lie in mapped pages never asks for a stack growth, and either returns an errno having
changed nothing, or reaches `Vsock.connect` on the descriptor's socket with the 16 bytes read. -/

namespace ProvableZdr.Gate.Proof.Boot.K2c
set_option linter.unusedSimpArgs false
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket

/-- A stop that is not the internal stack-growth retry. -/
def NotGrew (e : Stop) : Prop := ∀ sid start count rest, e ≠ .input (.grewStack sid start count rest)

theorem notGrew_of {α} {m : SysM α} (ng : Files.NoGrowth m) {c : Context} {e : Stop}
    (h : m.run c = .error e) : NotGrew e :=
  fun sid st n rest eq => ng c sid st n rest (eq ▸ h)

theorem bind_cases {α β : Type} {a : SysM α} {f : α → SysM β} {c : Context} {r : Except Stop (β × Context)}
    (ran : (a >>= f).run c = r) :
    (∃ e, a.run c = .error e ∧ r = .error e) ∨ (∃ x mid, a.run c = .ok (x, mid) ∧ (f x).run mid = r) := by
  rw [StateT.run_bind] at ran
  cases first : a.run c with
  | error e => rw [first] at ran; exact .inl ⟨e, rfl, ran.symm⟩
  | ok pair => rw [first] at ran; exact .inr ⟨pair.1, pair.2, rfl, ran⟩

set_option hygiene false in
local macro "ng_step2" : tactic => `(tactic|
  (try dsimp only) <;> first
  | exact Files.NoGrowth.answer
  | exact Files.NoGrowth.get
  | exact Files.NoGrowth.missing
  | exact Files.NoGrowth.invalid
  | apply Files.NoGrowth.gap
  | apply Files.NoGrowth.invariant
  | apply Files.NoGrowth.pure
  | apply ng_modify
  | apply ng_errAns
  | apply ng_task
  | apply Files.NoGrowth.branch
  | refine Files.NoGrowth.dependent (fun _ => ?_) (fun _ => ?_)
  | refine Files.NoGrowth.bind ?_ (fun _ => ?_)
  | (split))

theorem ng_open (fd : BitVec 32) : Files.NoGrowth (Files.openDescription? fd) := by
  unfold Files.openDescription? getFileTable Files.descriptorContext?
  repeat' ng_step2

/-- The descriptor lookup. -/
theorem open_desc {ctx c : Context} {fd : BitVec 32} {x : Option (OpenFileId × OpenFile)}
    (ran : (Files.openDescription? fd).run ctx = .ok (x, c)) :
    c = ctx ∧ ∀ fid o, x = some (fid, o) → ∃ table desc,
        ctx.kernel.currentFileTable? = some table ∧ table.descriptors.get? fd.toNat = some desc ∧
        desc.openFileId = fid ∧ ctx.kernel.openFiles.openFiles.get? fid = some o := by
  unfold Files.openDescription? at ran
  obtain ⟨g, c1, hg, ran⟩ := bind_ok' ran
  cases hg
  obtain ⟨table, c2, ht, ran⟩ := bind_ok' ran
  unfold getFileTable at ht
  obtain ⟨g2, c3, hg2, ht⟩ := bind_ok' ht
  cases hg2
  cases tab : ctx.kernel.currentFileTable? with
  | none => simp [tab] at ht; cases ht
  | some tb =>
    simp only [tab] at ht
    cases ht
    obtain ⟨dc, c4, hd, ran⟩ := bind_ok' ran
    unfold Files.descriptorContext? at hd
    split at hd
    · cases hd
      cases ran
      exact ⟨rfl, fun _ _ h => by cases h⟩
    · rename_i entry present
      split at hd
      · cases hd; cases ran; exact ⟨rfl, fun _ _ h => by cases h⟩
      · rename_i opened openPresent
        cases hd
        dsimp only at ran
        split at ran
        · cases ran; exact ⟨rfl, fun _ _ h => by cases h⟩
        · cases ran
          refine ⟨rfl, fun fid o h => ?_⟩
          cases h
          exact ⟨_, entry, rfl, present, rfl, openPresent⟩

/-- A check of `n` bytes whose pages are all mapped never grows a stack. -/
theorem access_mapped {ctx : Context} {t : Task} {sp : AddressSpace} {a n : Nat}
    (curT : ctx.kernel.currentTask? = some t) (spT : ctx.kernel.space? t.space = some sp)
    (mapped : ∀ j < n, sp.mappings.contains ((a + j) / BackingStore.pageSize) = true) :
    (checkUserAccess .read a n).run ctx = .ok ((), ctx) ∨
      ∃ e, (checkUserAccess .read a n).run ctx = .error e ∧ NotGrew e := by
  have outcome : StackGrowth.accessOutcome ctx.kernel t.space ((ctx.kernel.limits? t).getD {})
      .read a n = .notStack := by
    unfold StackGrowth.accessOutcome
    simp only [spT]
    split
    · rename_i short
      unfold StackGrowth.outcome
      rw [spT]
      simp only [mapped _ short, ite_true]
    · rfl
  unfold checkUserAccess checkUserAccessFor
  simp only [StateT.run_bind, StateT.run_get, pure_bind, curT]
  split
  · right
    exact ⟨_, rfl, fun _ _ _ _ h => by cases h⟩
  · left
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
    simp only [StateT.run_bind, StateT.run_get, pure_bind, spT, outcome]
    split <;> rfl

theorem ng_space : Files.NoGrowth getAddressSpace := by
  intro c sid st n rest h
  unfold getAddressSpace at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h <;> cases h

theorem ng_succeeds (e : Errno) : Files.NoGrowth (readSucceedsOr e) := by
  unfold readSucceedsOr
  repeat' ng_step2

theorem readAnswer_ctx {c c' : Context} {a : Answer} (h : readAnswer.run c = .ok (a, c')) :
    c' = { c with answers := c'.answers } := by
  unfold readAnswer at h
  obtain ⟨g, c1, hg, h⟩ := bind_ok' h
  cases hg
  split at h
  · cases h
  · obtain ⟨u, c2, hs, h⟩ := bind_ok' h
    cases hs
    cases h
    rfl

theorem succeeds_ctx {c c' : Context} {e : Errno} {ok : Bool} (h : (readSucceedsOr e).run c = .ok (ok, c')) :
    c' = { c with answers := c'.answers } := by
  unfold readSucceedsOr at h
  obtain ⟨a, c1, h1, h⟩ := bind_ok' h
  have e1 := readAnswer_ctx h1
  split at h
  · cases h; exact e1
  · cases h

/-- The read of the 16 address bytes. -/
theorem read_user {ctx c : Context} {t : Task} {sp : AddressSpace} {addr : BitVec 64}
    {b : Option (List UInt8)}
    (curT : ctx.kernel.currentTask? = some t) (spT : ctx.kernel.space? t.space = some sp)
    (mapped : ∀ j < 16, sp.mappings.contains ((addr.toNat + j) / BackingStore.pageSize) = true)
    (ran : (readUserBytes addr 16).run ctx = .ok (b, c)) :
    c = { ctx with answers := c.answers } ∧
      ∀ bytes, b = some bytes → sp.readBytes ctx.kernel.backing addr.toNat 16 = some bytes := by
  have cs : ctx.kernel.currentSpace? = some sp := by simp [KernelData.currentSpace?, curT, spT]
  unfold readUserBytes at ran
  obtain ⟨u, c1, h1, ran⟩ := bind_ok' ran
  have e1 : c1 = ctx := by
    rcases access_mapped curT spT mapped with ok | ⟨e, err, _⟩
    · rw [ok] at h1; cases h1; rfl
    · rw [err] at h1; cases h1
  rw [e1] at ran
  simp only [show ((16:Nat) == 0) = false from rfl, Bool.false_eq_true, ite_false] at ran
  obtain ⟨g, c2, h2, ran⟩ := bind_ok' ran
  cases h2
  obtain ⟨space, c3, h3, ran⟩ := bind_ok' ran
  have e3 : space = sp ∧ c3 = ctx := by
    unfold getAddressSpace at h3
    simp only [StateT.run_bind, StateT.run_get, pure_bind, cs] at h3
    cases h3; exact ⟨rfl, rfl⟩
  rw [e3.1, e3.2] at ran
  try dsimp only at ran
  split at ran
  · rename_i bytes got
    obtain ⟨ok, c4, h4, ran⟩ := bind_ok' ran
    have e4 := succeeds_ctx h4
    rw [e4] at ran
    split at ran <;> cases ran
    · exact ⟨rfl, fun _ h => by cases h⟩
    · refine ⟨rfl, fun _ h => ?_⟩
      cases h
      split at got
      · exact got
      · cases got
  · cases ran
    exact ⟨rfl, fun _ h => by cases h⟩

theorem read_user_ng {ctx : Context} {t : Task} {sp : AddressSpace} {addr : BitVec 64} {e : Stop}
    (curT : ctx.kernel.currentTask? = some t) (spT : ctx.kernel.space? t.space = some sp)
    (mapped : ∀ j < 16, sp.mappings.contains ((addr.toNat + j) / BackingStore.pageSize) = true)
    (ran : (readUserBytes addr 16).run ctx = .error e) : NotGrew e := by
  unfold readUserBytes at ran
  rcases bind_cases ran with ⟨e1, h1, eq⟩ | ⟨u, c1, h1, ran⟩
  · cases eq
    rcases access_mapped curT spT mapped with ok | ⟨e2, err, ng⟩
    · rw [ok] at h1; cases h1
    · rw [err] at h1; cases h1; exact ng
  · refine notGrew_of ?_ ran
    repeat' first | apply ng_space | apply ng_succeeds | ng_step2

theorem ng_socketFromFile (f : OpenFile) : Files.NoGrowth (socketFromFile f) := by
  unfold socketFromFile
  repeat' ng_step2

/-- A target that tests as socket `id` is that socket. -/
theorem socket_of_testSocket {t : OpenTarget} {id : SocketId} (h : t.testSocket = .is id) :
    t = .socket id := by
  cases t <;> first | (cases h; rfl) | cases h | simp_all [OpenTarget.testSocket]

theorem socketFromFile_eq {ctx c : Context} {f : OpenFile} {x}
    (ran : (socketFromFile f).run ctx = .ok (x, c)) :
    c = ctx ∧ ∀ id sock, x = .ok (id, sock) → f.target = .socket id ∧ ctx.kernel.socket? id = some sock := by
  unfold socketFromFile at ran
  split at ran
  · rename_i id test
    obtain ⟨g, c1, hg, ran⟩ := bind_ok' ran
    cases hg
    split at ran
    · rename_i sock got
      cases ran
      exact ⟨rfl, fun _ _ h => by cases h; exact ⟨socket_of_testSocket test, got⟩⟩
    · cases ran
  · cases ran
  · cases ran
    exact ⟨rfl, fun _ _ h => by cases h⟩

/-- How the first run of `Connect.execute` ends. -/
inductive ExecEnd (ctx : Context) (fd : BitVec 32) (addr : BitVec 64) (sp : AddressSpace)
    (task : Task) (entry : SyscallEntry) : Outcome → Context → Prop
  | early (e : Errno) (c : Context) (kernel : c.kernel = ctx.kernel) (events : c.events = ctx.events) :
      ExecEnd ctx fd addr sp task entry (.returns e.result) c
  | vsock (fid : OpenFileId) (opened : OpenFile) (id : SocketId) (bytes : List UInt8) (c0 : Context)
      {o : Outcome} {c : Context}
      (desc : ∃ table d, ctx.kernel.currentFileTable? = some table ∧ table.descriptors.get? fd.toNat = some d ∧
        d.openFileId = fid ∧ ctx.kernel.openFiles.openFiles.get? fid = some opened)
      (target : opened.target = .socket id)
      (read : sp.readBytes ctx.kernel.backing addr.toNat 16 = some bytes)
      (k0 : c0.kernel = ctx.kernel) (e0 : c0.events = ctx.events)
      (fin : ConnectEnd c0 id fid task entry bytes o c) :
      ExecEnd ctx fd addr sp task entry o c

theorem early_of {ctx c0 : Context} {fd addr sp task entry} {e : Errno} {r : Except Stop (Outcome × Context)}
    (h : (pure (Outcome.returns e.result) : SysM Outcome).run c0 = r)
    (k : c0.kernel = ctx.kernel) (ev : c0.events = ctx.events) :
    (∀ e', r = .error e' → NotGrew e') ∧
      (∀ o c, r = .ok (o, c) → ExecEnd ctx fd addr sp task entry o c) := by
  subst h
  refine ⟨fun _ h => (by cases h), fun o c h => ?_⟩
  cases h
  exact .early e c0 k ev

set_option hygiene false in
macro "connect_rest" : tactic => `(tactic| (
  rcases bind_cases ran with ⟨e4, h4, rfl⟩ | ⟨x4, c4, h4, ran⟩
  · exact ⟨fun e h => by cases h; exact notGrew_of (ng_socketFromFile _) h4, fun _ _ h => by cases h⟩
  obtain ⟨k4, sock4⟩ := socketFromFile_eq h4
  rw [k4] at ran
  split at ran
  · exact early_of ran rfl rfl
  rename_i id client
  obtain ⟨target, got⟩ := sock4 id client rfl
  obtain ⟨st, proto⟩ := vsock id client got
  simp only [proto] at ran
  refine ⟨fun e h => ?_, fun o c h => ?_⟩
  · subst h
    exact notGrew_of (vsock_connect_no_growth _ _ _ _ _ _) ran
  · subst h
    exact .vsock file opened id bytes _ ⟨table, d, tab, look, fidEq, opn⟩ target rb (by rfl) (by rfl)
      (vsock_connect_end (ran := ran) (by exact cur) (by exact row) ph quiet (by exact got) proto)))

theorem connect_exec_end {ctx : Context} {args : Connect.Arguments} {r : Except Stop (Outcome × Context)}
    {sp : AddressSpace} {task : Task} {entry : SyscallEntry}
    (cur : ctx.kernel.current = some pid1) (row : ctx.kernel.task? pid1 = some task)
    (ph : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (spT : ctx.kernel.space? task.space = some sp) (len : args.length = 16)
    (mapped : ∀ j < 16, sp.mappings.contains ((args.address.toNat + j) / BackingStore.pageSize) = true)
    (vsock : OnlyVsockSockets ctx.kernel)
    (ran : (Connect.execute args).run ctx = r) :
    (∀ e, r = .error e → NotGrew e) ∧
      (∀ o c, r = .ok (o, c) → ExecEnd ctx args.fd args.address sp task entry o c) := by
  have curT : ctx.kernel.currentTask? = some task := by simp [KernelData.currentTask?, cur, row]
  unfold Connect.execute at ran
  rcases bind_cases ran with ⟨e1, h1, rfl⟩ | ⟨x, c1, h1, ran⟩
  · exact ⟨fun e h => by cases h; exact notGrew_of (ng_open _) h1, fun _ _ h => by cases h⟩
  obtain ⟨e1, desc⟩ := open_desc h1
  rw [e1] at ran
  cases x with
  | none => exact early_of ran rfl rfl
  | some pair =>
  obtain ⟨file, opened⟩ := pair
  dsimp only at ran
  split at ran
  · rename_i bad
    exact absurd bad (by first | (rw [len]; decide) | (simp only [len]; decide) | simp [len])
  have l16 : args.length.toNat = 16 := by rw [len]; rfl
  rw [l16] at ran
  rcases bind_cases ran with ⟨e2, h2, rfl⟩ | ⟨b, c2, h2, ran⟩
  · exact ⟨fun e h => by cases h; exact read_user_ng curT spT mapped h2, fun _ _ h => by cases h⟩
  obtain ⟨k2, rd⟩ := read_user curT spT mapped h2
  rw [k2] at ran
  cases b with
  | none => exact early_of ran rfl rfl
  | some bytes =>
  have rb := rd bytes rfl
  dsimp only at ran
  obtain ⟨table, d, tab, look, fidEq, opn⟩ := desc file opened rfl
  split at ran
  · rcases bind_cases ran with ⟨e3, h3, rfl⟩ | ⟨a3, c3, h3, ran⟩
    · exact ⟨fun e h => by cases h; exact notGrew_of (ng_errAns _) h3, fun _ _ h => by cases h⟩
    rw [errAns_ctx h3] at ran
    split at ran
    · exact early_of ran rfl rfl
    connect_rest
  · connect_rest

end ProvableZdr.Gate.Proof.Boot.K2c

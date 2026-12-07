import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Land
import ProvableZdr.Llama2c.BuildTokenizer.Machine.NullCall

/-! The one reply of a NULL-destination `fread`.

Every end of `NullRead.spec` that records a reply records it through
`NullCallback.LoggedFrom`: the callback's `read`/`readv` with its descriptor,
buffer and length, made from the kernel data the callback activation's
`Source` describes. Re-deriving the kernel's `Environment` at the pending call
gives the exact `Syscalls.execute` equation of the accepted reply, which
`reply_lands` needs. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio Musl.Stdio.ReadFileVector Musl.Stdio.ReadRequest
open ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine FreadNull
open ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Mallocng.ScratchDepth.Interior

theorem data_noKvm {c k buf size pages raw out} {file : ReadFileVector.File c k}
    (d : ReadFile.Data file buf size pages raw out) (hkvm : NoKvm k) : NoKvm out := by
  cases d with
  | error _ => exact hkvm
  | copied n mid _ _ _ fr _ _ =>
    obtain ⟨b, rfl⟩ := fr.eq
    refine ⟨?_, hkvm.vms⟩
    intro id f hf
    change ({ k with backing := b }.openFiles.openFiles.insert file.file.entry.openFileId
      { file.file.openFile with offset := file.file.openFile.offset + n }).get? id = some f at hf
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hf
    split at hf
    · cases Option.some.inj hf
      intro obj h
      rw [file.file.targetIsFile] at h; cases h
    · exact hkvm.files id f (Std.TreeMap.get?_eq_getElem?.symm ▸ hf)

private theorem data_sockets {c k buf size pages raw out} {file : ReadFileVector.File c k}
    (d : ReadFile.Data file buf size pages raw out) : ∀ id, out.socket? id = k.socket? id := by
  cases d with
  | error _ => exact fun _ => rfl
  | copied _ _ _ _ _ fr _ _ =>
    obtain ⟨_, rfl⟩ := fr.eq
    exact fun _ => rfl

private theorem replyHistory_observed (rs : List (KernelState × Decision)) :
    callsObserved ReplyHistory rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simpa only [callsObserved, List.flatMap_cons, ReplyHistory, List.singleton_append] using
      congrArg (List.cons r) ih

/-- Every end of the NULL-destination read records either no reply or exactly
    the callback's logged reply. -/
theorem nullEnd_logged {K : Knows} {c : Call} {outer tid hist u}
    (stop : CallsEnd (K := K) image NullRead.spec c outer tid ReplyHistory [] hist u) :
    hist = [] ∨ ∃ a start tid' raw m, NullRead.Refill c a ∧
      TimersExpired (prepared a.caller a.buf) start ∧ NullCallback.LoggedFrom a start tid' hist raw m := by
  rcases stop with (⟨_, o, rs, _, _, _, _, post, obs⟩ | ⟨_, rs, exit, _⟩) | ⟨_, rs, fault, obs⟩
  · rw [List.nil_append, replyHistory_observed] at obs
    subst obs
    obtain ⟨_, nominal, _, _, _, short, _, _⟩ := post
    cases short with
    | sticky => exact .inl rfl
    | callback entered post' _ =>
      obtain ⟨start, nominal', expired, ⟨_, _, tid', raw, m, _, logged, _⟩, _, _⟩ := post'
      exact .inr ⟨_, start, tid', raw, m, entered, expired, logged⟩
  · exact exit.elim
  · rw [List.nil_append, replyHistory_observed] at obs
    subst obs
    simp only [NullRead.spec] at fault
    split at fault
    · obtain ⟨a, entered, start, expired, raw, m, _, logged, _⟩ := fault
      exact .inr ⟨a, start, tid, raw, m, entered, expired, logged⟩
    · exact .inl fault.1

/-- The call a logged reply answered: the callback's `read`/`readv`. -/
abbrev NullMade (a : NullCallback.Activation) (s : KernelState) : Prop :=
  MadeCall s (if word a.caller.args 2 = 1 then 0 else 19) (fun args =>
    args.arg1 = a.fd.signExtend 64 ∧ args.arg2 = (if word a.caller.args 2 = 1 then a.buf else vector a.caller) ∧
    args.arg3 = (if word a.caller.args 2 = 1 then 1024 else 2) ∧
    Spec.Llama2c.ttyArgsOk (if word a.caller.args 2 = 1 then 0 else 19) args = true)

set_option maxRecDepth 8192 in
/-- The accepted reply of a NULL-destination read is the callback's one
    read: its kernel environment, its exact result, and its arguments. -/
theorem nullReply_kernel {c : Call} {outer : List (Frame KernelData)} {tid : Tid} {x z : State image}
    {f site cont stack regs answers u n acc}
    (ag : Agrees instrs.lifting x) (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (run : Running z tid u) (solo : OnlyTask z.machine tid)
    (suffix : CallSteps instrs.lifting tid ReplyHistory ExpiryKeeps
      (CallsEnd (K := instrs.knows) image NullRead.spec c outer tid ReplyHistory []) n
      (acc ++ ReplyHistory x.machine (.reply answers)) u) :
    ∃ (a : NullCallback.Activation) (env : NullCallback.Environment a.caller a.buf a.fd a.space a.size a.pages
        x.machine.external),
      NullRead.Refill c a ∧ NullMade a x.machine ∧
      ∀ task e, x.machine.external.task? tid = some task → task.phase = .syscall e →
        ∃ val dest,
          Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
            (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, dest, []⟩ ∧
          NullCallback.KernelResult env.file a.buf a.size a.pages val dest := by
  obtain ⟨rest, final, endpoint⟩ := complete_prefix suffix (ag.reply go) run solo
  have mem : (x.machine, Decision.reply answers) ∈ (acc ++ ReplyHistory x.machine (.reply answers)) ++ rest :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
  rcases nullEnd_logged endpoint with none | ⟨a, start, tid', raw, m, entered, expired, logged⟩
  · rw [none] at mem; exact (List.not_mem_nil mem).elim
  obtain ⟨before, answers', out, file, hrs, cur, ph, made, _, _, _, _, _⟩ := logged
  rw [hrs, List.mem_singleton] at mem
  obtain ⟨hx, hans⟩ := Prod.mk.inj mem
  cases Decision.reply.inj hans
  rw [← hx] at cur ph made
  obtain ⟨env, _, _, _⟩ := a.source.pendingAfter entered.ready.input expired ph cur
  refine ⟨a, env, entered, made, ?_⟩
  intro task e found phase
  obtain ⟨tid'', ref, _, num, valid⟩ := made
  obtain rfl := Option.some.inj (ref.selected.symm.trans cur)
  obtain rfl := Option.some.inj (cur.symm.trans pend.current)
  have rtask : x.machine.external.task? tid'' = some ref.task := TaskAt.lookup ref.toTaskAt
  obtain rfl := Option.some.inj (rtask.symm.trans found)
  have phaseFn {tp : Task.Phase} (h : tp.syscallEntry?.isSome = true) :
      tp = .syscall (tp.syscallEntry?.get h) := by cases tp <;> first | rfl | contradiction
  have rphase : ref.task.phase = .syscall ref.entry := phaseFn ref.pending
  obtain rfl := Task.Phase.syscall.inj (rphase.symm.trans phase)
  have nrEq : (ref.entry.context.get .rax &&& 0xffffffff) = Engine.syscallNumber ref.entry.context :=
    (syscallNumber_eq _).symm
  rw [nrEq]
  rcases env.everyArgs num valid.1 valid.2.1 valid.2.2.1 answers with ⟨err, bad⟩ | ⟨val, dest, result, ran⟩
  · rw [← nrEq] at bad
    rw [vm_reject (engine_reply_input x.machine _ _ _ answers err pend.current found phase
      (facts.quiet.task pend.current found).filters bad)] at go
    contradiction
  · exact ⟨val, dest, ran, result⟩

/-- The accepted reply of a NULL-destination read returns, with the
    kernel's tasks, processes and sockets kept. -/
theorem nullReply_ran {c : Call} {outer : List (Frame KernelData)} {tid : Tid} {x z : State image}
    {f site cont stack regs answers u n acc}
    (ag : Agrees instrs.lifting x) (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (run : Running z tid u) (solo : OnlyTask z.machine tid)
    (suffix : CallSteps instrs.lifting tid ReplyHistory ExpiryKeeps
      (CallsEnd (K := instrs.knows) image NullRead.spec c outer tid ReplyHistory []) n
      (acc ++ ReplyHistory x.machine (.reply answers)) u) :
    ∀ task e, x.machine.external.task? tid = some task → task.phase = .syscall e →
      ∃ val dest,
        Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
          (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, dest, []⟩ ∧
        dest.current = x.machine.external.current ∧
        dest.tasks = x.machine.external.tasks ∧
        dest.processes = x.machine.external.processes ∧
        NoKvm dest ∧
        ∀ id, dest.socket? id = none := by
  intro task e found phase
  obtain ⟨a, env, _, _, every⟩ := nullReply_kernel ag pend facts go run solo suffix
  obtain ⟨val, dest, ran, result⟩ := every task e found phase
  have kept := result.spaceReturn pend.current env.right.writable
  exact ⟨val, dest, ran, kept.current, kept.tasks, kept.processes,
    data_noKvm result.data facts.kvm, fun id => (data_sockets result.data id).trans (facts.socketAbsent id)⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

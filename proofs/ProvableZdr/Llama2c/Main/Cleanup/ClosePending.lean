import ProvableZdr.Llama2c.Main.Cleanup.CloseResult
import ProvableZdr.Llama2c.Main.Cleanup.CloseGraph

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior

abbrev Suffix (l : Launch) (c : Call) :=
  CallSteps Img.instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l Img.instrs (Close.spec Img.code) (c.args,c.mem) [])

noncomputable abbrev Outer := ProvableZdr.Llama2c.Free.Action.fd.frames finalReturn.frames

/-- The native proof runs with an empty outer stack. The physical VM resumes
    with the real caller appended at precisely this pending syscall. -/
inductive Pending (l : Launch) (c : Call) (n : Nat) (x : State Img.image) : Prop where
  | atCall {acc args F f site cont stack P regs k} (keep : ExpiryKeeps P)
      (siteOk : SysCall Img.image f F site cont)
      (full : CallAt Img.instrs.lifting l.tid args F f site cont (stack++Outer) P x regs k)
      (every : ∀ z v m, CallAt Img.instrs.lifting l.tid args F f site cont stack P z v m → ReplyEvery Img.instrs.knows l.tid z)
      (tail : ∀ z v m a y t, CallAt Img.instrs.lifting l.tid args F f site cont stack P z v m →
        (linuxUserVM Img.image Img.instrs.knows).step z (.reply a)=.next y [] → Running y l.tid t →
        Suffix l c n (acc++[(z.machine,.reply a)]) t)
      (member : graph.Member f) (frames : Callers graph.Member Outer (stack++Outer)) :
      Pending l c n x

theorem Pending.info {l c n x} (input : Close.ModelCall l c) (p : Pending l c n x) :
    ∃ a, Close.Packet l c x.machine a ∧ ∃ y, Engine.step Spec.P x.machine (.reply a)=.next y [] := by
  obtain ⟨_,_,call,every,tail,_,_⟩ := p
  obtain ⟨z,same,short⟩ := shortCall call
  obtain ⟨a,y,go⟩ := (every _ _ _ short).some
  rcases (every _ _ _ short).every a with rej|⟨y',t,ok,run,only,_⟩
  · rw [go] at rej; contradiction
  rw [go] at ok; cases ok
  exact ⟨a,same ▸ Close.packet input (tail _ _ _ _ _ _ short go run) (short.agrees.reply go) run only (List.mem_append_right _ List.mem_cons_self),
    y.machine,same ▸ (step_next go).1⟩

theorem Pending.expired {l c n x f st dl tm timer} (p : Pending l c n x)
    (found : x.machine.external.openFiles.openFiles.get? f=some timer) (kind : timer.target=.timerfd st)
    (armed : st.timer=.armed dl) : Pending l c n (expiredState x f st dl tm) := by
  obtain ⟨keep,ok,full,every,tail,mem,frames⟩ := p
  exact .atCall keep ok (full.expired Img.instrs keep tm found kind armed) every tail mem frames

/-- A real reply returns to the same captured registers as the empty-stack
    lift. It preserves the source and sink, physically closes the regular
    descriptor, and continues with the native suffix from this very reply. -/
theorem Pending.reply {l c n x from_ now} (input : Close.ModelCall l c) (p : Pending l c n x)
    (span : BlockPrefix l from_ now x) (pc : Unmap.NoSite x.machine.RIP) (a : List Syscalls.Answer) :
    Engine.step Spec.P x.machine (.reply a)=.reject ∨
    ∃ y t acc, (linuxUserVM Img.image Img.instrs.knows).step x (.reply a)=.next y [] ∧
      Observed l x.machine (.reply a) ∧ armedCount y.machine.external≤armedCount x.machine.external ∧
      BlockPrefix l from_ (now++[.reply a]) y ∧ Agrees Img.instrs.lifting y ∧ Running y l.tid (under t Outer) ∧
      OnlyTask y.machine l.tid ∧ graph.InFunction Outer (under t Outer) ∧ Suffix l c n acc t := by
  obtain @⟨acc,args,F,f,b,cont,st,_,regs,k,keep,site,call,every,tail,member,frames⟩ := p
  obtain ⟨z,same,short⟩ := shortCall call
  rcases (every _ _ _ short).every a with rejected|⟨v,t,yes,r,only,charge,_⟩
  · exact .inl (same ▸ step_reject.mp rejected)
  have proof_ := tail _ _ _ _ _ _ short yes r
  have info := Close.packet input proof_ (short.agrees.reply yes) r only (List.mem_append_right _ List.mem_cons_self)
  have entry := Close.enteredAfterReply info short.pending yes r
  obtain ⟨F',body,lookup,block,thread⟩ := Thread.enter_eq_some entry
  cases Option.some.inj (lookup.symm.trans site.func)
  obtain ⟨num,arg⟩ := Close.packetRegisters (same ▸ info) call.pending
  obtain ⟨_,_,addr⟩ := site.cont
  have info' : Close.Packet l c x.machine a := same ▸ info
  have regular : Musl.Stdio.DescriptorIs x.machine.external ((callArguments regs).arg1.setWidth 32).toNat (.file l.ports.model) := arg ▸ info'.file
  rcases call.pending.reply_close_every call.agrees info'.ready.quiet num (Musl.Stdio.Close.readyOfFile regular info'.ready.kvm)
      site.func block addr (info'.ready.noHandler _ _) a with no|⟨value,dst,out,scope',y,_,back⟩
  · have impossible := step_reject.mp no
    rw [←same,(step_next yes).1] at impossible; contradiction
  obtain rfl := Musl.Stdio.Close.live_result regular out
  have physical := (step_next yes).1
  rw [same,(step_next back.step).1] at physical
  have eqn := (Step.Result.next.inj physical).1
  have rank : armedCount y.machine.external≤armedCount x.machine.external := eqn ▸ same ▸ charge
  have cur := call.pending.current
  have nowFacts := Close.replyFacts span.memory cur (arg ▸ input.fd3) info'.ready.kvm regular out back.store
    (by obtain ⟨u,hu,phase⟩ := back.running.user; exact ⟨u,hu,.inl phase⟩)
  have next := span.append (pc.facts span.state).1 back.step nowFacts.1
    (fun id => by unfold KernelData.socket?; rw [nowFacts.2.1]; exact span.sockets id)
    (span.zombies.of_processes nowFacts.2.2) rank
  have stack := settled_frames short.pending call.pending yes back.step same (short.agrees.reply yes) r back.running entry
  have at_ : graph.InFunction Outer (under t Outer) := by rw [thread]; exact ⟨member,frames⟩
  exact .inr ⟨y,t,_,back.step,Close.packetObserved input info' cur,rank,next,back.agrees,(by change Running y l.tid (t.withStack (t.stack ++ Outer)); rw [←stack]; exact back.running),
    back.onlyTask (out.kept info'.ready.kvm).2.1 call.alone,at_,proof_⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor

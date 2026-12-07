import ProvableZdr.Mallocng.ScratchDepth.Interior.ShortFrames
import ProvableZdr.Mallocng.ScratchDepth.Interior.KernelFrames
import ProvableZdr.Mallocng.ScratchDepth.Interior.RestartRet

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

abbrev under (t : Thread KernelData) (outer : List (Frame KernelData)) := t.withStack (t.stack ++ outer)

private theorem ret_under {t : Thread KernelData} {o} (ret : ReturnThread image [] o t) (outer) :
    ReturnThread image outer o (under t outer) := by
  obtain ⟨F,found,last,frames,done_⟩ := ret
  exact ⟨F,found,last,by simp [under,frames],done_⟩

theorem Shifted.under {s t} (h : Shifted s t) (outer) : Shifted (Interior.under s outer) (Interior.under t outer) := by
  obtain ⟨k,hist,rfl⟩ := h
  exact ⟨k,hist,rfl⟩

/-- The contract instantiated with an empty caller stack can only stop at
    its first outer RET. Keep that proof alongside the actual caller's frames. -/
inductive FirstCursor (i : Invocation) (outer : List (Frame KernelData)) (acc : List (KernelState × Decision)) (x : State image) : Prop where
  | user {src t n} (run : Running x i.tid (under t outer)) (shift : Shifted src t)
      (tail : i.Suffix n acc src) : FirstCursor i outer acc x
  | pending {n args F f site cont stack P regs k}
      (keeps : ExpiryKeeps P) (call : CallAt instrs.lifting i.tid args F f site cont (stack ++ outer) P x regs k)
      (every : ∀ z v m, CallAt instrs.lifting i.tid args F f site cont stack P z v m → ReplyEvery instrs.knows i.tid z)
      (tail : ∀ z v m a y t, CallAt instrs.lifting i.tid args F f site cont stack P z v m →
        (linuxUserVM image instrs.knows).step z (.reply a) = .next y [] → Running y i.tid t →
        i.Suffix n (acc ++ recordReply z.machine (.reply a)) t) : FirstCursor i outer acc x

theorem FirstCursor.userRun {i : Invocation} {outer x y src t n acc input}
    (empty : i.outer = []) (ag : Agrees instrs.lifting x) (run : Running x i.tid (under t outer))
    (only : OnlyTask x.machine i.tid) (shift : Shifted src t) (suffix : i.Suffix n acc src)
    (locality : ExpiryLocal code src.cursor.body)
    (before : ∀ o, ¬ ReturnThread image outer o (under t outer))
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) : FirstCursor i outer acc y := by
  have rel := running_relation ag run
  cases suffix with
  | stop final =>
    obtain ⟨o,ret⟩ := i.returned final
    obtain ⟨o',ret'⟩ := shift.returned locality ret
    exact (before o' (ret_under (empty ▸ ret') outer)).elim
  | step inst tail =>
    obtain ⟨v,next,shift'⟩ := shift.next locality inst
    obtain ⟨z,physical,run',_⟩ := instrs.run_step (Thread.step_append_next next outer) ag run input
    rw [go] at physical; cases physical
    exact .user run' shift' tail
  | @call _ _ _ args k f F site cont stack P keep inst siteOk ready every tail =>
    have both := shift.under outer
    have next := both.syscall (both.boundary rel.boundary) (step_append_kernel inst outer) siteOk
    obtain ⟨z,physical,ag',phase,regs,pending,num,live⟩ := ag.run_call instrs run next siteOk input
    rw [go] at physical; cases physical
    exact .pending keep ⟨ag',pending,num,live,phase.onlyTask only,rel.store ▸ shift.ready keep ready,phase⟩ every tail

theorem FirstCursor.reply {i : Invocation} {outer x y n acc args F f site cont stack P regs k a}
    (call : CallAt instrs.lifting i.tid args F f site cont (stack ++ outer) P x regs k)
    (every : ∀ z v m, CallAt instrs.lifting i.tid args F f site cont stack P z v m → ReplyEvery instrs.knows i.tid z)
    (tail : ∀ z v m a y t, CallAt instrs.lifting i.tid args F f site cont stack P z v m →
      (linuxUserVM image instrs.knows).step z (.reply a) = .next y [] → Running y i.tid t →
      i.Suffix n (acc ++ recordReply z.machine (.reply a)) t)
    (facts : CallFacts x.machine.external) (resumes : ∃ u, Running y i.tid u)
    (go : (linuxUserVM image instrs.knows).step x (.reply a) = .next y []) : FirstCursor i outer (acc ++ recordReply x.machine (.reply a)) y := by
  obtain ⟨z,machine,short⟩ := shortCall call
  rcases (every _ _ _ short).every a with reject | ⟨back,t,accepted,runs,only,_⟩
  · have bad := step_reject.mp reject
    rw [machine,(step_next go).1] at bad; contradiction
  obtain ⟨actual,running⟩ := resumes
  have more := tail _ _ _ _ _ _ short accepted runs
  have reply := heapReply_of_prefix i.trace i.noExit more (short.agrees.reply accepted) runs only
    (List.mem_append_right acc (List.mem_cons_self ..))
  obtain ⟨⟨scope,en⟩,_,_⟩ := acceptedHeap short.agrees short.pending accepted runs (machine.symm ▸ facts) reply
  have frames := settled_frames short.pending call.pending accepted go machine (short.agrees.reply accepted) runs running en
  rw [frames] at running
  rw [machine] at more
  exact .user running (.start _) more

theorem record_observed (rs : List (KernelState × Decision)) : callsObserved recordReply rs = rs := by
  induction rs with
  | nil => rfl
  | cons pair rest ih => exact congrArg (pair :: ·) ih

/-- At a matching physical RET the empty-stack suffix is forced to carry the
    invocation post, even when a proof under real caller frames continues. -/
theorem FirstCursor.atRet {i : Invocation} {outer acc x t o}
    (cursor : FirstCursor i outer acc x)
    (ag : Agrees instrs.lifting x) (run : Running x i.tid t) (ret : ReturnThread image outer o t)
    (loc : ExpiryLocal code t.cursor.body)
    (stable : ∀ (out : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => i.spec.post i.ctx {out with store := k} rs)) :
    i.spec.post i.ctx o acc := by
  cases cursor with
  | pending _ call _ _ => cases call.pending.position.symm.trans run.position
  | @user source actual n running shift tail =>
    have eqn := running.position.symm.trans run.position
    cases eqn
    obtain ⟨F,found,last,frames,done_⟩ := ret
    have zero : actual.stack = [] := by
      have num := congrArg List.length frames
      simp only [under,Thread.withStack_stack,List.length_append] at num
      exact List.length_eq_zero_iff.mp (by omega)
    have bare : ReturnThread image [] o actual := ⟨F,found,last,zero,done_⟩
    have localSrc : ExpiryLocal code source.cursor.body := by obtain ⟨_,_,rfl⟩ := shift; exact loc
    cases tail with
    | stop final =>
      rcases final.returnOrStop with ⟨out,rs,native,post,observed⟩ | ⟨_,rs,exit,_⟩
      · obtain ⟨k,_,real,post'⟩ := shift.returnedPost localSrc native post (stable out rs)
        obtain ⟨_,_,_,_,returned⟩ := real
        have eqn := Transfer.returned.inj (returned.symm.trans done_)
        rw [←eqn]
        rw [observed,List.nil_append,record_observed]
        exact post'
      · exact (i.noExit _ _ exit).elim
    | step inst _ =>
      obtain ⟨_,go,_⟩ := shift.next localSrc inst
      rw [bare.step] at go
      contradiction
    | call _ _ inst siteOk _ _ _ =>
      have both := shift.under outer
      have go := both.syscall (both.boundary (running_relation ag running).boundary) (step_append_kernel inst outer) siteOk
      have whole := (ret_under bare outer).step
      rw [whole] at go
      exact False.elim (Thread.ret_ne_kernel outer o go)

end ProvableZdr.Mallocng.ScratchDepth.Interior

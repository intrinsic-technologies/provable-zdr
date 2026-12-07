import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Effect
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Buffers
import ProvableZdr.Llama2c.Musl.Stdio.VectorAnswers

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Pipe WriteRequest

private def result (c : Call) (ctx : Context) (id : PipeId) (q : LinuxUser.Pipe)
    (bytes : List UInt8) (segments : Nat) : Except Stop (Outcome × Context) :=
  match VectorImport.scan (entries c).length ctx.answers with
  | .error err => .error (.input err)
  | .ok (false,rest) => .ok (.returns Errno.EFAULT.result, {ctx with answers := rest})
  | .ok (true,rest) =>
    if byteCount c = 0 then .ok (.returns 0, {ctx with answers := rest})
    else writePacket {ctx with answers := rest} id q bytes.length segments bytes

/-- Resolve the callback's descriptor, import its exact one or two iovecs and
    classify the positive transfer with the pipe handler's counted copy choices. -/
private theorem execute {c k sp bs id} (h : Buffers c k sp bs) (a : RawArguments)
    (sink : Sink k (a.arg1.setWidth 32).toNat id (byteCount c))
    (vec : a.arg2 = iovAddr c) (cnt : a.arg3 = iovCount c) (small : byteCount c ≤ 4096) :
    ∃ q segments, k.pipe? id = some q ∧ ∀ answers growths cpu,
      let ctx : Context := ⟨k,answers,[],growths,cpu⟩
      (Writev.execute (Writev.Arguments.decode a)).run ctx = result c ctx id q bs segments := by
  obtain ⟨⟨table,selected,d,fd,opened⟩,⟨q,found,packed,budget⟩,reader⟩ := sink
  have gatherPos : ∃ segments, ∀ growths cpu tail fault, 0 < byteCount c →
      let ctx : Context := ⟨k,tail,[],growths,cpu⟩
      (readBuffers (entries c) (byteCount c) fault).run ctx = gatherPacket bs segments fault ctx := by
    by_cases pos : 0 < byteCount c
    · obtain ⟨n, works⟩ := gather h pos
      exact ⟨n, fun g cpu as f _ => works g cpu as f⟩
    · exact ⟨0, fun _ _ _ _ hp => (pos hp).elim⟩
  obtain ⟨segments,copy⟩ := gatherPos
  refine ⟨q,segments,found,?_⟩
  intro answers growths cpu ctx
  have vfs := LinuxUserProofs.EngineProjection.PipeVector.writev_pipe ctx d (Writev.Arguments.decode a)
    fd.symm selected h.selected (id:=id) (by rw [opened]; rfl) (by rw [opened]; change (Spec.Llama2c.pipeFile 0 1).Writable; decide)
  rw [vfs]
  have imp := VectorImport.run (growths:=growths) (cpu:=cpu) h.selected h.atVec h.low h.allocated
    (countOfEntries c).2.1 (countOfEntries c).2.2 (entriesSigned h.small) answers
  rw [unclamped h.small h.source h.pending] at imp
  change (Syscalls.Pipe.vector _ _ id a.arg2 (a.arg3.setWidth 32) true).run ctx = _
  rw [vec,cnt]
  have size := contentsLength h.contents
  cases scan : VectorImport.scan (entries c).length answers with
  | error err =>
    rw [scan] at imp
    simp only [Syscalls.Pipe.vector,StateT.run_bind,ctx,(countOfEntries c).1,imp,result,scan]
    rfl
  | ok pair =>
    obtain ⟨ok,rest⟩ := pair
    rw [scan] at imp
    cases ok
    · simp only [Syscalls.Pipe.vector,StateT.run_bind,ctx,(countOfEntries c).1,imp,result,scan]
      rfl
    · by_cases zero : byteCount c = 0
      · simp only [zero,if_pos] at imp
        simp only [Syscalls.Pipe.vector,StateT.run_bind,ctx,(countOfEntries c).1,imp,result,scan,if_pos zero]
        rfl
      · simp only [if_neg zero] at imp
        simp only [result,ctx,scan,if_neg zero]
        rw [← size]
        apply (packet_write (ctx:=⟨k,rest,[],growths,cpu⟩) (opened:=d.openFile) found reader packed
          (by rw [opened]; simp [Spec.Llama2c.pipeFile,OpenFile.hasFlag]; decide) (Nat.pos_of_ne_zero zero)
          small budget size.symm).2 _ _ _ (⟨entries c,byteCount c⟩ : ImportedIovecs)
        · simpa only [(countOfEntries c).1] using imp
        · rfl
        · exact fun t fault => copy growths cpu t fault (Nat.pos_of_ne_zero zero)

/-- Full syscall dispatch, including release and unused-answer rejection.
    The clean vector import gives an accepted reply for every ready callback. -/
theorem replies {c k sp bs id} (h : Buffers c k sp bs) (a : RawArguments)
    (sink : Sink k (a.arg1.setWidth 32).toNat id (byteCount c))
    (vec : a.arg2 = iovAddr c) (cnt : a.arg3 = iovCount c) (small : byteCount c ≤ 4096)
    (plain : NoKvm k) (cpu : CpuInfo) :
    (∀ as, (∃ err, Syscalls.execute k 20 a as cpu = .error (.input err)) ∨
      ∃ raw u, Effect k id bs raw u ∧ Syscalls.execute k 20 a as cpu = .ok ⟨.returns raw,u,[]⟩) ∧
    ∃ as raw u, Effect k id bs raw u ∧ Syscalls.execute k 20 a as cpu = .ok ⟨.returns raw,u,[]⟩ := by
  let body := Writev.execute (Writev.Arguments.decode a)
  obtain ⟨q,segments,found,bodyRun⟩ := execute h a sink vec cnt small
  have task : k.currentTask?.isSome = true := by
    cases t : k.currentTask? with
    | none => have sel := h.selected; simp [KernelData.currentSpace?,t] at sel
    | some => rfl
  have size := contentsLength h.contents
  have finish (as raw u rest) (eff : Effect k id bs raw u)
      (ran : body.run ⟨k,as,[],some [],cpu⟩ = .ok (.returns raw,⟨u,rest,[],some [],cpu⟩)) :=
    runOutcome_release_every (body:=growingStacks body) (Effect k id bs) eff (rest:=rest)
      (growths:=none) (cpu':=cpu) (growingStacks_run_ok body ⟨k,as,[],none,cpu⟩ _ _ ran)
      (eff.noKvm plain).allKvmReferenced (by rw [eff.memory.2.2.2.2.2.1]; exact task)
  constructor
  · intro as
    have at_ := bodyRun as (some []) cpu
    change body.run _ = _ at at_
    have refused (err) (ng : NotGrowth err) (bad : body.run ⟨k,as,[],some [],cpu⟩ = .error (.input err)) :
        ∃ e, Syscalls.execute k 20 a as cpu = .error (.input e) :=
      ⟨err,runOutcome_release_error k as (growingStacks body) _
        (growingStacks_run_refused body ⟨k,as,[],none,cpu⟩ err ng bad)⟩
    cases scan : VectorImport.scan (entries c).length as with
    | error err =>
      apply Or.inl (refused err _ (by simpa only [result,scan] using at_))
      rcases VectorImport.scan_refused scan with rfl | rfl <;> exact fun _ _ _ _ => nofun
    | ok pair =>
      obtain ⟨ok,rest⟩ := pair
      cases ok
      · exact finish as _ _ rest .importFault (by simpa only [result,scan] using at_)
      · by_cases zero : byteCount c = 0
        · exact finish as _ _ rest (.empty (List.length_eq_zero_iff.mp (by omega)))
            (by simpa only [result,scan,if_pos zero] using at_)
        · simp only [result,scan,if_neg zero] at at_
          rcases packet (bytes:=bs) found segments rest (some []) cpu with bad | ⟨raw,u,tail,eff,ran⟩
          · exact .inl (refused .invalid (fun _ _ _ _ => nofun) (at_.trans bad))
          · exact finish as raw u tail eff (at_.trans ran)
  · let as := List.replicate (entries c).length Answer.ok
    have scan : VectorImport.scan (entries c).length as = .ok (true,[]) := by
      simpa [as] using VectorImport.scan_ok (entries c).length []
    have at_ := bodyRun as (some []) cpu
    have clean (raw u) (eff : Effect k id bs raw u)
        (ran : body.run ⟨k,as,[],some [],cpu⟩ = .ok (.returns raw,⟨u,[],[],some [],cpu⟩)) :=
      runOutcome_release_returns k u as (growingStacks body) _ (growths:=none) (cpu':=cpu)
        (growingStacks_run_ok body ⟨k,as,[],none,cpu⟩ _ _ ran) (eff.noKvm plain).allKvmReferenced
        (by rw [eff.memory.2.2.2.2.2.1]; exact task)
    by_cases zero : byteCount c = 0
    · have eff := Effect.empty (k:=k) (id:=id) (bytes:=bs) (List.length_eq_zero_iff.mp (by omega))
      exact ⟨as,0,k,eff,clean _ _ eff (by simpa only [result,scan,if_pos zero] using at_)⟩
    · have eff := Effect.full (bytes:=bs) found
      exact ⟨as,_,_,eff,clean _ _ eff (by simpa only [result,scan,if_neg zero,writePacket,writeChoice,body,published,afterWrite] using at_)⟩

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite

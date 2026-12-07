import ProvableZdr.Llama2c.MapWeights.TerminalExpiry
import ProvableZdr.Llama2c.MapWeights.Contract
import ProvableZdr.Llama2c.MapWeights.HeapExpiry

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- A timer expiry updates descriptions and time while retaining the mapper's
    physical output, heap accounts, reader permissions and shutdown frame. -/
theorem Returned.expiryKeeps (p : Plan) (o : Out) (rs : Replies) :
    ExpiryKeeps (fun k => Returned p {o with store := k} rs) := by
  intro k file opened state deadline time found target armed post
  have frame := readerKernelExpiry time found target armed
  obtain ⟨ptr, trace, H, order, traces, inv, sys, here, allocs, blocks, object, filled, base, budget⟩ := post.weights
  refine ⟨post.sentinels, post.abi, post.direction, frame.tableQuiet post.quiet, post.frame, post.kernel.trans frame,
    ⟨post.permissions.zero, post.permissions.foreign, post.permissions.code,post.permissions.fileMappings,post.permissions.pipes,
      fun f => (post.permissions.fault f).timers ((TimersExpired.refl k).appendExpiry time found target armed)⟩, post.liveFrame,
    fun r mem => readable_expired (post.readable r mem), readable_expired post.mapping, ?_,
    post.staged.of_same rfl rfl rfl rfl, ptr, trace, H, order, traces, inv.expired,
    sys.expiredKernel time found target armed, heapHereExpiry here time found target armed, allocs, ?_,
    ?_, filled, base, budget⟩
  · refine post.shutdown.trans ⟨⟨fun _ _ _ h => readable_expired h, fun h => writable_expired h,
      fun h => readable_expired h, fun h => writable_expired h, fun _ _ _ _ => rfl⟩,
      ReadCheckpoint.ExitProcess.tables rfl rfl rfl rfl rfl rfl⟩
  · intro a
    obtain ⟨nz, rd, wr⟩ := blocks a
    exact ⟨nz, readable_expired rd, writable_expired wr⟩
  · exact ⟨readable_expired object.read, object.tokens, object.rmsAtt, object.rmsFfn, object.rmsFinal,
      object.table, fun f => ⟨(object.entries f).quant, (object.entries f).scale⟩⟩

/-- Attach the true caller stack to the mapper epilogue and carry its
    postcondition through independent expiries up to the returning thread. -/
theorem mapperReturn {K : Knows} {L : Lifting Img.image K} {p : Plan} {α}
    {obs : KernelState → Decision → List α} {acc rs} {t bound o}
    (path : ExecWithin Img.image bound t o) (empty : t.stack = []) (frames : List (Frame KernelData))
    (locality : ExpiryLocalImage Img.image → ExpiryLocal Img.image.code t.cursor.body)
    (post : Returned p o rs) : CallsSegment L p.tid obs (CallsEnd (K := K) Img.image spec p frames p.tid obs acc)
      bound (acc ++ callsObserved obs rs) (t.withStack frames) := by
  obtain ⟨n,u,size,steps,step⟩ := path
  obtain ⟨F,hf⟩ := Thread.step_func step (by simp)
  by_cases inside : u.index + 1 < (F.counts u.label).length
  · rw [Thread.step_inside hf inside] at step
    split at step <;> contradiction
  · rw [Thread.step_last hf inside] at step
    obtain ⟨stack,returned⟩ := Thread.transfer_eq_done step
    have under := steps.append frames
    rw [empty,stack,List.nil_append] at under
    have tail := returnAfterExpiries (L := L) (S := spec) (c := p) (s := frames) (tid := p.tid)
      (obs := obs) (acc := acc) (u := u.withStack frames) hf inside
      (fun loc => (stepsN_expiredKernel loc (locality loc) steps 0 {} ⟨.monotonic,0⟩ default).2.1)
      rfl returned post (fun out => Returned.expiryKeeps p out rs)
    exact (CallsInvariant.steps (t := t.withStack frames) locality under tail).mono (by omega)

end ProvableZdr.Llama2c.MapWeights

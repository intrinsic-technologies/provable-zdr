import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Render

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img

abbrev wrapper (state : KernelState) (owner : Tid) {dry : FnSpec KernelData}
    (B : dry.Ctx → Nat) (body : CallsSpec true) (first : Bool) :=
  Musl.Stdio.withDirection (Print.wrapWithTimers false (Vfprintf.bufferedSpecWithTimers state owner B body first))
    Print.Context.caller

/-- The variadic wrapper consumes the same log that vfprintf returned.
    Its only memory access in the epilogue reads the caller's saved PC. -/
private theorem finishPrintf {l ds J visits p x st start mid rs t body}
    {a : Print.Context body}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l start (ds ++ p) rs) (stack : ChatStack st)
    (guard : ReturnGuard a.caller st) (abi : Print.Entry a.caller)
    (past : Print.Arrived a.caller false a.inner) (post : body.post a.formatter mid rs)
    (b : Print.ReturnBoundary a.caller a.inner mid)
    (df : mid.values[22] = a.caller.args[22])
    (ret : Thread.ret image (Print.frames false st) mid = .next t) (run : Running x l.tid t) :
    Chunk .output l ds J visits (fun q y => ∃ o rs u, NativeReplies l start (ds ++ q) rs ∧
      (Musl.Stdio.withDirection (Print.wrapWithTimers false body) Print.Context.caller).post a o rs ∧
      Thread.ret image st o = .next u ∧ Running y l.tid u ∧ Cursor l ds J visits q y) p x := by
  obtain rfl := Thread.Outcome.next.inj (ret.symm.trans (past.child.retStep abi b.abi st))
  obtain ⟨o, ep, returned, value, mem⟩ := Print.finish past.child b.abi b.readable b.tag abi.ret.2
  have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen (Print.lookup false)
    (b := 3) (body := Fn.printf.b3 place_printf) rfl ep
  obtain ⟨u, back⟩ := guard.next returned
  apply finishPureEnd pure cur log ep (by decide : "printf" ∈ functions) (by trivial)
    rfl stack run back
  intro q y u here records time last atCaller
  exact ⟨{o with store := y.machine.external}, rs, u, records, ⟨⟨returned, mid, past, post, value, mem ▸ time⟩, outDF.trans df⟩,
    last, atCaller, here⟩

/-- Execute both wrapper RETs starting at the actual emitting core's return.
    Timers between the RETs belong to the corresponding wrapper posts. -/
theorem finishWrappers {l ds J visits p x st start mid rs t first state owner} {dry : FnSpec KernelData} {body : CallsSpec true}
    {B : dry.Ctx → Nat} {a : (wrapper (dry := dry) state owner B body first).Ctx} {actual}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l start (ds ++ p) rs) (stack : ChatStack st)
    (guard : ReturnGuard a.caller st)
    (pre : (wrapper (dry := dry) state owner B body first).pre a a.caller.args a.caller.mem)
    (route : RenderPrefix (dry := dry) (body := body) B first state owner a actual) (flag : Output.Formatter.CoreDirection body)
    (post : body.post (a.formatter.render actual) mid rs)
    (ret : Thread.ret image (renderStack st) mid = .next t) (run : Running x l.tid t) :
    Chunk .output l ds J visits (fun q y => ∃ o rs u, NativeReplies l start (ds ++ q) rs ∧
      (wrapper (dry := dry) state owner B body first).post a o rs ∧ Thread.ret image st o = .next u ∧
      Running y l.tid u ∧ Cursor l ds J visits q y) p x := by
  obtain ⟨_, abi, past, ⟨_, room⟩, after_⟩ := pre
  obtain ⟨d, checked, found, dmem, dryCall, parsed, mem, footer⟩ := route.dryAndFooter
  obtain ⟨_, _, _, _, _, child, bp, _, reached⟩ := route.active
  obtain ⟨_, buf, _, _⟩ := room.checked d found dmem dryCall checked parsed
  obtain ⟨midAbi, restoredFooter, slot, quiet⟩ := footer mid rs post
  obtain ⟨fin, ep, returned, value, store⟩ := Vfprintf.bufferedReturn child bp midAbi restoredFooter
  have resume := Vfprintf.outputResume .buffered child mem buf.link midAbi (Print.frames false st)
  obtain rfl := Thread.Outcome.next.inj (ret.symm.trans resume)
  obtain ⟨_, saved⟩ := (KeptBytes.store mid.store (Vfprintf.stream a.formatter.caller)
    (memLoad mid.store (Vfprintf.stream a.formatter.caller) 32 ||| memLoad mid.store (Vfprintf.errSlot a.formatter.caller) 32)).eq
  have atRet : ReachableTimersQuiet {state with external := fin.store} owner := by
    rw [store]; unfold Vfprintf.restored; rw [saved]; exact quiet
  have vfPost (k) (time : TimersExpired fin.store k) :
      (Vfprintf.bufferedSpecWithTimers state owner B body first).post a.formatter {fin with store := k} rs :=
    ⟨returned, d, checked, actual, mid, found, dmem, parsed, child, mem, post, bp, reached, store ▸ time, slot,
      expiredReachableTimers (s := {state with external := fin.store}) time atRet, value, dryCall⟩
  obtain ⟨a0, kid, n, ent, kidEn, path⟩ := route.route
  have inDF := Output.Direction.toChild ent kidEn (show StepsLe image n a0 kid from ⟨n, Nat.le_refl _, path⟩)
  have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Vfprintf.lookup
    (b := 19) (body := Fn.vfprintf.b19 place_vfprintf) rfl ep
  have df := outDF.trans ((flag _ _ _ _ _ route.ready post).trans inDF)
  have frames : Frames (Print.frames false []) := by
    intro fr member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨_, _, _, rfl, by decide, by trivial⟩
  have back := past.child.retStep abi (after_ fin rs (vfPost _ (.refl _))).abi st
  apply NativePrompt.bind (mid := Chunk .output l ds J visits _) _ (fun seg => seg)
  apply finishPureEnd pure cur log ep (by decide : "vfprintf" ∈ functions) (by trivial)
    rfl (frames.chatStack stack) run back
  intro q y u here records time last atCaller
  exact finishPrintf pure here records stack guard abi past (vfPost _ time)
    (after_ _ rs (vfPost _ time)) df last atCaller

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

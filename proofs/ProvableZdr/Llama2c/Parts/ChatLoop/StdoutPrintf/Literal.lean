import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Visits

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img Output Output.Fwritex Musl.Fmt Musl.Fmt.Print Musl.Stdio.Formats

/-- The assistant template issues one literal writer. Its footer consumes
    exactly that writer's ABI result and the very same native transcript. -/
theorem assistantRenderer {l ds J entry sp limit}
    {a : EmitContext (formatterSink l) stdoutWriterSpec}
    (pure : PureTransport l ds) (writeBody : Writer l ds) (probe : Probe l ds)
    (window : WriterWindow entry a.caller 4000) (stream : a.file = stdout)
    (items : a.items = [.literal assistantGuide]) (choice : a.writes = stdoutWriterChoice l sp limit)
    (ready : (emitSpecWithTimers l.initial l.tid (formatterSink l) stdoutWriterSpec .assistant).pre
      a a.caller.args a.caller.mem) :
    WriteActionRunner l ds J a.caller "printf_core"
      ((emitSpecWithTimers l.initial l.tid (formatterSink l) stdoutWriterSpec .assistant).post a) := by
  intro visits p x st t cur stack time en run _ accept
  obtain ⟨_, entry_, quiet⟩ := ready
  have spEq : a.caller.rsp = coreBase a.caller + 328#64 := by unfold coreBase; bv_omega
  obtain ⟨v,m,start,regs,saved,df,ctrl,kept,file,ap⟩ := loopStart a.caller entry_.room spEq
  obtain ⟨front, ok⟩ := entry_.body m saved kept file ap
  rw [items] at ok
  obtain ⟨input, pos, fit, issue⟩ := ok
  obtain ⟨d,site,path⟩ := literalSite input regs.stack regs.bp regs.cursor regs.count regs.previous fit
  have use := issue v ⟨df,ctrl⟩ regs d site
  have usePre := use.pre
  rw [choice] at usePre
  have invoke : WriteActionRunner l ds J d "__fwritex"
      (stdoutWriterSpec.post (a.writes.context .direct d)) (ReturnGuard d) := by
    rw [choice]
    exact assistantWrite (J := J) pure writeBody probe (site.file.trans stream)
      (window.literal kept site) (by decide) (by decide) usePre
  have visit : ReachesChild (block 0 Fn.printf_core.b0 a.caller.args a.caller.mem) d .direct literalFrame _ :=
    (ReachesChild.ofLocal (d := d) (kind := .direct) (frame := literalFrame) (t := block 14 Fn.printf_core.b14 v m) (.core rfl) path).prefix (.core (by rfl)) start
  rw [Thread.enterFn_of_func lookupCore] at en
  obtain rfl := Option.some.inj en
  have good : Frames [literalFrame] := by
    intro fr h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_, _, _, rfl, by decide, by change Certificates.ChatCode.ReachExt.printfCoreReachBool 19 = true; decide⟩
  have guard := ReturnGuard.call (st := st) site.link (show CallerBlock "printf_core" 19 from rfl)
  apply runVisit (t := block 0 Fn.printf_core.b0 a.caller.args a.caller.mem) pure cur (entry := ds ++ p) .start stack good guard (by decide : "printf_core" ∈ functions)
    (by change Certificates.ChatCode.ReachExt.printfCoreReachBool 0 = true; decide) time run visit invoke
  · exact fun o rs post => ⟨_, literalResume (use.returned o rs post).1 site.link st⟩
  intro q y mid rs u records post ret actual here
  obtain ⟨abi, dir, effect, footer, more⟩ := use.returned mid rs post
  obtain rfl := Thread.Outcome.next.inj (ret.symm.trans (literalResume abi site.link st))
  obtain ⟨w,m',steps,eq,wr,df',ctrl'⟩ := literalNext site abi footer pos (by omega)
  subst m'
  obtain ⟨last, result⟩ := more
  obtain ⟨out, tail_, returned, stored, val, dir'⟩ := loopFinish wr last.frame entry_.ret last.file last.fits last.read last.nul
    (ctrl'.trans ctrl)
  have finished := steps.exec tail_
  have amount : word out.values 0 = u64 (a.bytes .assistant).length := last.count ▸ val
  have end_ : EmitEnd a.caller (a.bytes .assistant).length out :=
    ⟨returned, amount, dir'.trans (df'.trans (dir.trans (site.df.trans df)))⟩
  have chunks : a.items.flatMap Item.chunks = [assistantGuide] := by rw [items]; rfl
  have trace : ReturnTrace (formatterSink l) stdoutWriterSpec a.file (a.items.flatMap Item.chunks) out rs := by
    rw [chunks]
    exact ⟨_, [], rfl, List.append_nil rs ▸ WriterTrace.cons (kind := .direct) (d := d) (ctx := a.writes.context .direct d) ⟨site.file,site.length,site.source ▸ site.bytes⟩
      use.pre post .nil, .inl rfl⟩
  have emit (k) (time : TimersExpired out.store k) :
      (emitSpecWithTimers l.initial l.tid (formatterSink l) stdoutWriterSpec .assistant).post a {out with store := k} rs := by
    refine ⟨out.store, time, end_, ?_, ?_, fun clear => ⟨returned, ?_, amount⟩, trace⟩
    · exact stored.symm ▸ result
    · exact Musl.Stdio.expiredReachableTimers (s := {l.initial with external := out.store}) time
        (quiet _ (stored.symm ▸ result))
    · change (formatterSink l).Emits a.file (a.bytes .assistant) a.caller.mem out.store
      have bytes := entry_.output
      rw [chunks] at bytes
      have emitted := (front.append (use.quiet.append effect)) (stored ▸ clear)
      simpa only [List.nil_append, List.flatten_cons, List.flatten_nil, List.append_nil, ← bytes, stored] using emitted.2
  obtain ⟨back, atRet⟩ := accept out rs (emit _ (.refl _))
  apply finishPureEnd pure here records finished (by decide : "printf_core" ∈ functions)
    (by change Certificates.ChatCode.ReachExt.printfCoreReachBool 19 = true; decide) rfl stack actual atRet
  exact fun here log elapsed ret run => ⟨_, rs, _, log, emit _ elapsed, ret, run, here⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

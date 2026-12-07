import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.PieceSites
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Literal

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Mallocng.ScratchDepth.Interior
open Img Output Output.Fwritex Musl.Fmt Musl.Fmt.Print Musl.Stdio.Formats

run_cmd
  let ns := Lean.mkPrivateNameCore `ProvableZdr.Llama2c.ChatLoop.PiecePrintf `ProvableZdr.Llama2c.ChatLoop
  Lean.Elab.Command.modifyScope fun s => {s with openDecls := .simple ns [] :: s.openDecls}

attribute [local irreducible] X86Proofs.memStore
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- The empty literal's fitting write preserves the saved va_list pointer. -/
private theorem emptyVa {l entry c sp limit o rs a}
    (w : WriterWindow entry c 4336) (slot : a = mainBase entry + 968 - 4208)
    (file : Fwritex.fp c = stdout) (zero : Fwritex.count c = 0)
    (post : stdoutWriterSpecFull.post ((stdoutWriterChoiceFull l sp limit).context .direct c) o rs) :
    memLoad o.store a 64 = memLoad c.mem a 64 := by
  rw [emptyPieceContext zero] at post
  obtain ⟨_, _, native, hp, _, time⟩ := post
  change Fwritex.FittingPost c native at hp
  rw [Musl.memLoad_of_memory time.memory.1 time.memory.2.1]
  have low := w.low
  have high := w.stack.high
  have an : a.toNat = (mainBase entry + 968).toNat - 4208 := by
    rw [slot]; exact w.stack.at_ (by decide : 4208 ≤ 32712)
  have stackCell (k : Nat) (small : k ≤ 48) :
      Apart c.mem a 8 (c.rsp - BitVec.ofNat 64 k) 8 := by
    have addr : c.rsp - BitVec.ofNat 64 k = mainBase entry + 968 - BitVec.ofNat 64 (4336+k) := by
      rw [w.rsp, BitVec.ofNat_add]; bv_omega
    have pn := w.stack.at_ (k := 4336+k) (by omega)
    rw [addr]
    exact w.stack.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
  have staticCell {p : Ptr} {n} (lim : p.toNat+n ≤ 0x419000) : Apart c.mem a 8 p n :=
    w.stack.injective.apart (by omega) (Nat.le_trans lim (by decide)) (.inr (by dsimp only; omega))
  apply hp.frame.load (by change a.toNat+8 ≤ _; omega)
  intro r hr
  rcases List.mem_append.mp hr with first | last
  · rcases List.mem_append.mp first with spills | mode
    · obtain ⟨⟨i,v⟩,_,rfl⟩ := List.mem_map.mp spills
      exact stackCell (8*i.val) (by have := i.isLt; omega)
    · split at mode
      · simp only [Fwritex.modeWrites,List.mem_cons,List.not_mem_nil,or_false] at mode
        rcases mode with rfl | rfl | rfl | rfl | rfl | rfl
        · exact stackCell 48 (by decide)
        all_goals apply staticCell; dsimp only; rw [file]; decide
      · cases mode
  · simp only [Fwritex.copyTailWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at last
    rcases last with rfl | rfl | rfl
    · exact stackCell 48 (by decide)
    · intro i _ j hj; rw [zero] at hj; exact (Nat.not_lt_zero j hj).elim
    · apply staticCell; dsimp only; rw [file]; decide

theorem pieceRenderer {l ds J entry sp ptr bs}
    {a : EmitContext (formatterSink l) stdoutWriterSpecFull}
    (pure : PureTransport l ds) (writer : Writer l ds) (probe : Probe l ds)
    (window : WriterWindow entry a.caller 4000) (stream : a.file = stdout)
    (va : word a.caller.args 2 = mainBase entry + 968 - 3952)
    (items : a.items = [.arg (.str ptr bs)]) (choice : a.writes = stdoutWriterChoiceFull l sp 32)
    (ready : (emitSpecWithTimers l.initial l.tid (formatterSink l) stdoutWriterSpecFull .piece).pre
      a a.caller.args a.caller.mem) :
    WriteActionRunner l ds J a.caller "printf_core"
      ((emitSpecWithTimers l.initial l.tid (formatterSink l) stdoutWriterSpecFull .piece).post a) := by
  intro visits p x st t cur stack time en run _ accept
  obtain ⟨_,entry_,quiet⟩ := ready
  have spEq : a.caller.rsp = coreBase a.caller + 328#64 := by unfold coreBase; bv_omega
  have core : coreBase a.caller = mainBase entry + 968 - 4328 := by unfold coreBase; rw [window.rsp]; bv_omega
  obtain ⟨v,m,start,regs,saved,df,ctrl,kept,file,ap⟩ := loopStart a.caller entry_.room spEq
  obtain ⟨front,ok⟩ := entry_.body m saved kept file ap
  rw [items,stream,choice] at ok
  rw [stream] at front
  obtain ⟨input,fit,issue⟩ := ok
  obtain ⟨d,site,path⟩ := literalSite input regs.stack regs.bp regs.cursor regs.count regs.previous (by simp)
  have use := issue v ⟨df,ctrl⟩ regs d site
  have w1 := window.literal kept site
  have invoke : WriteActionRunner l ds J d "__fwritex" (stdoutWriterSpecFull.post ((stdoutWriterChoiceFull l sp 32).context .direct d)) (ReturnGuard d) := pieceWrite (J := J) pure writer probe site.file w1 (by decide) (by decide) use.pre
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
  obtain ⟨abi,dir,effect,ft,args⟩ := use.returned mid rs post
  obtain rfl := Thread.Outcome.next.inj (ret.symm.trans (literalResume abi site.link st))
  obtain ⟨w,mem,steps,eq,wr,df1,ctrl1⟩ := emptyNext site abi ft
  subst mem
  have origin : Origin a.caller w := ⟨df1.trans (dir.trans (site.df.trans df)), ctrl1.trans ctrl⟩
  obtain ⟨vararg,base,i,arg,writes⟩ := args w origin wr
  obtain ⟨stored,sign,hit,dispatch,scan,str,precision,signPath⟩ := stringDirectiveFields alignedRead arg wr
  have signUse := writes stored sign scan str precision hit
  have after1 := w1.emptyReturn (by decide) (by decide) site.file site.length post
  have sub : Apart m (coreBase a.caller) 336 (coreBase a.caller - 8#64) 8 := by
    have win := window.stack.of_space kept.space
    have lo := win.low
    have hi := win.high
    have n1 : (mainBase entry + 968 - 4328).toNat = (mainBase entry + 968).toNat - 4328 := win.at_ (by decide : 4328 ≤ 32712)
    have n2 : (mainBase entry + 968 - 4336).toNat = (mainBase entry + 968).toNat - 4336 := win.at_ (by decide : 4336 ≤ 32712)
    rw [core]
    have eq : mainBase entry + 968 - 4328 - 8#64 = mainBase entry + 968 - 4336 := by bv_omega
    rw [eq]
    exact win.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
  have slot := (literalSlots_pp input.region sub saved file ap).2.2.2.2.1
  rw [← site.memory] at slot
  have varEq := arg.parser.va.symm.trans ((emptyVa w1 (by rw [core]; bv_omega) site.file site.length post).trans (slot.trans va))
  have w2 := after1.2.piecePrefix core varEq dispatch scan hit
  have invoke2 : WriteActionRunner l ds J sign "__fwritex" (stdoutWriterSpecFull.post ((stdoutWriterChoiceFull l sp 32).context .direct sign)) (ReturnGuard sign) := pieceWrite (J := J) pure writer probe hit.file w2 (by decide) (by decide) signUse.pre
  have visit2 : ReachesChild (block 19 Fn.printf_core.b19 mid.values mid.store) sign .direct OutputSite.prefix_.frame _ :=
    (ReachesChild.ofLocal (d := sign) (kind := .direct) (frame := OutputSite.prefix_.frame)
      (t := block 20 Fn.printf_core.b20 w mid.store) (.core rfl) signPath).prefix (.core rfl) steps
  have good2 : Frames [OutputSite.prefix_.frame] := by
    intro fr h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,_,_,rfl,by decide,by change Certificates.ChatCode.ReachExt.printfCoreReachBool 539 = true; decide⟩
  have same : mid.store = y.machine.external := (running_relation here.agrees actual).store
  apply runVisit (t := block 19 Fn.printf_core.b19 mid.values mid.store) pure here records stack good2
    (ReturnGuard.payloadWriter hit.ret st) (by decide : "printf_core" ∈ functions)
    (by change Certificates.ChatCode.ReachExt.printfCoreReachBool 19 = true; decide)
    (same ▸ TimersExpired.refl _) (same ▸ actual) visit2 invoke2
  · exact fun o rs hp => ⟨_, outputResume .prefix_ (signUse.returned o rs hp).1 hit.ret st⟩
  intro q2 y2 second log2 u2 hist2 hp2 ret2 run2 cur2
  apply pieceAfterSign pure writer probe cur2 stack hist2 w2 core hit signUse hp2 ret2 run2
  intro q3 y3 child mid3 log3 resumed payload data hp3 hist3 ret3 run3 cur3
  obtain ⟨abi3,dir3,effect3,ft3,last,result⟩ := data.returned mid3 log3 hp3
  obtain rfl := Thread.Outcome.next.inj (ret3.symm.trans (outputResume .data_ abi3 payload.ret st))
  obtain ⟨reg3,m3,walk3,eq3,head3,df3,ctrl3⟩ := payloadNext payload abi3 ft3.fr ft3.count ft3.fit
  subst m3
  obtain ⟨out,tail_,returned,stored3,val,dir'⟩ := loopFinish head3 last.frame entry_.ret last.file last.fits last.read last.nul (ctrl3.trans origin.ctrl)
  have end_ : EmitEnd a.caller (a.bytes .piece).length out :=
    ⟨returned,last.count ▸ val,dir'.trans (df3.trans (dir3.trans (payload.df.trans origin.df)))⟩
  have chunks : a.items.flatMap Item.chunks = [[],[],bs] := by rw [items]; rfl
  let transcript := rs ++ (log2 ++ log3)
  have trace : ReturnTrace (formatterSink l) stdoutWriterSpecFull a.file (a.items.flatMap Item.chunks) out transcript := by
    rw [chunks,stream]
    refine ⟨[[],[],bs],[],rfl,WriterTrace.cons (kind := .direct) (d := d) ⟨site.file,site.length,site.source ▸ site.bytes⟩ use.pre post
      (WriterTrace.cons (kind := .direct) (d := sign) ⟨hit.file,hit.length,hit.source ▸ hit.bytes⟩ signUse.pre hp2 ?_),.inl rfl⟩
    exact List.append_nil log3 ▸ WriterTrace.cons (kind := .direct) (d := child) ⟨payload.file,payload.length,payload.source ▸ payload.bytes⟩ data.pre hp3 .nil
  have emit (k) (elapsed : TimersExpired out.store k) :
      (emitSpecWithTimers l.initial l.tid (formatterSink l) stdoutWriterSpecFull .piece).post a {out with store := k} transcript := by
    refine ⟨out.store,elapsed,end_,stored3.symm ▸ result,Musl.Stdio.expiredReachableTimers (s := {l.initial with external := out.store}) elapsed
      (quiet _ (stored3.symm ▸ result)),fun clear => ⟨returned,?_,end_.2.1⟩,trace⟩
    change (formatterSink l).Emits a.file (a.bytes .piece) a.caller.mem out.store
    have bytes := entry_.output
    rw [chunks] at bytes
    rw [stream,stored3] at clear ⊢
    have ok := (front.append (use.quiet.append (effect.append (signUse.quiet.append
      ((signUse.returned second log2 hp2).2.2.1.append (data.quiet.append effect3)))))) clear
    simpa [← bytes,stringOutput] using ok.2
  obtain ⟨back,atRet⟩ := accept out transcript (emit _ (.refl _))
  have hist : NativeReplies l (ds ++ p) (ds ++ q3) transcript := by simpa [transcript,List.append_assoc] using hist3
  apply finishPureEnd pure cur3 hist (walk3.exec tail_) (by decide : "printf_core" ∈ functions)
    (by change Certificates.ChatCode.ReachExt.printfCoreReachBool 553 = true; decide) rfl stack run3 atRet
  exact fun here log elapsed ret run => ⟨_,transcript,_,log,emit _ elapsed,ret,run,here⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

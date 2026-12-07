import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Visits

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img Musl.Fmt Musl.Fmt.Print Output Output.Fwritex Mallocng.ScratchDepth.Interior

/-- From the first empty writer's returned store to the empty sign writer.
    The variadic argument index and the strnlen spill slot are the only
    footprints outside the parser frame and its immediate return word. -/
theorem WriterWindow.piecePrefix {entry c d B ap base i v mid next f ptr n bs}
    (w : WriterWindow entry c 4336)
    (core : B = mainBase entry + 968 - 4328)
    (va : ap = mainBase entry + 968 - 3952)
    (dispatch : KeptBytes c.mem (dispatched c.mem B ap .pointer i base) (argumentWrites B ap))
    (scan : KeptBytes (dispatched c.mem B ap .pointer i base) mid (stringChanges B))
    (site : PrefixSite v mid B next f ptr n (stringOutput bs) d) :
    WriterWindow entry d 4336 := by
  apply w.afterStores ((dispatch.trans scan).trans site.footprint) _ (by rw [site.sp, core]; bv_omega)
  intro r hr
  simp only [argumentWrites, parserWrites, stringChanges, scanScratch, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  · exact ⟨4328, by decide, by decide, core⟩
  · exact ⟨4336, by decide, by decide, by rw [core]; bv_omega⟩
  · exact ⟨3952, by decide, by decide, va⟩
  · exact ⟨4264, by decide, by decide, by rw [core]; bv_omega⟩
  · exact ⟨4216, by decide, by decide, by rw [core]; bv_omega⟩
  · exact ⟨4192, by decide, by decide, by rw [core]; bv_omega⟩
  · exact ⟨4376, by decide, by decide, by rw [core]; bv_omega⟩
  · exact ⟨4328, by decide, by decide, core⟩
  · exact ⟨4336, by decide, by decide, by rw [core]; bv_omega⟩

/-- The final payload CALL writes the count and pushes its own return PC. -/
theorem WriterWindow.piecePayload {entry c d B v next f ptr n bs}
    (w : WriterWindow entry c 4336) (core : B = mainBase entry + 968 - 4328)
    (site : PayloadSite v c.mem B next f ptr n (stringOutput bs) d) : WriterWindow entry d 4336 := by
  have frame : KeptBytes c.mem d.mem [(B+136#64,4),(B-8#64,8)] := by
    rw [site.memory]; exact (KeptBytes.store c.mem (B+136#64) (u32 n)).trans (KeptBytes.store ..)
  apply w.afterStores frame _ (by rw [site.sp, core]; bv_omega)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  all_goals dsimp only
  · exact ⟨4192, by decide, by decide, by rw [core]; bv_omega⟩
  · exact ⟨4336, by decide, by decide, by rw [core]; bv_omega⟩

/-- After the empty sign writer returns at block 539, replay the actual
    payload (including an LF split) and resume at block 553. -/
theorem pieceAfterSign {l ds J visits p x start acc st entry c mid rs u B v before stored next ptr n bs sp limit tail_ dest}
    (pure : PureTransport l ds) (writer : Writer l ds) (probe : Probe l ds)
    (cur : Cursor l ds J visits p x) (stack : ChatStack st) (log : NativeReplies l start (ds ++ p) acc)
    (w : WriterWindow entry c 4336) (core : B = mainBase entry + 968 - 4328)
    (site : PrefixSite v stored B next stdout ptr n (stringOutput bs) c)
    (use : PrefixUse (stdoutWriterChoiceFull l sp limit) before v B next stdout ptr n (stringOutput bs) c tail_)
    (post : stdoutWriterSpecFull.post ((stdoutWriterChoiceFull l sp limit).context .direct c) mid rs)
    (ret : Thread.ret image (OutputSite.prefix_.frame::st) mid = .next u) (run : Running x l.tid u)
    (more : ∀ {q y child o childLog resumed}, PayloadSite v mid.store B next stdout ptr n (stringOutput bs) child →
      PayloadUse (stdoutWriterChoiceFull l sp limit) mid.store B stdout n (stringOutput bs) child tail_ →
      stdoutWriterSpecFull.post ((stdoutWriterChoiceFull l sp limit).context .direct child) o childLog →
      NativeReplies l start (ds ++ q) (acc ++ childLog) → Thread.ret image (OutputSite.data_.frame::st) o = .next resumed →
      Running y l.tid resumed → Cursor l ds J visits q y → Chunk .output l ds J visits dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨abi,dir,_,footer,plain,_⟩ := use.returned mid rs post
  obtain ⟨data,writes⟩ := plain rfl
  obtain ⟨child,hit,path⟩ := afterPrefixData site abi footer rfl (dir.trans site.df) data
  have kept := (w.emptyReturn (by decide) (by decide) site.file site.length post).2
  have window := kept.piecePayload core hit
  have useData := writes child hit
  have invoke : WriteActionRunner l ds J child "__fwritex"
      (stdoutWriterSpecFull.post ((stdoutWriterChoiceFull l sp limit).context .direct child)) (ReturnGuard child) :=
    pieceWrite pure writer probe hit.file window (by decide) (by decide) useData.pre
  obtain rfl := Thread.Outcome.next.inj (ret.symm.trans (outputResume .prefix_ abi site.ret st))
  let head := block 539 Fn.printf_core.b539 mid.values mid.store
  have arrival : ReachesChild head child .direct OutputSite.data_.frame 80 := .ofLocal (.core rfl) path
  have good : Frames [OutputSite.data_.frame] := by
    intro fr h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,_,_,rfl,by decide,by change Certificates.ChatCode.ReachExt.printfCoreReachBool 553 = true; decide⟩
  have same : mid.store = x.machine.external := (running_relation cur.agrees run).store
  apply runVisit (t := head) pure cur log stack good (ReturnGuard.payloadWriter hit.ret st)
    (by decide : "printf_core" ∈ functions) (by change Certificates.ChatCode.ReachExt.printfCoreReachBool 539 = true; decide)
    (same ▸ TimersExpired.refl _) (same ▸ run) arrival invoke
  · exact fun o rs hp => ⟨_, outputResume .data_ (useData.returned o rs hp).1 hit.ret st⟩
  exact fun history hp back running cursor => more hit useData hp history back running cursor

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

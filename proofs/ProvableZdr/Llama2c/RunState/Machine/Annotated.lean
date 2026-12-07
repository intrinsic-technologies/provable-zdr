import ProvableZdr.Llama2c.CallLegs.AnnotatedCall
import ProvableZdr.Llama2c.Main.BuildTransformer.Running
import ProvableZdr.Llama2c.RunState.HeapSite
import ProvableZdr.Mallocng.Calloc.Contract

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM Mallocng
open Composition Composition.Concrete Composition.CallLegs Spec

set_option maxRecDepth 16000

/-- The instruction after each of the sixteen linked calls observes the returned
    pointer and the popped stack pointer in the physical register file. -/
theorem callerRegisters {l : Launch} (f : Field) {y : LinuxUserProofs.VM.State Img.image}
    {out : Out} {outer : Frames} (ag : Agrees Img.instrs.lifting y)
    (run : Running y l.tid (block (f.label+1) f.afterBody out.values out.store outer)) :
    word out.values 0 = reg y.machine .rax ∧ word out.values 4 = reg y.machine .rsp ∧
    (Machine.ThreadContext.capture y.machine).RIP = f.pc := by
  have rel := (runningAt ag run).2
  obtain ⟨e, registered, function⟩ := Image.func_eq_some RunState.lookup
  let t := block (f.label+1) f.afterBody out.values out.store outer
  let G := Img.instrs
  have blockAt : e.func.blocks (f.label+1) = some f.afterBody := by
    rw [function]
    cases f <;> rfl
  have live : G.knows t = entryMap (Img.Fn.malloc_run_state.live (f.label+1)) := by
    rw [G.knows_of (t:=t) registered]
    change (((G.fn "malloc_run_state" e registered).instrs (f.label+1)).drop 0).2.map = _
    rw [InstrsOn.drop_zero]
    exact ((G.fn _ e registered).block _ _ blockAt).entry.trans (by rw [function]; rfl)
  have rax := (rel.at_knows 0 0 (by rw [live]; cases f <;> decide +kernel)).2
  have rsp := (rel.at_knows 4 4 (by rw [live]; cases f <;> decide +kernel)).2
  obtain ⟨entry, found, rip⟩ := rel.rip
  have fn : Img.image.entry "malloc_run_state" =
      some ⟨Img.Fn.malloc_run_state.fn, Img.place_malloc_run_state⟩ :=
    Image.ofList_entry (code := Img.code) Img.namesNodup
      (e := ⟨Img.Fn.malloc_run_state.fn, Img.place_malloc_run_state⟩)
      (i := Img.entries.findIdx (fun e => e.fn.name == "malloc_run_state")) rfl
  change Img.image.entry "malloc_run_state" = _ at found
  cases Option.some.inj (found.symm.trans fn)
  refine ⟨congrArg (Value.get 64) rax, congrArg (Value.get 64) rsp, ?_⟩
  cases f <;> exact rip

/-- The caller supplies its open interval through the RET instruction. The
    successor identifies the physical first pop, including the result used to
    charge this field. The remaining field walk executes inside the continuation. -/
theorem callocThen {l : Launch} (device : PipeDevice l)
    (malloc : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    (f : Field) (outer : Frames) (c : HeapCall) {ds ns k entry suffix}
    {I : List Decision → LinuxUserProofs.VM.State Img.image → Prop}
    (walk : RowWalk l .state entry Img.instrs I)
    (env : c.E = heapEnv l) (count : (word c.call.args 7).toNat = f.elements)
    (width : (word c.call.args 6).toNat = f.width) (saved : c.call.ret = f.pc)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem)
    (prior : Receipts l ds c.H ns k) (account : HeapAt l ds c.H)
    (store : c.call.mem = (atPrefix l ds).external) (stack : c.call.rsp = reg (atPrefix l ds) .rsp)
    {x : LinuxUserProofs.VM.State Img.image}
    (atEntry : atPrefix l ds = x.machine) (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (start : I [] x) (agree : Agrees Img.instrs.lifting x)
    (running : Running x l.tid (Calloc.blk 0 Img.Fn.calloc.b0 c.call.args c.call.mem (f.frames outer)))
    (only : OnlyTask x.machine l.tid) (room : walk.budget ≤ suffix)
    (openAt : ∀ p z u out, I p z → Running z l.tid u →
      ReturnThread Img.image (f.frames outer) out u →
      ∀ i y, (linuxUserVM Img.image Img.instrs.knows).step z (.run i) = .next y [] →
        OpenHeapCall l ⟨ds, some f.bytes, f.pc⟩ ((ds ++ p) ++ [.run i]))
    (resume : ∀ p i y out J rs, let finish := (ds ++ p) ++ [.run i]
      I (p ++ [.run i]) y → Agrees Img.instrs.lifting y →
      Running y l.tid (block (f.label+1) f.afterBody out.values out.store outer) → OnlyTask y.machine l.tid →
      (Ladder.trace P l.initial finish).ending = .exhausted → atPrefix l finish = y.machine →
      out.store = (atPrefix l finish).external → word out.values 0 = reg (atPrefix l finish) .rax →
      ReturnedCall l ds finish (some f.bytes) → HeapAt l finish J → Receipts l finish J (f.bytes :: ns) k →
      HeapTrace c.call.mem.current replyRule rs → HeapPost c out J callocScratch (some f.bytes) →
      BytesKept c.call.mem out.store c.H.allocs →
      J.allocs = (if word out.values 0 = 0 then c.H.allocs else (word out.values 0, f.bytes)::c.H.allocs) →
      (word out.values 0 ≠ 0 → Readable out.store (word out.values 0) f.bytes ∧
        Writable c.E.code out.store (word out.values 0) f.bytes) →
      ToCut l (RowStop l .state entry) y.machine suffix) :
    ToCut l (RowStop l .state entry) x.machine
      (suffix + 1 + callsBudget Img.image "calloc" (callocSpec replyRule) 0) := by
  have budget := (Calloc.calloc_satisfies malloc).budget 0
  obtain ⟨t, entered, game⟩ := budget c c.call.args c.call.mem (Nat.le_refl _) pre (f.frames outer)
  obtain rfl := Option.some.inj (entered.symm.trans (Calloc.enter0 ..))
  have mem : c.call.mem = x.machine.external := store.trans (congrArg (fun s : KernelState => s.external) atEntry)
  have body := game Img.instrs.knows Img.instrs.lifting l.tid (mem ▸ running.current)
    (mem ▸ only) _ ReplyHistory []
  apply allocatorThen device walk body (rowHeldEntry ex atEntry start) agree running only room
    (fun _ _ h => h.elim)
  intro p z u out rs held _ _ _ before _ ret post
  obtain ⟨trace, J, heap, kept, live, access⟩ := callocResult post count width
  rw [count, width] at heap
  have h : HeapPost c out J callocScratch (some f.bytes) := heap
  have tag := h.returns.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩ : Value)) saved)
  refine ⟨block (f.label+1) f.afterBody out.values out.store outer, ?_, ?_⟩
  · rw [Field.frames, Thread.ret_call, tag, ite_eq_left (by simp [Frame.accepts]), Thread.enter_of_func lookup]
    cases f <;> rfl
  intro i y go next ag run alone normal same stored
  let finish := (ds ++ p) ++ [.run i]
  obtain ⟨rax, rsp, pc⟩ := callerRegisters f ag run
  rw [← same] at rax rsp pc
  have atPc : AtPC l (atPrefix l finish) f.pc :=
    ⟨⟨finish, normal, rfl⟩, same ▸ run.current, same ▸ run.user, pc⟩
  have pop : Llama2c.Main.BuildTokenizerSampler.poppedAt l ds finish := by
    constructor
    · rw [← rsp, h.returns.2.1, stack]
    · rw [pc, ← stack, ← store]; exact saved.symm
  have receipt := (openAt p z u out held before ret i y go).close
    (by simp [List.length_append]) normal atPc pop
  have inv := env ▸ h.inv
  have charged := heapAtAnnotatedPop account receipt stored rax inv h.dataBase h.charge
  have hist := prior.fixed receipt account.inv charged.inv (rax ▸ h.charge)
  exact resume p i y out J rs next ag run alone normal same stored rax receipt charged hist trace h kept live access

end ProvableZdr.Llama2c.RunState.Machine

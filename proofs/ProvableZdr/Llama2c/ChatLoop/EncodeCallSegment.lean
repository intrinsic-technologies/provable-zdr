import ProvableZdr.Llama2c.ChatLoop.EncodePremises
import ProvableZdr.Llama2c.ChatLoop.Loop.Encode
import ProvableZdr.Llama2c.BuildTokenizer.EncodePipeContract
import ProvableZdr.Mallocng.Public.Contract

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete
open Mallocng Musl.Stdio Public
open Loop Output

/-- Uniform step budget for one `encode` call including its return-frame step. -/
noncomputable def encodeCost : Nat :=
  Llama2c.BuildTokenizer.Encode.pipeCost + 1

/-- Instantiate `encodeCallSegment` with the verified pipe- and timer-aware
    `encode` contract (`EncodeContract.budget`), threading an arbitrary
    post-encode `DataRoom` reserve `remNeed` and non-null installed sorted-vocab
    pointer into `next`. -/
theorem encodeCallSegmentWithRoom
    {a : Public.Activation} {tokens : BitVec 64} {s : Prompt.Site} {pos remNeed : Nat}
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    {acc : List α} {v cArgs : Regs} {m cMem : KernelData} {bytes : Musl.Stdio.Formats.Bytes}
    (handoff : Prompt.Encode.Handoff s v m cArgs cMem bytes)
    (current : CallsTaskEntry cMem a.tid)
    (logged : Public.Logged obs base acc)
    (ready : Llama2c.BuildTokenizer.Encode.Ready
      ⟨a.launch, a.loop tokens, ⟨cArgs, cMem⟩, s, v, m, bytes, pos, Public.history, a.persistent, remNeed⟩)
    (onFault : ∀ u xs rs,
      Public.history.holds xs →
      Llama2c.BuildTokenizer.Encode.Failed K
        ⟨a.launch, a.loop tokens, ⟨cArgs, cMem⟩, s, v, m, bytes, pos, Public.history, a.persistent, remNeed⟩
        a.tid u rs →
      a.fault K a.tid u (xs ++ rs))
    (b : Nat)
    (next : ∀ o rs, (Call.mk cArgs cMem).Returns o → Public.history.holds rs →
      Loop.pipeSpent a.launch o.store ≤ Loop.pipeSpent a.launch cMem →
      Loop.CountEntry (a.loop tokens) (Prompt.Encode.repeated s) pos o.values o.store →
      Musl.Fmt.Region o.store (word o.values 4 - 232) 232 →
      Musl.Stdio.StackApart o.store a.files [(word o.values 4 - 8, 8)] →
      CallsTaskEntry o.store a.tid →
      (∃ H' pipePhase' epoch' user',
        Loop.PipeMemoryAt a.launch (a.loop tokens) o.store H' pipePhase' epoch' user' ∧
        a.persistent o.store ∧ a.heapFacts o.store H' ∧ Mallocng.DataRoom o.store H' remNeed ∧
        memLoad o.store (word a.caller.args 6 + 16) 64 ≠ 0) →
      CallsSegment L a.tid obs
        (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K) b
        (acc ++ callsObserved obs rs) (Assistant.guide (Prompt.Encode.repeated s)
          o.values o.store st)) :
    let t := Prompt.Encode.called (Prompt.Encode.repeated s) cArgs cMem
    CallsSegment L a.tid obs
      (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      (encodeCost + b) acc (t.withStack (t.stack ++ st)) := by
  let call : Call := ⟨cArgs, cMem⟩
  let t := Prompt.Encode.called (Prompt.Encode.repeated s) cArgs cMem
  let p : Llama2c.BuildTokenizer.Encode.ChatCall :=
    ⟨a.launch, a.loop tokens, call, s, v, m, bytes, pos, Public.history, a.persistent, remNeed⟩
  have hEnc := Llama2c.BuildTokenizer.Encode.budget (Malloc.Public.malloc_satisfies replyRule) 0
  have hAdm := Llama2c.BuildTokenizer.Encode.chatAdmission (p := p) ready
  have pc : call.ret = Prompt.Encode.retPC (Prompt.Encode.repeated s) :=
    handoff.returnWord
  obtain ⟨u, entered, run⟩ := hEnc p _ _ hAdm.1 hAdm.2.1 (t.stack ++ st)
  obtain rfl := Option.some.inj (entered.symm.trans (Assistant.encodeEntry (Prompt.Encode.repeated s) call st))
  rw [encodeCost]
  apply (Calls.resumeOrStop (Q := fun acc' u => CallsEnd (K := K) Img.image Public.outcomes a st a.tid obs base acc' u)
    (b := b) (run K L a.tid current.current current.alone α obs acc) current ?_
    (fun _ _ _ no => no.elim)
    (fun u rs _ hFail => by
      obtain ⟨xs, hXs, rfl⟩ := logged
      have hCert : Nonempty (StoreFaultThread Img.instrs.knows Img.image a.tid u) := hFail.2.1
      exact CallsEnd.of_representedStoreFault rfl (Classical.choice hCert) (rs := xs ++ rs)
        (onFault u xs rs hXs hFail)
        (by simp only [callsObserved, List.flatMap_append, List.append_assoc]))).mono (by omega)
  intro o rs post _
  obtain ⟨abi, hLog, fee, count, room, apart, task', pipe⟩ :=
    Llama2c.BuildTokenizer.Encode.Returned.normalWithRoom (p := p) ready.entry post
  exact ⟨_, Assistant.afterEncode abi pc st, next o rs abi hLog fee count room apart task' pipe⟩

/-- Instantiate `encodeCallSegment` with the verified pipe- and timer-aware
    `encode` contract (`EncodeContract.budget`) and `Malloc.Public.malloc_satisfies`. -/
theorem encodeCallSegment
    {a : Public.Activation} {tokens : BitVec 64} {s : Prompt.Site} {pos : Nat}
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    {acc : List α} {v cArgs : Regs} {m cMem : KernelData} {bytes : Musl.Stdio.Formats.Bytes}
    (handoff : Prompt.Encode.Handoff s v m cArgs cMem bytes)
    (current : CallsTaskEntry cMem a.tid)
    (logged : Public.Logged obs base acc)
    (ready : Llama2c.BuildTokenizer.Encode.Ready
      ⟨a.launch, a.loop tokens, ⟨cArgs, cMem⟩, s, v, m, bytes, pos, Public.history, a.persistent, 0⟩)
    (onFault : ∀ u xs rs,
      Public.history.holds xs →
      Llama2c.BuildTokenizer.Encode.Failed K
        ⟨a.launch, a.loop tokens, ⟨cArgs, cMem⟩, s, v, m, bytes, pos, Public.history, a.persistent, 0⟩
        a.tid u rs →
      a.fault K a.tid u (xs ++ rs))
    (b : Nat)
    (next : ∀ o rs, (Call.mk cArgs cMem).Returns o → Public.history.holds rs →
      Loop.pipeSpent a.launch o.store ≤ Loop.pipeSpent a.launch cMem →
      Loop.CountEntry (a.loop tokens) (Prompt.Encode.repeated s) pos o.values o.store →
      Musl.Fmt.Region o.store (word o.values 4 - 232) 232 →
      Musl.Stdio.StackApart o.store a.files [(word o.values 4 - 8, 8)] →
      CallsTaskEntry o.store a.tid →
      (∃ H' pipePhase' epoch' user',
        Loop.PipeMemoryAt a.launch (a.loop tokens) o.store H' pipePhase' epoch' user' ∧
        a.persistent o.store) →
      CallsSegment L a.tid obs
        (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K) b
        (acc ++ callsObserved obs rs) (Assistant.guide (Prompt.Encode.repeated s)
          o.values o.store st)) :
    let t := Prompt.Encode.called (Prompt.Encode.repeated s) cArgs cMem
    CallsSegment L a.tid obs
      (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      (encodeCost + b) acc (t.withStack (t.stack ++ st)) :=
  encodeCallSegmentWithRoom (remNeed := 0) L st obs base handoff current logged ready onFault b
    (fun o rs abi hLog fee count room apart task' ⟨H', ph', ep', u', pm', pers', _, _, _⟩ =>
      next o rs abi hLog fee count room apart task' ⟨H', ph', ep', u', pm', pers'⟩)

/-- Package a proved `atEncode` callback under the exact `EncodePremises.ChatEncodePremises`
    interface. The callback remains polymorphic in observations and the frozen-machine
    lifting, matching the row's native-call continuation. -/
def chatEncodePremises
    {a : Public.Activation} (encodeCost : Nat)
    (atEncode : ∀ {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
      {α : Type} (obs : KernelState → Decision → List α) (base : List α)
      (tokens : BitVec 64) (s : Prompt.Site) (pos : Nat)
      {acc v m cArgs cMem H pipePhase b} {bytes : Musl.Stdio.Formats.Bytes},
      let again := Prompt.Encode.repeated s
      let call : Call := ⟨cArgs, cMem⟩
      Prompt.Encode.Handoff s v m cArgs cMem bytes →
      PipeStdioInv a.launch (FileHeap.owns H) a.files { a.launch.initial with external := cMem } →
      ChatInputAt a.launch { a.launch.initial with external := cMem } pipePhase →
      CallsTaskEntry cMem a.tid →
      Public.Logged obs base acc →
      a.persistent cMem →
      a.heapFacts cMem H →
      encodeReserveAt (a.loop tokens).sortedSlot pos cMem H →
      pos < 512 →
      (if again then ((word v 5).setWidth 32).toNat else 0) = pos →
      word v 4 = Alloc.sp a.caller →
      word v 13 = word a.caller.args 2 →
      savedControls v = savedControls a.caller.args →
      (v[22]'(by decide)).get 1 = 0 →
      memLoad m (word v 4 + 8) 64 = tokens →
      memLoad m (word v 4 + 32) 64 = word a.caller.args 6 →
      KeptBytes m cMem (Prompt.Encode.renderWrites s (word v 4) (bytes.length + 1) ++ [(word v 4 - 8, 8)]) →
      Output.Epilogue.Saved a.caller cMem →
      memLoad cMem (Alloc.sp a.caller + 8) 64 = tokens →
      memLoad cMem (Alloc.sp a.caller + 16) 64 = Alloc.sp a.caller + 656 →
      memLoad cMem (Alloc.sp a.caller + 24) 64 = word a.caller.args 7 →
      memLoad cMem (Alloc.sp a.caller + 32) 64 = word a.caller.args 6 →
      memLoad cMem (Alloc.sp a.caller + 44) 32 = 512 →
      (∃ bs, bytes = 91 :: bs ∧ bytes.length + 2 ≤ 1152) →
      (∃ user, user.length < 512 ∧ CString cMem (Alloc.sp a.caller + 656) user) →
      (∀ o rs, call.Returns o → Public.history.holds rs →
        Loop.pipeSpent a.launch o.store ≤ Loop.pipeSpent a.launch cMem →
        Loop.CountEntry (a.loop tokens) again pos o.values o.store →
        Musl.Fmt.Region o.store (word o.values 4 - 232) 232 →
        Musl.Stdio.StackApart o.store a.files [(word o.values 4 - 8, 8)] →
        CallsTaskEntry o.store a.tid →
        (∃ H' pipePhase' epoch' user',
          Loop.ReservedPipeMemoryAt a.launch (a.loop tokens) o.store H' pipePhase' epoch' user' (pos + 1) ∧
          a.persistent o.store) →
        CallsSegment L a.tid obs
          (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K) b
          (acc ++ callsObserved obs rs) (Assistant.guide again o.values o.store st)) →
      let t := Prompt.Encode.called again cArgs cMem
      CallsSegment L a.tid obs
        (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
        (encodeCost + b) acc (t.withStack (t.stack ++ st))) :
    ChatEncodePremises a :=
  ⟨encodeCost, atEncode⟩

end ProvableZdr.Llama2c.ChatLoop

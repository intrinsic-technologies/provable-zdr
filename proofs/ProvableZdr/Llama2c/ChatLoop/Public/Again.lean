import ProvableZdr.Llama2c.ChatLoop.Public.UserRead

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Loop Musl.Stdio Mallocng

/-- The recurring guide printf preserves the stored user text and the
    local template pointers that this path reloads. -/
structure AgainMemory (a : Activation) (tokens : BitVec 64) (v : Regs) (m : KernelData) : Prop
    extends UserMemory a tokens v m where
  previous : memLoad m (word v 4+16) 64=word v 4+656
  rendered : memLoad m (word v 4+48) 64=word v 4+1168
  format : memLoad m (word v 4+56) 64=word v 4+96
  text : CString m (word v 4+656) a.session.userLine

def MarkerAt {K : Knows} {α : Type} (a : Activation) (tokens : BitVec 64) (d : PromptCalls a.session)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (H : HeapState) (cap : Nat) (acc : List α) (v : Regs) (r : Call) : Prop :=
  ∃ f : Fgets.Marker, f.caller=r ∧ Guide.MarkerState f a.session H a.files ∧
    ∀ o rs, Fgets.markerSpec.post f o rs →
      history.holds rs ∧ outputUsed a.session o.store≤outputUsed a.session r.mem ∧
      ∀ w, Guide.ReadRegisters v w → RenderedAt (K:=K) a tokens d obs Q (acc++callsObserved obs rs)
        .repeatUser w o.store (plainPrompt a.session.userLine) H .eof cap

structure StickyAt {K : Knows} {α : Type} (a : Activation) (tokens : BitVec 64) (d : PromptCalls a.session)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (H : HeapState) (cap : Nat) (acc : List α) (v : Regs) (m : KernelData) (r : Call) : Prop where
  streams : StdioInv a.session (FileHeap.owns H) a.files .eof m
  quiet : NoArmedTimer m
  file : FileAccess m stdin
  globals : ∀ cell ∈ Refill.globalWords, Apart m cell.1 (cell.2/8) stdin Musl.Stdio.fileBytes
  apart : ∀ p, (p=stdout ∨ p=stderr ∨ ∃ f ∈ a.files, f.ptr=p) → Apart m p Musl.Stdio.fileBytes stdin Musl.Stdio.fileBytes
  encode : ∀ o w, FgetsSticky.Result r a.session H a.files o → Guide.ReadRegisters v w →
    RenderedAt (K:=K) a tokens d obs Q acc .repeatUser w o.store (plainPrompt a.session.userLine) H .eof cap

def AgainReadAt {K : Knows} {α : Type} (a : Activation) (tokens : BitVec 64) (d : PromptCalls a.session)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (H : HeapState) (phase : InputPhase) (cap : Nat) (acc : List α) (v : Regs) (m : KernelData) (r : Call) : Prop :=
  AgainMemory a tokens v m ∧
    (phase=.marker → MarkerAt (K:=K) a tokens d obs Q H cap acc v r) ∧
    (phase=.eof → StickyAt (K:=K) a tokens d obs Q H cap acc v m r)

def AgainLayout {K : Knows} {α : Type} (a : Activation) (d : PromptCalls a.session)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop) (base : List α) : Prop :=
  ∀ tokens pos acc v m H phase, 0<pos → pos<512 → State (a.loop tokens) pos v m → MemoryAt (a.loop tokens) m H phase →
    a.persistent m → Logged obs base acc → (word v 5).setWidth 32=BitVec.ofNat 32 pos →
    GuidePrintAt (K:=K) a d obs Q acc .again v m H phase
      (AgainReadAt (K:=K) a tokens d obs Q H phase (outputUsed a.session m+6))

/-- A later guide reads exactly the reached input phase. Only the marker
    read appends a reply. Both real encode calls resume at the original
    model position and the two guide strings add at most seventeen bytes. -/
theorem AgainLayout.count {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base acc : List α}
    {a d tokens pos v m} (admits : AgainLayout (K:=K) a d obs Q base)
    (later : 0<pos) (bound : pos<512) (state : State (a.loop tokens) pos v m)
    (alive : a.persistent m) (log : Logged obs base acc) (atPos : (word v 5).setWidth 32=BitVec.ofNat 32 pos)
    (systemFit : a.session.systemLine.length≤510) (userFit : a.session.userLine.length≤510) (st : Frames) (b : Nat)
    (next : CountNext L a tokens obs Q base true pos (outputUsed a.session m+guideBytes pos true) st b) :
    CallsSegment L a.tid obs Q (d.againCost+b) acc (Guide.start .again v m st) := by
  obtain ⟨H,phase,held⟩ := state.memory
  have guide := admits tokens pos acc v m H phase later bound state held alive log atPos
  let suffix := max (d.markerCost+d.sprintfLimit+34) (d.sprintfLimit+113)+(d.toCount+b)
  have game := guide.run (L:=L) held.input held.task st suffix (fun x k io r readAt args kept _ _ flag trace _ price cur => by
    obtain ⟨geo,marker,sticky⟩ := readAt
    have df : x[22].get 1=0 := flag ▸ state.df
    have before : Guide.BeforeUser true x k a.session.systemLine :=
      ⟨geo.room,geo.inputs,geo.aligned,geo.literals,geo.vector,geo.table,fun _ => geo.previous,
       fun _ => geo.rendered,fun _ => geo.format,(fun h => nomatch h),(fun h => nomatch h),systemFit,df⟩
    have regs : CallerRegs a x := (CallerRegs.afterRead ⟨state.stack,state.sampler,state.controls⟩ kept)
    have printed := log.append trace
    rw [show Guide.Site.again.bytes.length=6 from by decide +kernel] at price
    have count {observed : List α} (logged : Logged obs base observed) {w n values store}
        (admission : EncodeAt (K:=K) a tokens d obs Q observed true ⟨values,store⟩)
        (handoff : Prompt.Encode.Handoff .repeatUser w n values store (plainPrompt a.session.userLine))
        (saved : Guide.ReadRegisters x w) (ptr : word values 8=tokens)
        (cost : outputUsed a.session store≤outputUsed a.session m+6) (task : CallsTaskEntry store a.tid) :=
      EncodeAt.count (L:=L) (site:=.repeatUser) (c:=⟨values,store⟩) admission handoff (regs.afterRead saved)
        (pos:=pos) (by
          change ((word w 5).setWidth 32).toNat=pos
          rw [saved.position,kept.position,atPos,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
        ptr task st b (fun w' k' h ph rs entry memory live tr fee =>
          next _ w' k' h ph entry memory live (logged.append tr) (by
            change outputUsed a.session k'≤outputUsed a.session store+11 at fee
            have amount : guideBytes pos true=17 := by simp [guideBytes,Nat.ne_of_gt later]; decide +kernel
            rw [amount]; omega))
    rcases held.phaseAfterPrompt with h | h
    · obtain ⟨f,rfl,inv,after_⟩ := marker h
      have run := Guide.markerToEncode (L:=L) (obs:=obs) (Q:=Q) (acc:=_) d.markerRead before args inv geo.whole
        geo.text userFit d.sprintfRun d.sprintfLimit (d.toCount+b) (d.sprintfPrice true) st cur
        (fun o rs w values n post handoff frame tok array flags saved fee win current => by
          obtain ⟨tr,readFee,render⟩ := after_ o rs post
          have charge := Nat.le_trans fee (Nat.le_trans readFee price)
          have ptr := array.trans geo.array
          have enc := render w saved values n handoff frame (tok.trans geo.tokenizer) ptr (flags ▸ df) win charge current
          exact count (printed.append tr) enc handoff saved ptr charge current)
      exact run.mono (by unfold suffix; omega)
    · have inv := sticky h
      have run := Guide.stickyToEncodeWithRegisters (L:=L) (obs:=obs) (Q:=Q) (acc:=_) before args inv.streams inv.quiet
        geo.whole inv.file inv.globals inv.apart geo.text userFit d.sprintfRun d.sprintfLimit (d.toCount+b)
        (d.sprintfPrice true) st cur (fun o w values n post handoff frame tok array flags saved fee win current => by
          have charge := Nat.le_trans fee price
          have ptr := array.trans geo.array
          have enc := inv.encode o w post saved values n handoff frame (tok.trans geo.tokenizer) ptr (flags ▸ df) win charge current
          exact count printed enc handoff saved ptr charge current)
      exact run.mono (by unfold suffix; omega))
  exact game.mono (m:=d.againCost+b) (by unfold PromptCalls.againCost suffix; omega)

end ProvableZdr.Llama2c.ChatLoop.Public

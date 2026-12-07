import ProvableZdr.Llama2c.ChatLoop.Prompt.UserSlot

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio
open Fgets (Marker markerSpec)

theorem publicMarkerBudget : CallsBudgetAt Img.image "fgets" (readerSpec false markerSpec Marker.caller) 0 156 :=
  Fgets.marker_budget 0

structure MarkerWord (a : Marker) (p : Musl.Stdio.Ptr) (n : Nat) : Prop where
  stack : ∀ w∈StackWords.ranges a.caller (Fgets.allSpills a.caller), Apart a.caller.mem p n w.1 w.2
  nested : ∀ inner, Fgets.Child a.caller inner → Uflow.Keeps ⟨inner,a.op⟩ p n

structure MarkerState (a : Marker) (session : Session) (H : Mallocng.HeapState) (files : List OpenFileSlot) : Prop where
  ready : markerSpec.pre a a.caller.args a.caller.mem
  streams : StdioInv session (FileHeap.owns H) files .marker a.caller.mem
  tty : a.id=session.pty
  apart : StackApart a.caller.mem files (StackWords.ranges a.caller (Fgets.allSpills a.caller))
  nested : ∀ inner, Fgets.Child a.caller inner → Uflow.Retained inner files ∧
    ∀ v m, Uflow.AfterToread inner v m → ∀ reader, Uflow.Reader inner m reader → a.op.Retained reader files

theorem markerMemory {a : Marker} {o rs} (pre : markerSpec.pre a a.caller.args a.caller.mem)
    (post : markerSpec.post a o rs) : Memory.space o.store=Memory.space a.caller.mem ∧
      ∀ p bits, p.toNat+bits/8≤Memory.userLimit → MarkerWord a p (bits/8) →
        memLoad o.store p bits=memLoad a.caller.mem p bits := by
  obtain ⟨_,_,inner,out,child,hit,mem⟩ := post
  have ready := (pre.2.2.2 inner child).ready
  refine ⟨mem ▸ child.space ready hit,?_⟩
  intro p bits low geo
  have kept := (hit.boundary ready).2.2 p bits low (geo.nested inner child)
  rw [child.mem] at kept
  rw [mem]
  exact kept.trans ((Fgets.called_frame a.caller).load low geo.stack)

/-- The first VEOF returns null and leaves the previous user prompt in place,
    including its terminator. The unread gateway suffix persists at sticky EOF. -/
theorem markerString {a : Marker} {o rs bytes session H files}
    (g : MarkerState a session H files) (str : CString a.caller.mem (Fgets.dest a.caller) bytes)
    (layout : ∀ i≤bytes.length, MarkerWord a (Fgets.dest a.caller+BitVec.ofNat 64 i) 1)
    (post : markerSpec.post a o rs) :
    a.caller.Returns o ∧ word o.values 0=0 ∧ CString o.store (Fgets.dest a.caller) bytes ∧
    InputWindow session H files .eof o.store := by
  obtain ⟨view,keep⟩ := markerMemory g.ready post
  refine ⟨post.1,post.2.1,⟨str.1,⟨str.2.1.1,Accessible.of_space' view str.2.1.2⟩,?_⟩,
    eofWindow (Fgets.marker_preserve post g.ready g.streams g.tty g.apart g.nested)⟩
  intro i hi
  have bound : i≤bytes.length := by simp at hi; omega
  have pos := toNat_add_ofNat str.2.1.1 (show i<bytes.length+1 by omega)
  exact (keep _ 8 (by have := str.2.1.1; rw [pos]; omega) (layout i bound)).trans (str.2.2 i hi)

/-- Consume the real marker call and return to the repeated user template.
    The 156-decision marker budget, hardware return and two caller instructions
    account for all 159 decisions before the continuation. -/
theorem markerToTemplate {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base : List α}
    {a : Marker} {v m session H files bytes} {directed : Bool} {cost : Nat}
    (budget : CallsBudgetAt Img.image "fgets" (readerSpec directed markerSpec Marker.caller) 0 cost) (args : ReadArgs .again v m a.caller)
    (g : MarkerState a session H files) (str : CString a.caller.mem (Fgets.dest a.caller) bytes)
    (layout : ∀ i≤bytes.length, MarkerWord a (Fgets.dest a.caller+BitVec.ofNat 64 i) 1)
    (slot : Musl.Fmt.Region m (word v 4+16) 8) (apart : Apart m (word v 4+16) 8 (word v 4-8) 8)
    (saved : MarkerWord a (word v 4+16) 8) (st : List (Frame KernelData)) (task : CallsTaskEntry a.caller.mem tid) {b : Nat}
    (next : ∀ o rs w, markerSpec.post a o rs → a.caller.Returns o → word o.values 0=0 →
      CString o.store (Fgets.dest a.caller) bytes → InputWindow session H files .eof o.store →
      memLoad o.store (word w 4+16) 64=Fgets.dest a.caller → Keep o.values w → w[22]=o.values[22] → (directed=true → w[22]=v[22]) → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (base++callsObserved obs rs) (Strip.block .again .next w o.store st)) :
    CallsSegment L tid obs Q (cost+3+b) base (reading .again a.caller st) := by
  obtain ⟨t,entered,run⟩ := budget a a.caller.args a.caller.mem (Nat.le_refl 0) g.ready (readFrames .again st)
  obtain rfl := Option.some.inj (entered.symm.trans (readEntry .again a.caller st))
  have game := run K L tid task.current task.alone α obs base
  have done_ := Calls.resumeOrStop (Q:=Q) (b:=2+b) game task (fun o rs output current => by
    obtain ⟨post,direction⟩ := readerPost output
    obtain ⟨abi,zero,retained,window⟩ := markerString g str layout post
    obtain ⟨w,⟨j,bound,hops⟩,kept,df⟩ := LineCall.eof .again o.values o.store st zero
    have rsp : word w 4=word v 4 := by
      apply (congrArg (Value.get 64) kept.2.1).trans
      apply abi.2.1.trans
      rw [args.rsp]; bv_omega
    have atSlot := (markerMemory g.ready post).2 (word v 4+16) 64 slot.read.1 saved
    have pointer : memLoad o.store (word w 4+16) 64=Fgets.dest a.caller := by
      rw [rsp]; exact atSlot.trans (passedWord args (by decide) slot apart)
    have tail_ := next o rs w post abi zero retained window pointer kept df (fun h => df.trans ((direction h).trans args.df)) current
    exact ⟨_,LineCall.resume args abi st,
      (CallsInvariant.steps (fun site => site "chat" _ 27 _ ForwardSite.lookup rfl) hops tail_).mono (by omega)⟩)
    (fun _ _ _ h => False.elim h) (fun _ _ _ h => False.elim h)
  exact done_.mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Guide

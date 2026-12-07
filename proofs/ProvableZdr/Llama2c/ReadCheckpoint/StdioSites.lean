import ProvableZdr.Llama2c.ReadCheckpoint.OpenAtBlock
import ProvableZdr.Llama2c.ReadCheckpoint.CloseAtBlock

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- The complete invariant contract result at the fopen return PC, including
the original reply list even when opening or allocating the FILE fails. -/
def OpenedStream (a : Fopen.InvariantContext) (tid : Tid) : State :=
  fun v m rs => (Fopen.invariantSpec tid).post a ⟨v,some ⟨64,0x401f8c⟩,m⟩ rs

theorem AtEntry.start {S : Callees} (plan : Plan S) {c initial entryTid body s E H tp above phase tid}
    (h : AtEntry c initial entryTid body s E H tp above phase tid) :
    Calls plan (relax (Fopen.invariantSpec tid)) (fopenArgs c.args) (entryStore c) 0x401f8c
      (OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid) [] := by
  let a := openContext c initial entryTid body s E H tp (above+96) phase
  refine ⟨a, Nat.zero_le _, h.fopen, ?_, fun _ _ _ f => f.elim, fun _ _ _ _ f => f.elim, Or.inl rfl⟩
  intro o rs post
  have ret : a.caller.ret = 0x401f8c := (openReturn h.heap.window).2
  have tag := post.1.1.1.trans (congrArg (fun pc => some (⟨64,pc⟩ : Value)) ret)
  obtain ⟨v,t,m⟩ := o
  dsimp at tag
  subst t
  exact ⟨rfl, by rw [List.nil_append]; exact post⟩

/-- Closing remembers the old state and the split of the reply history. The
suffix comes with the exact free outcome, surviving heap and empty FILE list. -/
def ClosedStream (before : State) (s : Session) (E : HeapEnv) (tp : Ptr) (above : Nat)
    (phase : InputPhase) (tid : Tid) : State := fun v' m' rs =>
  ∃ v m rs₀ H w suffix, before v m rs₀ ∧ Told s E H tp above phase tid v m ∧ FileArgs v w ∧
    rs = rs₀ ++ suffix ∧ (Fclose.invariantSpec tid).post
      (closeContext ⟨w,closeStore v m⟩ s E H tp above phase) ⟨v',some ⟨64,0x402083⟩,m'⟩ suffix

/-- Remember which heap was passed to the fclose invocation in this history. -/
def ClosedOn (H : HeapState) (before : State) (s : Session) (E : HeapEnv) (tp : Ptr)
    (above : Nat) (phase : InputPhase) (tid : Tid) : State := fun v' m' rs =>
  ∃ v m rs₀ w suffix, before v m rs₀ ∧ Told s E H tp above phase tid v m ∧ FileArgs v w ∧
    rs=rs₀++suffix ∧ (Fclose.invariantSpec tid).post
      (closeContext ⟨w,closeStore v m⟩ s E H tp above phase) ⟨v',some ⟨64,0x402083⟩,m'⟩ suffix

def ClosedWith (track : HeapState → Prop) (before : State) (s : Session) (E : HeapEnv) (tp : Ptr)
    (above : Nat) (phase : InputPhase) (tid : Tid) : State :=
  fun v m rs => ∃ H, track H ∧ ClosedOn H before s E tp above phase tid v m rs

theorem ClosedOn.forget {H before s E tp above phase tid v m rs}
    (h : ClosedOn H before s E tp above phase tid v m rs) : ClosedStream before s E tp above phase tid v m rs := by
  obtain ⟨u,k,prior,w,suffix,history⟩ := h
  exact ⟨u,k,prior,H,w,suffix,history⟩

theorem ClosedWith.forget {track before s E tp above phase tid v m rs}
    (h : ClosedWith track before s E tp above phase tid v m rs) : ClosedStream before s E tp above phase tid v m rs := by
  obtain ⟨_,_,selected⟩ := h
  exact selected.forget

theorem checkpointCloseWith {S : Callees} (plan : Plan S) {s E tp above phase tid}
    {before : State} (track : HeapState → Prop) (ready : ∀ v m rs, before v m rs → ∃ H, track H ∧ Told s E H tp above phase tid v m) :
    ∀ v m rs, before v m rs → Writable code m (word v 13) 8 ∧ Writable code m (slot v) 8 ∧
      ∀ w, FileArgs v w → Calls plan (relax (Fclose.invariantSpec tid)) w (closeStore v m)
        0x402083 (ClosedWith track before s E tp above phase tid) rs := by
  intro v m rs state
  obtain ⟨H,tracked,h⟩ := ready _ _ _ state
  refine ⟨h.sizeWrite,h.returnWrite,?_⟩
  intro w args
  let a := closeContext ⟨w,closeStore v m⟩ s E H tp above phase
  obtain ⟨pre,ret⟩ := h.fclose args
  refine ⟨a, Nat.zero_le _, pre, ?_, fun _ _ _ f => f.elim, fun _ _ _ _ f => f.elim, Or.inl rfl⟩
  intro o suffix post
  have tag := post.1.1.1.trans (congrArg (fun pc => some (⟨64,pc⟩ : Value)) ret)
  obtain ⟨v',t,m'⟩ := o
  dsimp at tag
  subst t
  exact ⟨rfl,H,tracked,v,m,rs,w,suffix,state,h,args,rfl,post⟩

theorem checkpointClose {S : Callees} (plan : Plan S) {s E tp above phase tid}
    {before : State} (ready : ∀ v m rs, before v m rs → ∃ H, Told s E H tp above phase tid v m) :
    ∀ v m rs, before v m rs → Writable code m (word v 13) 8 ∧ Writable code m (slot v) 8 ∧
      ∀ w, FileArgs v w → Calls plan (relax (Fclose.invariantSpec tid)) w (closeStore v m)
        0x402083 (ClosedStream before s E tp above phase tid) rs := by
  intro v m rs st
  have tracked u k prior (uReady : before u k prior) : ∃ H, True ∧ Told s E H tp above phase tid u k := by
    obtain ⟨J,h⟩ := ready u k prior uReady
    exact ⟨J,trivial,h⟩
  obtain ⟨size,push,call⟩ := checkpointCloseWith plan (fun _ => True) tracked v m rs st
  refine ⟨size,push,?_⟩
  intro w args
  obtain ⟨ctx,limit,pre,post,exit_,fault,df⟩ := call w args
  exact ⟨ctx,limit,pre,fun o suffix h => ⟨(post o suffix h).1,(post o suffix h).2.forget⟩,exit_,fault,df⟩

end ProvableZdr.Llama2c.ReadCheckpoint

import ProvableZdr.Llama2c.Main.LegPlans.Prepare
import ProvableZdr.Llama2c.Main.LegPlans.Return
import ProvableZdr.Llama2c.Calls.Transformer.Run
import ProvableZdr.Llama2c.ReadCheckpoint.Lift
import ProvableZdr.Llama2c.Musl.Stdio.HeapTail

namespace ProvableZdr.Llama2c.Main.LegPlans
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main

abbrev Replies := List (KernelState × Decision)

structure Callees where
  reader : CallsSpec true
  state : CallsSpec true
  tokenizer : CallsSpec true
  chat : CallsSpec true
  freeTokenizer : CallsSpec true
  freeTransformer : CallsSpec true
  rule : KernelState × Decision → Prop

noncomputable def Callees.spec (S : Callees) : Site → CallsSpec true
  | .transformer => Calls.Transformer.spec S.reader S.state
  | .tokenizer => S.tokenizer
  | .sampler => Llama2c.ReadCheckpoint.relax (Mallocng.mallocSpec S.rule)
  | .chat => S.chat
  | .freeSampler => Llama2c.ReadCheckpoint.relax (Mallocng.freeSpec S.rule)
  | .freeTokenizer => S.freeTokenizer
  | .freeTransformer => S.freeTransformer

structure Callees.Sat (S : Callees) : Prop where
  reader : SatisfiesCalls Img.image "read_checkpoint" S.reader
  state : SatisfiesCalls Img.image "malloc_run_state" S.state
  tokenizer : SatisfiesCalls Img.image "build_tokenizer" S.tokenizer
  chat : SatisfiesCalls Img.image "chat" S.chat
  heap : Mallocng.HeapContracts Img.image S.rule
  freeTokenizer : SatisfiesCalls Img.image "free_tokenizer" S.freeTokenizer
  freeTransformer : SatisfiesCalls Img.image "free_transformer" S.freeTransformer

theorem Callees.Sat.site {S : Callees} (h : S.Sat) (s : Site) : SatisfiesCalls Img.image s.name (S.spec s) := by
  cases s with
  | transformer => exact Calls.Transformer.contract h.reader h.state
  | tokenizer => exact h.tokenizer
  | chat => exact h.chat
  | freeTokenizer => exact h.freeTokenizer
  | freeTransformer => exact h.freeTransformer
  | sampler =>
    apply Llama2c.ReadCheckpoint.relax_satisfies
    intro lim; obtain ⟨n,body⟩ := h.heap.malloc lim
    exact ⟨1+n,Musl.Stdio.FileHeap.publicBudget false body⟩
  | freeSampler =>
    apply Llama2c.ReadCheckpoint.relax_satisfies
    intro lim; obtain ⟨n,body⟩ := h.heap.free lim
    exact ⟨1+n,Musl.Stdio.FileHeap.publicBudget true body⟩

def Site.next : Site → Option Site
  | .transformer => some .tokenizer | .tokenizer => some .sampler | .sampler => some .chat
  | .chat => some .freeSampler | .freeSampler => some .freeTokenizer | .freeTokenizer => some .freeTransformer
  | .freeTransformer => none

noncomputable def point : Option Site → Regs → KernelData → Frames → Thread KernelData
  | some s,v,m,outer => s.start v m outer
  | none,v,m,outer => bodyAt 30 (b30 Img.place_main) v m outer

theorem Site.continuation (s : Site) (o : Out) (outer : Frames) :
    s.back o outer=point s.next o.values o.store outer := by cases s <;> rfl

def releaseSites : List Site := [.transformer,.tokenizer,.sampler,.chat,.freeSampler,.freeTokenizer,.freeTransformer]

inductive Route : Option Site → List Site → Prop
  | endAt : Route none []
  | call (s : Site) {rest} : Route s.next rest → Route (some s) (s::rest)

theorem releaseRoute : Route (some .transformer) releaseSites :=
  .call _ (.call _ (.call _ (.call _ (.call _ (.call _ (.call _ .endAt))))))

structure Plan where
  caller : Call
  limit : Nat
  holds : Option Site → Regs → KernelData → Replies → Prop
  returns : Out → Replies → Prop
  exits : Tid → Thread KernelData → Replies → Prop
  faults : Knows → Tid → Thread KernelData → Replies → Prop

structure Admission (S : Callees) (p : Plan) (s : Site) (c : Call) (rs : Replies) (x : (S.spec s).Ctx) : Prop where
  pre : (S.spec s).pre x c.args c.mem
  size : (S.spec s).size x≤p.limit
  post : ∀ o io, (S.spec s).post x o io → c.Returns o ∧ p.holds s.next o.values o.store (rs++io)
  exit : ∀ tid u io, (S.spec s).exit x tid u io → p.exits tid u (rs++io)
  fault : ∀ K tid u io, (S.spec s).fault K x tid u io → p.faults K tid u (rs++io)
  faultMap : Calls.ImageFaultMap (S.spec s)

structure Ready (S : Callees) (p : Plan) : Prop where
  layout : ∀ s, s ≠ .transformer → ∀ v m rs, p.holds (some s) v m rs → Layout s v m
  callee : ∀ s v m rs, p.holds (some s) v m rs → ∀ c, Arguments s v m c → c.ret=s.pc →
    ∃ x, Admission S p s c rs x
  finish : ∀ v m rs, p.holds none v m rs → ReturnFrame p.caller v m ∧ NoArmedTimer m ∧
    ∀ o, p.caller.Returns o → word o.values 0=0 → o.store=m → o.values[22]=v[22] → p.returns o rs

noncomputable def price (S : Callees) (lim : Nat) : List Site → Nat
  | [] => 9
  | s::rest => s.cost + callsBudget Img.image s.name (S.spec s) lim + (price S lim rest + 1)

def normal (p : Plan) (o : Out) (rs : Replies) : Prop :=
  p.caller.Returns o ∧ word o.values 0=0 ∧ p.returns o rs

/-- From the parsed seed check to the runtime return, including every early
    exit or certified store fault of the seven reached calls. -/
theorem chain {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {base : List α} {S : Callees} {p : Plan} {lim : Nat}
    (sat : S.Sat) (h : Ready S p) (budget : p.limit≤lim) (outer : Frames)
    (ret : ∀ o u rs, ReturnThread Img.image outer o u → normal p o rs → Q (base++callsObserved obs rs) u)
    (exit : ∀ u rs, Calls.Stopped Img.image tid u → p.exits tid u rs → Q (base++callsObserved obs rs) u)
    (fault : ∀ u rs, Calls.ImageFaultEvidence K Img.image tid u → p.faults K tid u rs → Q (base++callsObserved obs rs) u)
    {s rest} (route : Route s rest) {v m rs} (ok : p.holds s v m rs) (active : CallsTaskEntry m tid)
    (firstLayout : s=some .transformer → Layout .transformer v m) :
    CallsSegment L tid obs Q (price S lim rest) (base++callsObserved obs rs) (point s v m outer) := by
  induction route generalizing v m rs with
  | endAt =>
    obtain ⟨frame,quiet,done_⟩ := h.finish v m rs ok
    exact returnGame outer frame quiet (fun o u here abi zero store df =>
      ret o u rs here ⟨abi,zero,done_ o abi zero store df⟩)
  | call s _ ih =>
    have machine : Layout s v m := by
      by_cases first : s=.transformer
      · subst s; exact firstLayout rfl
      · exact h.layout s first v m rs ok
    obtain ⟨c,args,entered⟩ := prepare s v m outer machine
    obtain ⟨x,admits⟩ := h.callee _ _ _ _ ok c args entered.returnWord
    have sync (io : Replies) : (base++callsObserved obs rs)++callsObserved obs io=base++callsObserved obs (rs++io) := by
      simp [callsObserved,List.flatMap_append]
    apply atCall entered (fun loc => loc "main" _ s.label _ lookup (by cases s <;> rfl)) (sat.site s)
      x (Nat.le_trans admits.size budget) admits.pre active
    · intro o io post current
      obtain ⟨abi,valid⟩ := admits.post o io post
      exact ⟨abi,by rw [s.continuation,sync]; exact ih valid current (by cases s <;> simp [Site.next])⟩
    · intro u io stopped ended; rw [sync]; exact exit u _ stopped (admits.exit tid u io ended)
    · intro u io certified failed; rw [sync]; exact fault u _ (Calls.imageFaultEvidence admits.faultMap certified) (admits.fault K tid u io failed)

end ProvableZdr.Llama2c.Main.LegPlans

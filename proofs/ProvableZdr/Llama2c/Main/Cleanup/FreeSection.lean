import ProvableZdr.Llama2c.Main.Cleanup.FreeExpiry

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 12000

variable {l : Launch} {site : Site} {S : CallsSpec false} {c : S.Ctx} {entry : List Decision}
  {start : State Img.image} {stack : List (Frame KernelData)} {cap : Nat}

abbrev SectionActive (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State Img.image) (stack : List (Frame KernelData)) (cap : Nat) (p : List Decision) (x : State Img.image) :=
  ∃ n acc, AllocatorInterior l Img.instrs entry start stack (entry++p) x ∧ NativeReplies l entry (entry++p) acc ∧
    AllocatorRank l S c stack n acc x ∧ n+armedCount x.machine.external≤cap

/-- The suffix begins at this invocation's first physical RET. Its invariant
    can represent another free, including one reached at the same call site. -/
structure FreeSectionEnd (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State Img.image) (stack : List (Frame KernelData)) (Q : List Decision → State Img.image → Prop) : Prop where
  active : ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x →
    Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine
  pop : ∀ {now x acc u o}, AllocatorInterior l Img.instrs entry start stack now x →
    NativeReplies l entry now acc → Agrees Img.instrs.lifting x → Running x l.tid u →
    ReturnThread Img.image stack o u → S.post c o acc → ∃ v, Thread.ret Img.image stack o=.next v ∧
      ∀ i y, (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] →
        Agrees Img.instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid → Q (now++[.run i]) y

theorem FreeSectionEnd.map {Q R : List Decision → State Img.image → Prop}
    (end_ : FreeSectionEnd l S c entry start stack Q) (f : ∀ {now x}, Q now x → R now x) :
    FreeSectionEnd l S c entry start stack R where
  active := end_.active
  pop := fun inside log ag run ret post => by
    obtain ⟨v,pop,back⟩ := end_.pop inside log ag run ret post
    exact ⟨v,pop,fun i y go a r k => f (back i y go a r k)⟩

abbrev FreeSectionAt (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State Img.image) (stack : List (Frame KernelData)) (cap : Nat)
    (Q : List Decision → State Img.image → Prop) (p : List Decision) (x : State Img.image) :=
  SectionActive l S c entry start stack cap p x ∨ Q (entry++p) x

/-- Compose a native allocator walk with the caller's remaining walk. Before
    the RET the rank belongs to the allocator. After the RET the suffix owns
    every decision, including timer expiries and the next allocator entry. -/
def FreeSectionEnd.walk {outer : KernelState} {Q : List Decision → State Img.image → Prop} {reserve}
    (end_ : FreeSectionEnd l S c entry start stack
      (fun now x => Q now x ∧ ExpiryContinuation l (RowStop l site outer) x.machine reserve))
    (suffix : RowWalk l site outer Img.instrs Q)
    (walked : ScratchDepth.Interior.Walked l entry start stack) (forms : FreeUserForms l entry start stack)
    (ranked : ScratchDepth.Interior.RankedReturn l entry start stack S c) (noExit : ∀ u rs, ¬S.exit c l.tid u rs)
    (cap : Nat) (room : suffix.budget≤reserve+cap) :
    RowWalk l site outer Img.instrs (FreeSectionAt l S c entry start stack cap Q) where
  safe := fun h => h.elim (fun ⟨_,_,inside,_,_,_⟩ => (end_.active inside).1) (fun next => suffix.safe next)
  pipe := fun h => h.elim (fun ⟨_,_,inside,_,_,_⟩ => (end_.active inside).2) (fun next => suffix.pipe next)
  request := by
    intro p x e h early req
    rcases h with ⟨_,_,inside,_,_,_⟩|next
    · exact (freeNoPipe walked inside req).elim
    · exact suffix.request next early req
  observe := by
    intro p x y d h early plain go
    rcases h with ⟨_,_,inside,_,_,_⟩|next
    · exact freeObserved walked forms inside go
    · exact suffix.observe next early plain go
  step := by
    intro p x y d h early go effects
    rcases h with ⟨n,acc,inside,hist,rank,bound⟩|next
    case inr => exact .inr (by simpa only [List.append_assoc] using suffix.step next early go effects)
    have ag : Agrees Img.instrs.lifting x := by
      cases rank with
      | running agrees _ _ _ => exact agrees
      | pending _ call _ _ => exact call.agrees
    have here (j a) (remains : AllocatorInterior l Img.instrs entry start stack ((entry++p)++[d]) y)
        (log : NativeReplies l entry ((entry++p)++[d]) a) (r : AllocatorRank l S c stack j a y)
        (room : j+armedCount y.machine.external≤cap) : FreeSectionAt l S c entry start stack cap Q (p++[d]) y := by
      exact .inl ⟨j,a,by simpa only [List.append_assoc] using remains,by simpa only [List.append_assoc] using log,r,room⟩
    by_cases ext : External d
    · obtain ⟨zombies,sockets⟩ := freeExternal walked inside
      cases d with
      | trigger f a =>
        rcases ag.trigger_every f a with rejected|⟨_,_,_,_,_,_,_,fired,decrease⟩
        · rw [rejected] at go; contradiction
        rw [go] at fired
        cases fired
        have nonret : ¬AllocatorRetDecision l stack x (.trigger f a) := by rintro ⟨_,_,_,bad,_⟩; cases bad
        exact here n acc (inside.step nonret go) (hist.step _) (rank.expiry ranked inside go) (by omega)
      | network id e => rw [vm_reject (engine_network_absent id e (sockets id))] at go; contradiction
      | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid zombies)] at go; contradiction
      | _ => contradiction
    have motion := rank.ordinary (stop:=Q)
      inside hist ranked.native.post noExit ((end_.map (R:=Q) (fun h => h.1)).pop inside hist)
    rcases motion.2 d (noOutsidePipeActions_of_ne fun _ hid => by
        subst hid; exact engine_externalPipeEnd_ne_next (step_next go).1) ext with
      rejected|⟨tid,rfl,scheduled⟩|⟨z,moved,proof,rest⟩
    · rw [vm_reject rejected] at go; contradiction
    · rw [go] at scheduled
      cases scheduled
      have nonret : ¬AllocatorRetDecision l stack x (.schedule tid) := by rintro ⟨_,_,_,bad,_⟩; cases bad
      exact here n acc (inside.step nonret go) (hist.step _) rank bound
    · rw [go] at moved
      cases moved
      rcases rest with stopped|⟨j,lt,remains,rank'⟩
      · exact .inr (by simpa only [List.append_assoc] using stopped)
      have same : y.machine.external.openFiles=x.machine.external.openFiles := by
        rcases proof with ⟨a,rfl⟩|same
        · exact freeReplyFiles walked inside go
        · exact same
      have count : armedCount y.machine.external=armedCount x.machine.external := by
        unfold armedCount armedTimers; rw [same]
      have log := hist.step d
      rw [inside.physical.2] at log
      exact here j _ remains log rank' (by omega)
  budget := reserve+cap
  reads := by
    intro p x h early
    rcases h with ⟨_,_,inside,_,_,_⟩|next
    · exact freeReads walked inside
    · exact suffix.reads next early
  calls := by
    intro p x h early
    rcases h with ⟨_,_,inside,_,_,_⟩|next
    · exact freeCalls walked inside
    · exact suffix.calls next early
  externalStep := by
    intro p x d h ext
    rcases h with ⟨n,acc,inside,log,rank,room⟩|next
    · let F : FreeExpiryFrame l S c entry start stack (RowStop l site outer) reserve (fun _ _ => True) := {
        safe := fun i _ => (end_.active i).1
        keep := fun _ _ _ _ => trivial
        returned := fun i _ hist ag run ret post => by
          obtain ⟨v,step,done_⟩ := end_.pop i hist ag run ret post
          exact ⟨v,step,fun j y go ha hr ho => (done_ j y go ha hr ho).2⟩ }
      exact F.externalStep walked forms ranked noExit inside trivial log rank (by omega) ext
    · rcases suffix.externalStep next ext with rejected|⟨f,a,y,eqn,moved,inv,j,live,bound⟩
      · exact .inl rejected
      · exact .inr ⟨f,a,y,eqn,moved,inv,j,live,Nat.le_trans bound room⟩

end ProvableZdr.Llama2c.Main.Cleanup

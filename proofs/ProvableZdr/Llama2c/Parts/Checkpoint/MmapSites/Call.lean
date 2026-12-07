import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointUnpaid
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Musl.Stdio Musl.Stdio.Interior Img Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure
open Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointSiteStages
open Llama2c.Main.BuildTokenizerSampler Mallocng.ScratchDepth.Interior

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

abbrev Suffix (pin : Pin) (l : Launch) (q : List Decision) : Prop :=
  ∀ tail, (Ladder.trace P l.initial (q ++ tail)).ending = .exhausted →
    SiteFacts l (q ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ pin l (q ++ front)

private theorem prefixStep {pin : Pin} {l q d tail}
    (h : SiteFacts l ((q ++ [d]) ++ tail) ∨
      ∃ p r, tail = p ++ r ∧ pin l ((q ++ [d]) ++ p)) :
    SiteFacts l (q ++ d :: tail) ∨ ∃ p r, d :: tail = p ++ r ∧ pin l (q ++ p) := by
  rcases h with h | ⟨p,r,rfl,h⟩
  · exact .inl (by simpa using h)
  · exact .inr ⟨d :: p,r,rfl,by simpa using h⟩

private theorem coverCall {l : Launch} {a : Mmap.MmapFile.Activation} {ds x stack pin}
    (ob : CallObligations l mmapSpec a ds x stack)
    (ranked : GenericRankedReturnLogged l ds x stack mmapSpec a)
    (pop : ∀ {o rs}, mmapSpec.post a o rs → ∃ v, Thread.ret image stack o = .next v)
    (finish : ∀ {p z acc t o v i y},
      AllocatorInterior l instrs ds x stack (ds ++ p) z → NativeReplies l ds (ds ++ p) acc →
      Running z l.tid t → ReturnThread image stack o t → mmapSpec.post a o acc →
      Thread.ret image stack o = .next v →
      (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
      Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      ReaderPhysical l y.machine → KernelFacts l y.machine → Suffix pin l ((ds ++ p) ++ [.run i]))
    {p y k acc} (inside : AllocatorInterior l instrs ds x stack (ds ++ p) y)
    (log : NativeReplies l ds (ds ++ p) acc) (rank : ScopedRank l mmapSpec a stack k acc y)
    (phys : ReaderPhysical l y.machine) (kern : KernelFacts l y.machine) : Suffix pin l (ds ++ p) := by
  intro tail
  induction tail generalizing p y k acc with
  | nil => intro _; exact .inl (by simpa using ob.interior inside)
  | cons d tail ih =>
    intro live
    apply prefixStep
    have rest : (Ladder.trace P l.initial (((ds ++ p) ++ [d]) ++ tail)).ending = .exhausted := by
      simpa using live
    have rejected (h : Engine.step P y.machine d = .reject) : False := by
      obtain ⟨_,_,go,_⟩ := prefixSuccessor live
      rw [inside.physical.2,h] at go
      cases go
    have inv {d z} (go : (linuxUserVM image instrs.knows).step y d = .next z []) :=
      ob.stepInv inside log rank phys kern
        (fun run ret => pop (ranked.post inside log run ret)) go
    have advance {z k'} (go : (linuxUserVM image instrs.knows).step y d = .next z [])
        (next : AllocatorInterior l instrs ds x stack ((ds ++ p) ++ [d]) z)
        (rank' : ScopedRank l mmapSpec a stack k' (replyAfter acc y.machine d) z) :
        SiteFacts l (((ds ++ p) ++ [d]) ++ tail) ∨ ∃ front r, tail = front ++ r ∧ pin l (((ds ++ p) ++ [d]) ++ front) := by
      obtain ⟨ph,ke⟩ := inv go
      have log' := log.step d
      rw [inside.physical.2] at log'
      rw [List.append_assoc] at next log'
      simpa only [← List.append_assoc] using ih next log' rank' ph ke (by simpa only [← List.append_assoc] using rest)
    by_cases ext : External d
    · cases d with
      | reapExternal pid => exact (rejected (engine_reap_noExternalZombie pid kern.staged.choose_spec.choose_spec.1.zombies)).elim
      | network id ev => exact (rejected (engine_network_absent id ev (kern.socketAbsent id))).elim
      | trigger f ans =>
        rcases rank.agrees.trigger_every f ans with no | ⟨_,_,_,_,_,_,_,go,_⟩
        · exact (rejected (step_reject.mp no)).elim
        exact advance go (inside.step (by rintro ⟨_,_,_,hh,_⟩; cases hh) go)
          (rank.expiryLogged ranked inside log go)
      | _ => contradiction
    obtain ⟨_,move⟩ := rank.ordinary (stop := fun pos _ => Suffix pin l pos)
      inside log ranked.post (fun _ _ h => h)
      (fun _ _ go => advanceOfProductive (step_next go).1 rfl)
      (fun _ run ret post => by
        obtain ⟨v,h⟩ := pop post
        exact ⟨v,h,fun i z go ag run' only => finish inside log run ret post h go ag run' only (inv go).1 (inv go).2⟩)
    rcases move d (passive_of_exhausted P l.initial _ live d (by simp)) ext with no | ⟨tid,rfl,go⟩ | ⟨z,go,_,result⟩
    · exact (rejected no).elim
    · exact advance go (inside.step (by rintro ⟨_,_,_,hh,_⟩; cases hh) go) rank
    · rcases result with fin | ⟨_,_,next,rk⟩
      · exact fin tail rest
      · exact advance go next rk


theorem timerPost {a o rs} (post : mmapSpec.post a o rs) : Mmap.MmapFile.timerFileSpec.post a o rs := by
  obtain ⟨nom,h,t,e⟩ := post
  rw [e]
  suffices ∀ {m k}, TimersExpired m k → Mmap.MmapFile.timerFileSpec.post a {nom with store := m} rs →
      Mmap.MmapFile.timerFileSpec.post a {nom with store := k} rs from this t h
  intro m k time
  induction time with
  | refl => exact id
  | expire tm hf ht hd _ ih => exact fun prev => ih (Mmap.MmapFile.fpost_kept nom _ _ _ _ _ _ hf ht hd prev)

theorem returnedAbi {a o rs} (post : mmapSpec.post a o rs) : a.caller.Returns o := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,abi,_⟩ := timerPost post
  exact abi

noncomputable abbrev TestThread (o : Fdopen.Out) := block 20 (Fn.read_checkpoint.b20 place_read_checkpoint) o.values o.store []

abbrev outer := frames 20 0x4020b6 []

noncomputable abbrev mmapBudget := callsBudget image "__mmap" mmapSpec 0

structure MmapCall (l : Launch) (ds0 : List Decision) (H0 : Mallocng.HeapState)
    (ds : List Decision) (a : Mmap.MmapFile.Activation) (x : State image) (t : Thread KernelData) : Prop where
  obligations : CallObligations l mmapSpec a ds x outer
  ranked : GenericRankedReturnLogged l ds x outer mmapSpec a
  path : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs mmapSpec a outer) mmapBudget [] t
  pop : ∀ {o rs}, mmapSpec.post a o rs → Thread.ret image outer o = .next (TestThread o)
  returned : ∀ {p z i y o rs}, AllocatorInterior l instrs ds x outer (ds ++ p) z →
    mmapSpec.post a o rs → (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
    Agrees instrs.lifting y → Running y l.tid (TestThread o) →
    ReaderPhysical l y.machine → KernelFacts l y.machine →
    ReaderFrame l ds0 H0 .mapped ((ds ++ p) ++ [.run i]) y.machine ∧ ReaderSentinels l ds0 y.machine.external

theorem mmapCall {l ds0 H0 ds a x t}
    (rules : LocalRules) (atX : AtThread l ds0 H0 .reopened ds x t)
    (pre : mmapSpec.pre a a.caller.args x.machine.external) (retPc : a.caller.ret = 0x4020b6)
    (regs : ReaderCallEntry l ds0 a.caller.args)
    (sent : ReaderSentinels l ds0 x.machine.external)
    (ent : Thread.enterFn image "__mmap" a.caller.args x.machine.external (frames 20 0x4020b6 []) = some t) :
    MmapCall l ds0 H0 ds a x t := by
  let frame := atX.frame
  have entry : CallEntry l "__mmap" a.caller.args ds x t (frames 20 0x4020b6 []) :=
    ⟨ent,frame.ex,frame.at_,atX.agrees,atX.running,atX.only,frame.physical,frame.kernel⟩
  have stack : word a.caller.args 4 = reg x.machine .rsp := by
    have run := atX.running
    rw [Thread.enterFn_of_func Musl.Mman.func___mmap] at ent
    cases ent
    exact congrArg (Value.get 64) ((running_relation atX.agrees run).boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Fn.__mmap.live 0); decide +kernel)).2
  have floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    rw [← stack,regs.rsp]
    have low := frame.statics.floor
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ _; omega))]
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0).toNat - 96
    omega
  obtain ⟨_,_,one,_,_⟩ := frame.kernel.staged
  have ranked := mmapRankedReturn (entry := ds) pre frame.kernel.quiet.current frame.kernel.noKvm
    ent atX.agrees atX.running atX.only floor frame.kernel.socketAbsent one.zombies
  have walk := mmapWalked (entry := ds) pre frame.kernel.quiet.current frame.kernel.noKvm
    ent atX.agrees atX.running atX.only floor frame.kernel.socketAbsent one.zombies
  have pop {o rs} (post : mmapSpec.post a o rs) :
      Thread.ret image (frames 20 0x4020b6 []) o = .next (TestThread o) :=
    retTo rfl (retPc ▸ (returnedAbi post).1)
  have ob := rules.checkpointMmapObligations l frame pre rfl regs entry
  obtain ⟨u,entered,seg⟩ := mmapSpec_satisfies.budget _ a _ _ (Nat.le_refl _) pre (frames 20 0x4020b6 [])
  cases Option.some.inj (entered.symm.trans ent)
  obtain ⟨_,progress,_,initial⟩ := seg instrs.knows instrs.lifting l.tid atX.running.current atX.only _ ReplyHistory []
  refine ⟨ob,ranked,progress.callSteps _ [] _ initial,@pop,?_⟩
  intro p z i y o rs inside post go ag run ph ker
  have nx := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
  have fr := rules.afterMmap l frame pre rfl regs entry post
    ((List.prefix_append ds p).trans (List.prefix_append _ _)) nx.1 nx.2
    (walk.noEntry_next checkpointNoHeapClosure_excludesHeap inside _)
    (running_relation ag run).store ph ker
  have sentAfter := rules.afterMmapSentinels l frame sent pre rfl regs entry post
    ((List.prefix_append ds p).trans (List.prefix_append _ _)) nx.1 nx.2
    (walk.noEntry_next checkpointNoHeapClosure_excludesHeap inside _)
    (running_relation ag run).store ph ker
  exact ⟨fr,sentAfter⟩

theorem fromMmap {l ds0 H0 ds a x t pin}
    (rules : LocalRules) (atX : AtThread l ds0 H0 .reopened ds x t)
    (pre : mmapSpec.pre a a.caller.args x.machine.external) (retPc : a.caller.ret = 0x4020b6)
    (regs : ReaderCallEntry l ds0 a.caller.args)
    (sent : ReaderSentinels l ds0 x.machine.external)
    (ent : Thread.enterFn image "__mmap" a.caller.args x.machine.external (frames 20 0x4020b6 []) = some t)
    (finish : ∀ {q y o rs}, mmapSpec.post a o rs →
      ReaderFrame l ds0 H0 .mapped q y.machine → ReaderSentinels l ds0 y.machine.external → Agrees instrs.lifting y →
      Running y l.tid (TestThread o) → OnlyTask y.machine l.tid → Suffix pin l q) : Suffix pin l ds := by
  have call := mmapCall rules atX pre retPc regs sent ent
  have frame := atX.frame
  rw [← List.append_nil ds]
  apply coverCall (pin := pin) (p := []) call.obligations call.ranked (fun h => ⟨_,call.pop h⟩) _
    (by simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_)
    (by simpa using NativeReplies.start (l:=l) (entry:=ds))
    (.running atX.agrees atX.running atX.only call.path) frame.physical frame.kernel
  intro p z acc t o v i y inside _ _ _ post back go ag run only ph ker
  cases Thread.Outcome.next.inj (back.symm.trans (call.pop post))
  obtain ⟨fr,sentAfter⟩ := call.returned inside post go ag run ph ker
  exact finish post fr sentAfter ag run only

end ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites

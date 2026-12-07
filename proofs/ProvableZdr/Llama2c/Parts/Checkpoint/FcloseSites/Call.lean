import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointUnpaid
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites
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

theorem coverCall {l : Launch} {S : CallsSpec false} {a : S.Ctx} {ds x stack pin}
    (ob : CallObligations l S a ds x stack)
    (ranked : GenericRankedReturnLogged l ds x stack S a)
    (noExit : ∀ u rs, ¬ S.exit a l.tid u rs)
    (pop : ∀ {o rs}, S.post a o rs → ∃ v, Thread.ret image stack o = .next v)
    (finish : ∀ {p z acc t o v i y},
      AllocatorInterior l instrs ds x stack (ds ++ p) z → NativeReplies l ds (ds ++ p) acc →
      Running z l.tid t → ReturnThread image stack o t → S.post a o acc →
      Thread.ret image stack o = .next v →
      (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
      Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      ReaderPhysical l y.machine → KernelFacts l y.machine → Suffix pin l ((ds ++ p) ++ [.run i]))
    {p y k acc} (inside : AllocatorInterior l instrs ds x stack (ds ++ p) y)
    (log : NativeReplies l ds (ds ++ p) acc) (rank : ScopedRank l S a stack k acc y)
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
        (rank' : ScopedRank l S a stack k' (replyAfter acc y.machine d) z) :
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
      inside log ranked.post noExit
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


open Musl.Stdio.FopenFcloseHandoff

noncomputable abbrev Returned (o : Fdopen.Out) :=
  block 17 (Fn.read_checkpoint.b17 place_read_checkpoint) o.values o.store []

theorem fromFclose {l ds0 H0 fp H ds a v x t pin}
    (rules : LocalRules) (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (entry : CallEntry l "fclose" v ds x t (frames 17 0x402083 []))
    (pre : (Fclose.Timer.spec l.tid).pre a v x.machine.external)
    (context : ReaderFcloseContext l ds0 fp H a)
    (regs : ReaderCallEntry l ds0 v) (retPc : a.caller.ret = 0x402083)
    (extra : ReaderExtra l ds0 x.machine.external) (apart : ReaderPathApart l ds0 H)
    (sent : ReaderSentinels l ds0 x.machine.external)
    (owner : ∀ d : Mallocng.HeapCall, d.H = H → Mallocng.Free.MappedAllocation d fp)
    (finish : ∀ {q y o rs}, (Fclose.Timer.spec l.tid).post a o rs →
      ReaderFrame l ds0 H0 .closed q y.machine → ReaderExtra l ds0 y.machine.external →
      ReaderSentinels l ds0 y.machine.external → Agrees instrs.lifting y →
      Running y l.tid (Returned o) → OnlyTask y.machine l.tid → Suffix pin l q) : Suffix pin l ds := by
  have stack : word v 4 = reg x.machine .rsp := by
    have run := entry.running
    have en := entry.enter
    rw [Thread.enterFn_of_func Fclose.lookup] at en
    cases en
    exact congrArg (Value.get 64) ((running_relation entry.agrees run).boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Fn.fclose.live 0); decide +kernel)).2
  have floor : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    rw [← stack,regs.rsp]
    have low := frame.statics.floor
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ _; omega))]
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0).toNat - 96
    omega
  obtain ⟨_,_,one,_,_⟩ := frame.kernel.staged
  have ranked := fcloseRankedReturn (entry := ds) pre frame.kernel.quiet.current frame.kernel.noKvm
    entry.enter entry.agrees entry.running entry.only floor frame.kernel.socketAbsent one.zombies
  have pop {o rs} (post : (Fclose.Timer.spec l.tid).post a o rs) :
      Thread.ret image (frames 17 0x402083 []) o = .next (Returned o) :=
    retTo rfl (retPc ▸ post.1.1)
  have ob := rules.checkpointFcloseObligations l frame pre context context.env regs (rules.checkpointNoLockfile l) entry
  obtain ⟨u,entered,seg⟩ := (fcloseTimerContract l.tid).budget 0 a v _ (Nat.le_refl _) pre _
  cases Option.some.inj (entered.symm.trans entry.enter)
  obtain ⟨_,progress,_,initial⟩ := seg instrs.knows instrs.lifting l.tid entry.running.current entry.only _ ReplyHistory []
  rw [← List.append_nil ds]
  apply coverCall (pin := pin) (p := []) ob ranked (fun _ _ h => h) (fun h => ⟨_,pop h⟩) _
    (by simpa only [List.append_nil] using (AllocatorInterior.entryState (G := instrs) (stack := frames 17 0x402083 []) frame.ex frame.at_))
    (by simpa only [List.append_nil] using (NativeReplies.start (l := l) (entry := ds)))
    (.running entry.agrees entry.running entry.only (progress.callSteps _ [] _ initial)) frame.physical frame.kernel
  intro p z acc u o v' i y inside log runZ retZ post back go ag run only ph ker
  cases Thread.Outcome.next.inj (back.symm.trans (pop post))
  have nx := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
  have obs := ob.retOutside inside runZ retZ
  have outside := obs.1.travel (List.prefix_append _ [.run i]) (by
    intro pos lo hi lt
    have eqn : pos.length ≤ (ds ++ p).length := by simp only [List.length_append,List.length_singleton] at lt ⊢; omega
    exact lo.eq_of_length_le eqn ▸ obs.2)
  have ret : ReaderRet l ds x (frames 17 0x402083 []) o ((ds ++ p) ++ [.run i]) y :=
    ⟨p,z,u,i,acc,inside,log,runZ,retZ,go,rfl⟩
  have st : o.store = y.machine.external := (running_relation ag run).store
  exact finish post
    (rules.afterFclose l frame pre context regs entry post ret nx.1 nx.2 outside st ph ker)
    (rules.afterFcloseExtra l frame extra apart pre context regs entry post ret nx.1 nx.2 outside st ph ker)
    (rules.afterFcloseSentinels l frame sent pre context owner regs entry post ret nx.1 nx.2 outside st ph ker)
    ag run only

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites

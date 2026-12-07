import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry.Game
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites.Call

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Interior FopenFcloseHandoff
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointEntryStages Llama2c.ReadCheckpoint.CheckpointClosure
open Mallocng.ScratchDepth.Interior
open FcloseSites

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def PointInCall (l : Launch) (S : CallsSpec false) (c : S.Ctx)
    (ds : List Decision) (start : State image) (outer : List (Frame KernelData))
    (n : Nat) (x : State image) : Prop :=
  ∃ p rs, AllocatorInterior l instrs ds start outer (ds ++ p) x ∧ NativeReplies l ds (ds ++ p) rs ∧
    ScopedRank l S c outer n rs x ∧ ReaderPhysical l x.machine ∧ KernelFacts l x.machine

theorem replayGame {l S c ds start outer b}
    (rules : CallObligations l S c ds start outer)
    (checked : GenericRankedReturnLogged l ds start outer S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (pop : ∀ o rs, S.post c o rs → ∃ v, Thread.ret image outer o = .next v)
    (finish : ∀ {p z u o rs i y v},
      AllocatorInterior l instrs ds start outer (ds ++ p) z →
      NativeReplies l ds (ds ++ p) rs →
      Running z l.tid u → ReturnThread image outer o u →
      S.post c o rs → Thread.ret image outer o = .next v →
      (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
      Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      ReaderPhysical l y.machine → KernelFacts l y.machine → ReaderGame l b y)
    {n x} (point : PointInCall l S c ds start outer n x) : ReaderGame l (b + n) x := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases n with
    | zero =>
      obtain ⟨_, _, _, _, rank, _⟩ := point
      exact (Nat.not_lt_zero _ rank.positive).elim
    | succ n =>
      let state := PointInCall l S c ds start outer (n + 1)
      have motion {p y rs} (inside : AllocatorInterior l instrs ds start outer (ds ++ p) y)
          (log : NativeReplies l ds (ds ++ p) rs) (rank : ScopedRank l S c outer (n + 1) rs y)
          (phys : ReaderPhysical l y.machine) (ker : KernelFacts l y.machine) := by
        have inv {z d} (go : (linuxUserVM image instrs.knows).step y d = .next z []) :=
          rules.stepInv inside log rank phys ker (fun run ret => pop _ _ (checked.post inside log run ret)) go
        exact rank.ordinary (stop := fun _ z => ReaderGame l b z) inside log checked.post noExit (fun a z go => by
          by_cases atPipe : ∃ e, PendingPipe l y.machine e
          · obtain ⟨e, pend⟩ := atPipe
            exact ((rules.pipes inside log rank phys ker).pending e pend).choose_spec.advance
          exact advanceOfProductive (step_next go).1 rfl) (fun ag run ret post => by
            obtain ⟨v, hv⟩ := pop _ _ post
            exact ⟨v, hv, fun i z go ag' run' only' =>
              finish inside log run ret post hv go ag' run' only' (inv go).1 (inv go).2⟩)
      apply GameTurn.game (b := b + n) (S := state) _ point
      constructor
      · rintro y ⟨_,_,ins,log,rank,phys,ker⟩
        have reads := rules.reads ins log rank phys ker
        have calls := rules.calls ins log rank phys ker
        generalize (n + 1) = budget at rank
        cases rank with
        | running ag run _ _ => exact StateFacts.of_running ag run
        | pending _ call _ _ => exact StateFacts.of_pendingCall_reads call.pending reads calls
      · rintro y ⟨_, _, _, _, _, phys, _⟩; exact phys.1
      · rintro y ⟨_, _, ins, log, rank, phys, ker⟩; exact rules.pipes ins log rank phys ker
      · rintro y ⟨_, _, ins, log, rank, phys, ker⟩; exact (motion ins log rank phys ker).1
      · rintro y ⟨_, _, _, _, _, _, ker⟩; exact ker.armedBound
      · rintro y ⟨p, rs, ins, log, rank, phys, ker⟩ d passive
        have more {z j d} (go : (linuxUserVM image instrs.knows).step y d = .next z [])
            (inside : AllocatorInterior l instrs ds start outer ((ds ++ p) ++ [d]) z)
            (next : ScopedRank l S c outer j (replyAfter rs y.machine d) z) :
            PointInCall l S c ds start outer j z := by
          have actual := log.step d
          rw [ins.physical.2] at actual
          have inv := rules.stepInv ins log rank phys ker (fun run ret => pop _ _ (checked.post ins log run ret)) go
          exact ⟨p ++ [d], _, by simpa only [List.append_assoc] using inside,
            by simpa only [List.append_assoc] using actual, next, inv⟩
        by_cases ext : External d
        · cases d with
          | trigger f a =>
            rcases rank.agrees.trigger_every f a with rej | ⟨_, _, _, _, _, _, _, go, _⟩
            · exact .reject (step_reject.mp rej)
            exact .trigger rfl go (more go (ins.step (by rintro ⟨_, _, _, h, _⟩; cases h) go)
              (rank.expiryLogged checked ins log go))
          | reapExternal pid =>
            obtain ⟨_, _, hs, _, _⟩ := ker.staged
            exact .reject (engine_reap_noExternalZombie pid hs.zombies)
          | network id ev => exact .reject (engine_network_absent id ev (ker.socketAbsent id))
          | _ => exact ext.elim
        rcases (motion ins log rank phys ker).2 d passive ext with reject | ⟨tid, rfl, sched⟩ | ⟨z, go, files, path⟩
        · exact .reject reject
        · exact .schedule ⟨_, rfl⟩ sched
        have obs : Observed l y.machine d := by
          by_cases pipe : PipeReplyAt l y.machine d
          · cases d <;> try contradiction
            obtain ⟨e, pending⟩ := pipe
            obtain ⟨r, returned⟩ := (rules.pipes ins log rank phys ker).effects (step_next go).1 e pending
            obtain ⟨_, _, completed, _, _, _, allowed, _⟩ := returned.completed
            exact ⟨by simpa [Composition.callAt, completed] using allowed, by simp [Composition.decodeAt]⟩
          exact rules.observeOther ins log rank phys ker pipe go
        refine .progress ext (by cases d <;> first | rfl | exact (ext trivial).elim) go obs ?_ ?_
        · rcases files with ⟨a, rfl⟩ | same
          · exact rules.replyArmed ins log rank phys ker go obs
          · unfold armedCount armedTimers; simp [same]
        · rcases path with end_ | ⟨j, lt, inside, next⟩
          · exact end_.weaken (by omega)
          · exact (ih j lt (more go inside next)).weaken (by omega)

theorem fcloseGame {l ds0 H0 fp H ds a v x t budget}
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
      Running y l.tid (Returned o) → OnlyTask y.machine l.tid → ReaderGame l budget y) :
    ReaderGame l (budget + (2 * callsBudget image "fclose" (Fclose.Timer.spec l.tid) 0 + 1)) x := by
  have stack : word v 4 = reg x.machine .rsp := by
    have run := entry.running
    have en := entry.enter
    rw [Thread.enterFn_of_func Fclose.lookup] at en
    cases en
    exact congrArg (Value.get 64) ((running_relation entry.agrees run).boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.fclose.live 0); decide +kernel)).2
  have floor : 0x401000 + fileInteriorClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    rw [← stack, regs.rsp]
    have low := frame.statics.floor
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ _; omega))]
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0).toNat - 96
    omega
  obtain ⟨_, _, one, _, _⟩ := frame.kernel.staged
  have ranked := fcloseRankedReturn (entry := ds) pre frame.kernel.quiet.current frame.kernel.noKvm
    entry.enter entry.agrees entry.running entry.only floor frame.kernel.socketAbsent one.zombies
  have pop {o rs} (post : (Fclose.Timer.spec l.tid).post a o rs) :
      Thread.ret image (frames 17 0x402083 []) o = .next (Returned o) :=
    retTo rfl (retPc ▸ post.1.1)
  have ob := rules.checkpointFcloseObligations l frame pre context context.env regs (rules.checkpointNoLockfile l) entry
  let n := callsBudget image "fclose" (Fclose.Timer.spec l.tid) 0
  have hb : CallsBudgetAt image "fclose" (Fclose.Timer.spec l.tid) 0 n := by
    classical
    simpa only [n, callsBudget, dite_eq_left (fcloseTimerContract l.tid)] using
      (fcloseTimerContract l.tid 0).choose_spec
  obtain ⟨u, entered, seg⟩ := hb a v x.machine.external (Nat.le_refl _) pre (frames 17 0x402083 [])
  cases Option.some.inj (entered.symm.trans entry.enter)
  obtain ⟨_, progress, _, initial⟩ := seg instrs.knows instrs.lifting l.tid entry.running.current entry.only _ ReplyHistory []
  have rank : ScopedRank l (Fclose.Timer.spec l.tid) a (frames 17 0x402083 []) (n + 1) [] x :=
    .running entry.agrees entry.running entry.only (progress.callSteps n [] _ initial)
  have ins : AllocatorInterior l instrs ds x (frames 17 0x402083 []) (ds ++ []) x := by
    simpa only [List.append_nil] using
      (AllocatorInterior.entryState (G := instrs) (stack := frames 17 0x402083 []) frame.ex frame.at_)
  have logged : NativeReplies l ds (ds ++ []) [] := by
    simpa only [List.append_nil] using (NativeReplies.start (l := l) (entry := ds))
  apply ReaderGame.weaken (b := budget + (n + 1)) _ (by dsimp only [n]; omega)
  apply replayGame ob ranked (fun _ _ h => h) (fun _ _ h => ⟨_, pop h⟩) _ (n := n + 1)
    (show PointInCall l (Fclose.Timer.spec l.tid) a ds x (frames 17 0x402083 []) (n + 1) x from
      ⟨[], [], ins, logged, rank, frame.physical, frame.kernel⟩)
  intro p z u o rs i y v' inside log runZ retZ post back go ag run only ph ker
  cases Thread.Outcome.next.inj (back.symm.trans (pop post))
  have nx := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
  have obs := ob.retOutside inside runZ retZ
  have outside := obs.1.travel (List.prefix_append _ [.run i]) (by
    intro pos lo hi lt
    have eqn : pos.length ≤ (ds ++ p).length := by simp only [List.length_append, List.length_singleton] at lt ⊢; omega
    exact lo.eq_of_length_le eqn ▸ obs.2)
  have ret : ReaderRet l ds x (frames 17 0x402083 []) o ((ds ++ p) ++ [.run i]) y :=
    ⟨p, z, u, i, rs, inside, log, runZ, retZ, go, rfl⟩
  have st : o.store = y.machine.external := (running_relation ag run).store
  exact finish post
    (rules.afterFclose l frame pre context regs entry post ret nx.1 nx.2 outside st ph ker)
    (rules.afterFcloseExtra l frame extra apart pre context regs entry post ret nx.1 nx.2 outside st ph ker)
    (rules.afterFcloseSentinels l frame sent pre context owner regs entry post ret nx.1 nx.2 outside st ph ker)
    ag run only

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry

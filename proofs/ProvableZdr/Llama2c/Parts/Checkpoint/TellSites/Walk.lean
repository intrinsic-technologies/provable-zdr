import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalReader
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointWalkStep
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.Main Llama2c.Main.BuildTokenizerSampler Mallocng.ScratchDepth.Interior
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

private theorem read_checkpoint_avoids :
    (0 :: Linux.Decode.tableVals Fn.read_checkpoint.fn.code.offsets).all
      (fun k =>
        let pc := place_read_checkpoint.base + BitVec.ofNat 64 k
        pc != 0x40639d && pc != 0x406040 && pc != 0x406127 &&
        pc != 0x401040 && pc != Cut.weights.pc) = true := by
  decide +kernel

theorem read_checkpoint_pc_avoids {l : Launch} {x : LinuxUserProofs.VM.State image} {u : Thread KernelData}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (hfn : u.fn = "read_checkpoint") :
    x.machine.RIP ≠ 0x40639d ∧ x.machine.RIP ≠ 0x406040 ∧ x.machine.RIP ≠ 0x406127 ∧
    x.machine.RIP ≠ 0x401040 ∧ x.machine.RIP ≠ Cut.weights.pc := by
  obtain ⟨e, found, ip⟩ := (running_relation ag run).boundary.rip
  rw [hfn] at found
  have linked : image.entry "read_checkpoint" = some ⟨Fn.read_checkpoint.fn, place_read_checkpoint⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  have hmem := List.mem_cons.mpr (Linux.Decode.get_mem_vals Fn.read_checkpoint.fn.code.offsets
    (Fn.read_checkpoint.fn.code.firsts.get u.label + u.index))
  have ok := List.all_eq_true.mp read_checkpoint_avoids _ hmem
  simp only [Bool.and_eq_true, bne_iff_ne] at ok
  rw [ip]
  exact ⟨ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, ok.1.2, ok.2⟩

theorem read_checkpoint_siteFacts {l : Launch} {now : List Decision} {x : LinuxUserProofs.VM.State image}
    {u : Thread KernelData}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (hfn : u.fn = "read_checkpoint")
    (same : atPrefix l now = x.machine) :
    SiteFacts l now ∧ ¬ OrdinaryTravel.HeapEntry l now ∧
    ¬ Here Concrete.carry l .weights x.machine := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := read_checkpoint_pc_avoids ag run hfn
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro pc atPc (rfl | rfl)
    · exact absurd (same ▸ atPc.rip) h1
    · exact absurd (same ▸ atPc.rip) h2
  · intro atExit
    exact absurd (same ▸ atExit.rip) h4
  · rintro ⟨pc, n, atPc, req⟩
    have rip : (atPrefix l now).RIP = pc := atPc.rip
    rw [same] at rip
    subst pc
    change publicRequest (atPrefix l now) x.machine.RIP = some n at req
    unfold publicRequest at req
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at req
    contradiction
  · intro atW
    exact absurd atW.1.1.rip h5

private theorem kernelFactsBacking {l : Launch} {x y : KernelState}
    (before : KernelFacts l x)
    (store : y.external = { x.external with backing := y.external.backing })
    (nextPage : x.external.backing.nextPage ≤ y.external.backing.nextPage) :
    KernelFacts l y := by
  generalize y.external.backing = b at store nextPage
  cases y; dsimp only at store nextPage; subst store
  obtain ⟨t, p, hs, hge, hsig⟩ := before.staged
  exact ⟨⟨⟨before.noKvm.files, before.noKvm.vms⟩, before.noHandler, before.space, before.process,
     fun p hp => Nat.lt_of_lt_of_le (before.allocatedFiles p hp) nextPage,
     fun a p off loc => Nat.lt_of_lt_of_le (before.allocatedMappings a p off loc) nextPage,
     before.filesApart⟩,
    before.armedBound, before.timers, before.taskProcess, before.dataLimit,
    before.nofileLimit, before.fsContext, before.fileSystem, before.idsMapped,
    before.socketAbsent,
    ⟨t, p, ⟨hs.found, hs.group, hs.alone, hs.robust, hs.outsideInit, hs.children,
      hs.modeled, hs.external, hs.notifying, hs.zombies⟩, hge, hsig⟩,
    before.low, before.quiet⟩


/-- A pure reader ReadCheckpoint.block, with the certificates needed at every instruction. -/
inductive ReaderWalk : Thread KernelData → Thread KernelData → Prop where
  | done (t) : ReaderWalk t t
  | next {t u v} (reader : t.fn = "read_checkpoint") (locality : ExpiryLocal image.code t.cursor.body)
      (writes : BodyKeeps t.cursor.body) (step : t.step image = .next u)
      (rest : ReaderWalk u v) : ReaderWalk t v

theorem ReaderWalk.ofBlock {n t v} (steps : StepsN image n t v)
    (fn : t.fn = "read_checkpoint") (within : t.index + n ≤ (Fn.read_checkpoint.counts t.label).length)
    (body : ExpiryLocal image.code t.cursor.body) (writes : BodyKeeps t.cursor.body) :
    ReaderWalk t v := by
  induction steps with
  | zero => exact .done _
  | @succ k t u v step rest ih =>
    apply ReaderWalk.next fn body writes step
    cases k with
    | zero => cases rest; exact .done _
    | succ k =>
      have found : image.func t.fn = some (Fn.read_checkpoint.ir place_read_checkpoint) := by rw [fn]; exact Llama2c.ReadCheckpoint.lookup
      have lt : t.index + 1 < ((Fn.read_checkpoint.ir place_read_checkpoint).counts t.label).length := by
        change _ < (Fn.read_checkpoint.counts t.label).length
        omega
      rw [Thread.step_inside found lt] at step
      split at step
      · rename_i cur adv
        cases step
        apply ih fn (by change t.index + 1 + (k+1) ≤ (Fn.read_checkpoint.counts t.label).length; omega)
          ((body.advance adv 0 {} ⟨.monotonic,0⟩ default).2.1)
        exact keepsAdvance writes adv
      · cases step
where
  keepsAdvance {n : Nat} {bd : Body KernelData n} (hb : BodyKeeps bd)
      {count scope m c} (go : bd.advance (dialect image.code) count scope m = some c) : BodyKeeps c.body := by
    induction count generalizing n m with
    | zero => cases go; exact hb
    | succ k ih =>
      cases bd with
      | terminate => cases go; trivial
      | letOp op operands tail =>
        simp only [Block.advance, dialect_eval] at go
        split at go
        · exact ih hb.2 go
        · cases go

theorem ReaderWalk.expire {t v} (h : ReaderWalk t v) (f st dl tm) :
    ReaderWalk (t.withStore (expiredKernel t.cursor.store f st dl tm))
      (v.withStore (expiredKernel v.cursor.store f st dl tm)) := by
  induction h with
  | done => exact .done _
  | next fn loc wr step _ ih => exact .next fn loc wr (stepExpiredOfLocal loc step ..) ih

theorem ReaderWalk.files {t v} (h : ReaderWalk t v) :
    v.cursor.store.openFiles = t.cursor.store.openFiles := by
  induction h with
  | done => rfl
  | next _ _ _ step _ ih => exact ih.trans (by rw [thread_step_store step])

abbrev AtPrefixVM (l : Launch) (ds0 ds : List Decision) (x : State image) (t : Thread KernelData) :=
  ds0 <+: ds ∧ (Ladder.trace P l.initial ds).ending = .exhausted ∧ atPrefix l ds = x.machine ∧
  OrdinaryTravel.NoEntry l ds0 ds ∧ Agrees instrs.lifting x ∧ Running x l.tid t ∧ OnlyTask x.machine l.tid ∧
  CheckpointWalkStep.Facts l x.machine

theorem advancePrefix {l ds0 ds x t d y u} (atVM : AtPrefixVM l ds0 ds x t)
    (fn : t.fn = "read_checkpoint") (go : (linuxUserVM image instrs.knows).step x d = .next y [])
    (ag' : Agrees instrs.lifting y) (run' : Running y l.tid u) (only' : OnlyTask y.machine l.tid)
    (facts' : CheckpointWalkStep.Facts l y.machine) : AtPrefixVM l ds0 (ds ++ [d]) y u := by
  obtain ⟨pref,ex,atX,noEntry,ag,run,_,_⟩ := atVM
  have outside := (read_checkpoint_siteFacts ag run fn atX).2.1
  have nx := rowPrefixNext ex (atX.symm ▸ (step_next go).1)
  have no' : OrdinaryTravel.NoEntry l ds0 (ds ++ [d]) := by
    intro p lo hi lt
    have le : p.length ≤ ds.length := by simp at lt; omega
    have sub := List.prefix_of_prefix_length_le hi (List.prefix_append ds [d]) le
    rcases Nat.lt_or_eq_of_le le with short | eqn
    · exact noEntry p lo sub short
    · cases sub.eq_of_length_le (Nat.le_of_eq eqn.symm); exact outside
  exact ⟨pref.trans (List.prefix_append _ _),nx.1,nx.2,no',ag',run',only',facts'⟩

theorem runFacts {l : Launch} {x y : State image} {t u}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ag' : Agrees instrs.lifting y) (run' : Running y l.tid u)
    (facts : CheckpointWalkStep.Facts l x.machine) (writes : BodyKeeps t.cursor.body)
    (step : t.step image = .next u) : CheckpointWalkStep.Facts l y.machine := by
  have st := thread_step_store step
  have np := threadNextPage step
  have h₁ := (running_relation ag run).store
  have h₂ := (running_relation ag' run').store
  rw [h₁,h₂] at st np
  have files : BuildTokenizerSampler.Files t.cursor.store t.cursor.store :=
    ⟨h₁ ▸ facts.2.2.filesApart,rfl,fun _ _ _ _ => rfl⟩
  have kept := writes.next files step
  rw [h₁,h₂] at kept
  exact ⟨safeBacking facts.1 st kept.2.2,
    pipeFrameBacking facts.2.1 st,kernelFactsBacking facts.2.2 st (Nat.le_of_eq np.symm)⟩

theorem walkSites {l ds0 k} {stop : Pin} (mk : KernelData → Thread KernelData)
    (storeMk : ∀ m, (mk m).cursor.store = m)
    (expireMk : ∀ m f st dl tm, (mk m).withStore (expiredKernel m f st dl tm) = mk (expiredKernel m f st dl tm))
    (finish : ∀ {ds x m}, AtPrefixVM l ds0 ds x (mk m) → TimersExpired k m → stop l ds)
    {ds x t m} (tail : List Decision) (atVM : AtPrefixVM l ds0 ds x t)
    (walk : ReaderWalk t (mk m)) (time : TimersExpired k m)
    (live : (Ladder.trace P l.initial (ds ++ tail)).ending = .exhausted) :
    SiteFacts l (ds ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ stop l (ds ++ front) := by
  induction tail generalizing ds x t m with
  | nil =>
    cases walk with
    | done => exact .inr ⟨[],[],rfl,by simpa using finish atVM time⟩
    | next fn _ _ _ _ => exact .inl (by simpa using (read_checkpoint_siteFacts atVM.2.2.2.2.1 atVM.2.2.2.2.2.1 fn atVM.2.2.1).1)
  | cons d tail ih =>
    cases walk with
    | done => exact .inr ⟨[],_,rfl,by simpa using finish atVM time⟩
    | @next t mid last fn loc writes step rest =>
      obtain ⟨pref,ex,atX,noEntry,ag,run,only,facts⟩ := atVM
      have outside := (read_checkpoint_siteFacts ag run fn atX).2.1
      have advance {y u m'} (go : (linuxUserVM image instrs.knows).step x d = .next y [])
          (ag' : Agrees instrs.lifting y) (run' : Running y l.tid u) (only' : OnlyTask y.machine l.tid)
          (facts' : CheckpointWalkStep.Facts l y.machine) (path : ReaderWalk u (mk m'))
          (time' : TimersExpired k m') := by
        have nx := rowPrefixNext ex (atX.symm ▸ (step_next go).1)
        have no' : OrdinaryTravel.NoEntry l ds0 (ds ++ [d]) := by
          intro p lo hi lt
          have le : p.length ≤ ds.length := by simp at lt; omega
          have sub := List.prefix_of_prefix_length_le hi (List.prefix_append ds [d]) le
          rcases Nat.lt_or_eq_of_le le with short | eqn
          · exact noEntry p lo sub short
          · cases sub.eq_of_length_le (Nat.le_of_eq eqn.symm); exact outside
        exact ih ⟨pref.trans (List.prefix_append _ _),nx.1,nx.2,no',ag',run',only',facts'⟩ path time'
          (by simpa only [List.append_assoc,List.singleton_append] using live)
      have bad (reject : Engine.step P x.machine d = .reject) : False := by
        obtain ⟨_,_,go,_⟩ := prefixSuccessor live
        rw [atX,reject] at go
        cases go
      have nextResult : SiteFacts l ((ds ++ [d]) ++ tail) ∨
          ∃ front rest, tail = front ++ rest ∧ stop l ((ds ++ [d]) ++ front) := by
        rcases ag.lone_running instrs run only step d with rej | ⟨rfl,sched⟩ |
          ⟨i,y,rfl,go,run',ag',only',_⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
        · exact (bad (step_reject.mp rej)).elim
        · exact advance sched ag run only facts (.next fn loc writes step rest) time
        · have st := thread_step_store step
          have np := threadNextPage step
          have h₁ := (running_relation ag run).store
          have h₂ := (running_relation ag' run').store
          rw [h₁,h₂] at st np
          have files : BuildTokenizerSampler.Files t.cursor.store t.cursor.store :=
            ⟨h₁ ▸ facts.2.2.filesApart,rfl,fun _ _ _ _ => rfl⟩
          have kept := writes.next files step
          rw [h₁,h₂] at kept
          exact advance go ag' run' only' ⟨safeBacking facts.1 st kept.2.2,
            pipeFrameBacking facts.2.1 st,kernelFactsBacking facts.2.2 st (Nat.le_of_eq np.symm)⟩ rest time
        · rcases ag.trigger_every f a with rej | ⟨opened,st,dl,tm,found,target,armed,go,_⟩
          · exact (bad (step_reject.mp rej)).elim
          have allWalk := ReaderWalk.next fn loc writes step rest
          have expired := allWalk.expire f st dl tm
          have heq := (running_relation ag run).store
          have same : m.openFiles = x.machine.external.openFiles := (congrArg KernelData.openFiles (storeMk m).symm).trans (allWalk.files.trans (congrArg _ heq))
          rw [heq,storeMk,expireMk] at expired
          exact advance go (ag.expired ..) (run.expired ..) only (CheckpointWalkStep.afterTrigger ag facts go)
            expired (time.appendExpiry tm (same ▸ found) target armed)
        · obtain ⟨_,_,hs,_,_⟩ := facts.2.2.staged
          exact (bad (engine_reap_noExternalZombie pid hs.zombies)).elim
        · exact (bad (engine_network_absent id ev (facts.2.2.socketAbsent id))).elim
        · obtain ⟨_,_,go,_⟩ := prefixSuccessor live; exact (engine_externalPipeEnd_ne_next go).elim
      rcases nextResult with seen | ⟨front,r,rfl,pin⟩
      · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using seen)
      · exact .inr ⟨d::front,r,rfl,by simpa only [List.append_assoc,List.singleton_append] using pin⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites

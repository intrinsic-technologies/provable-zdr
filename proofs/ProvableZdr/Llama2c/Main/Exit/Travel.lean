import ProvableZdr.Llama2c.Main.Exit.RawMoves
import ProvableZdr.Llama2c.Main.Exit.EndObserved
import ProvableZdr.Llama2c.Musl.Fn.ExitCleanHook
import ProvableZdr.Mallocng.AllocMeta.Frame

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.CallLegs

/-- The kernel stores of an ordinary instruction differ only by guarded writes. -/
inductive NativeStore : KernelData → KernelData → Prop where
  | same {m} : NativeStore m m
  | write {m bits} (ptr : BitVec 64) (value : BitVec bits) (wr : Writable Img.code m ptr (bits/8)) :
      NativeStore m (memStore m ptr value)
  | trans {m k u} : NativeStore m k → NativeStore k u → NativeStore m u

theorem NativeStore.expire {m k} (h : NativeStore m k) (f st dl tm) :
    NativeStore (expiredKernel m f st dl tm) (expiredKernel k f st dl tm) := by
  induction h with
  | same => exact .same
  | write ptr val wr => rw [←memStore_expiredKernel]; exact .write ptr val wr
  | trans _ _ one two => exact .trans one two

private theorem NativeStore.footprint {m k} (h : NativeStore m k) :
    ∃ W : List Range, KeptBytes m k W ∧ ∀ a ∈ W, Writable Img.code m a.1 a.2 := by
  induction h with
  | same => exact ⟨[],KeptBytes.refl _ _,by simp⟩
  | write ptr val wr =>
    exact ⟨[(ptr,_)],KeptBytes.store _ _ _,fun a ha => List.mem_singleton.mp ha ▸ wr⟩
  | trans _ _ first second =>
    obtain ⟨A,one,ha⟩ := first
    obtain ⟨B,two,hb⟩ := second
    refine ⟨A++B,one.trans two,?_⟩
    intro a mem
    rcases List.mem_append.mp mem with left | right
    · exact ha a left
    · obtain ⟨lo,accessible,separate⟩ := hb a right
      exact ⟨lo,Accessible.of_space' one.space.symm accessible,fun x hx => Apart.of_space' one.space.symm (separate x hx)⟩

structure TravelReady (l : Launch) (s : KernelState) : Prop where
  safe : Safe l.initial s l.tid l.ports
  exit : ExitReady s.external l.tid
  only : OnlyTask s l.tid
  owner : ∀ t, s.external.task? l.tid = some t → t.process = l.tid.toProcessId
  absent : ∀ id, s.external.socket? id = none
  files : Basic.Space.FilesApart s.external

theorem travelAtCut {l : Launch} {s : KernelState} (here : Here Concrete.carry l .exit s) : TravelReady l s := by
  have one := Concrete.carry.onlyTask here.2.1
  obtain ⟨_,_,_,rfl,cut⟩ := here.2.1
  exact ⟨here.1.2.2,kernelReady cut.kernel,one,cut.kernel.taskProcess,cut.kernel.socketAbsent,cut.kernel.filesApart⟩

theorem TravelReady.after {l s t} (before : TravelReady l s) (store : NativeStore s.external t.external)
    (one : OnlyTask t l.tid) : TravelReady l t ∧ armedCount t.external = armedCount s.external := by
  have kept {W} (fr : KeptBytes s.external t.external W)
      (writable : ∀ a ∈ W, Writable Img.code s.external a.1 a.2) : TravelReady l t ∧
        armedCount t.external = armedCount s.external := by
    obtain ⟨b,eq⟩ := fr.eq
    have backing : ∀ p ∈ s.external.fileSystem.pages, ∀ off, off < BackingStore.pageSize →
        t.external.backing.read p off = s.external.backing.read p off := by
      intro p h off hi
      exact fr.cells p off hi (fun a member j hj cell => Mallocng.writable_noFile before.files (writable a member) hj cell h)
    have safe : Safe l.initial t l.tid l.ports := by
      refine ⟨?_,⟨(congrArg KernelData.fileSystem eq).trans before.safe.files.1,?_⟩,?_,?_,?_,?_⟩
      · intro id task hit; apply before.safe.completions id task; rwa [eq] at hit
      · intro pg h off hi; exact (backing pg (before.safe.files.1 ▸ h) off hi).trans (before.safe.files.2 pg h off hi)
      · intro fd file hit; apply before.safe.opened fd file; unfold descriptorFile? at hit ⊢; rwa [eq] at hit
      · intro task sp selected found; rw [eq] at selected found; exact before.safe.mapped task sp selected found
      · intro tty; unfold ttyWritten; rw [eq]; exact before.safe.ttys tty
      · unfold pipeBytes; rw [eq]; exact before.safe.bounded
    have ready := Exit.History.exitReadyFrame before.exit fr
    refine ⟨⟨safe,ready,one,?_,?_,?_⟩,?_⟩ <;> rw [eq]
    · exact before.owner
    · exact before.absent
    · exact before.files
    · rfl
  obtain ⟨W,frame,allowed⟩ := store.footprint
  exact kept frame allowed

def OrdinaryPC (u : Thread KernelData) : Prop := ∃ pc, Thread.pc Img.image u = some pc ∧
  0x401000 ≤ pc.toNat ∧ pc.toNat+shutdownWidth pc ≤ 0x401000+69718 ∧ shutdownDecode pc = true ∧ SiteAddress u.cursor.store pc

theorem OrdinaryPC.expired {u} (pc : OrdinaryPC u) (f st dl tm) :
    OrdinaryPC (u.withStore (expiredKernel u.cursor.store f st dl tm)) := by
  obtain ⟨addr,rip,lo,hi,decode,site⟩ := pc
  exact ⟨addr,rip,lo,hi,decode,site.expired ..⟩

/-- A site-local walk records the decode and memory footprint of each
instruction. Endpoints can be intermediate native continuations. -/
inductive ShutdownWalk (endAt : Thread KernelData → Prop) : Nat → Thread KernelData → Prop where
  | stop {u} (h : endAt u) : ShutdownWalk endAt 0 u
  | move {n u v} (decode : OrdinaryPC u) (locality : ExpiryLocal Img.code u.cursor.body)
      (go : u.step Img.image = .next v) (store : NativeStore u.cursor.store v.cursor.store)
      (tail : ShutdownWalk endAt n v) : ShutdownWalk endAt (n+1) u

/-- Join two physical spans at the reached thread. The continuation may take
different numbers of instructions on its different branches. -/
theorem ShutdownWalk.extend {endAt nextAt n u cap} (walk : ShutdownWalk endAt n u)
    (next : ∀ v, endAt v → ∃ k ≤ cap, ShutdownWalk nextAt k v) :
    ∃ k ≤ n+cap, ShutdownWalk nextAt k u := by
  induction walk with
  | stop h => simpa only [Nat.zero_add] using next _ h
  | move clean local_ step frame _ ih =>
    obtain ⟨k,bound,tail⟩ := ih
    exact ⟨k+1,by omega,.move clean local_ step frame tail⟩

private theorem ShutdownWalk.expire {endAt n u} (walk : ShutdownWalk endAt n u)
    (stable : ∀ v f st dl tm, endAt v → endAt (v.withStore (expiredKernel v.cursor.store f st dl tm)))
    (f st dl tm) : ShutdownWalk endAt n (u.withStore (expiredKernel u.cursor.store f st dl tm)) := by
  induction walk with
  | stop h => exact .stop (stable _ _ _ _ _ h)
  | move decode locality go store _ ih =>
    exact .move (decode.expired ..) locality (BuildTokenizerSampler.stepExpiredOfLocal locality go f st dl tm) (store.expire ..) ih

/-- Reflect a concrete shutdown walk. A timer expiry consumes one timer, and
each native instruction consumes one unit of the remaining instruction budget. -/
theorem ShutdownWalk.toCutKeeping {l : Launch} {endAt n x u} (walk : ShutdownWalk endAt n u)
    (stable : ∀ v f st dl tm, endAt v → endAt (v.withStore (expiredKernel v.cursor.store f st dl tm)))
    (Q : KernelState → Prop)
    (written : ∀ {s t}, Q s → NativeStore s.external t.external → Q t)
    (expired : ∀ {s file timer st} dl tm, Q s →
      s.external.openFiles.openFiles.get? file = some timer → timer.target = .timerfd st →
      Q {s with external := expiredKernel s.external file st dl tm})
    (suffix : Nat) (ends : ∀ {y v}, Agrees Img.instrs.lifting y → Running y l.tid v →
      TravelReady l y.machine → Q y.machine → endAt v → ExitPath l y.machine (suffix + armedCount y.machine.external))
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u) (h : TravelReady l x.machine)
    (held : Q x.machine) (budget : Nat) (room : n + suffix + armedCount x.machine.external ≤ budget) :
    ExitPath l x.machine budget := by
  induction budget generalizing n x u with
  | zero =>
    cases walk with
    | stop at_ => exact (ends ag run h held at_).weaken (by omega)
    | move => omega
  | succ b ih =>
    cases walk with
    | stop at_ => exact (ends ag run h held at_).weaken (by omega)
    | @move n u v pc loc next mem tail =>
      obtain ⟨t,was,user⟩ := run.user
      have before := ((ag.tasks l.tid _ run.position).user was user).2.2.2.2.2
      obtain ⟨_,enabled,_⟩ := Img.instrs.run_step next ag run {}
      obtain ⟨p,at_,lo,hi,clean,site⟩ := pc
      apply ExitPath.turn (SiteState.running ag run at_ site)
        (StateFacts.of_running ag run) h.safe (advanceOfProductive (step_next enabled).1 rfl)
      intro d passive
      rcases ag.lone_running Img.instrs run h.only next d with rej | ⟨rfl,sched⟩ |
        ⟨i,y,rfl,go,runs,agrees,one,_⟩ | ⟨file,as,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
      · exact .inl (.inl (step_reject.mp rej))
      · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
      · obtain ⟨_,found,phase⟩ := runs.user
        have after_ := ((agrees.tasks l.tid _ runs.position).user found phase).2.2.2.2.2
        obtain ⟨later,count⟩ := h.after (before ▸ after_ ▸ mem) one
        exact .inr ⟨_,(step_next go).1,shutdownObservedAt ag run at_ lo hi clean i,
          ih tail agrees runs later (written held (before ▸ after_ ▸ mem)) (by rw [count]; omega)⟩
      · rcases ag.trigger_every file as with rejected | ⟨_,st,dl,tm,found,target,_,go,spent⟩
        · exact .inl (.inl (step_reject.mp rejected))
        · have moved := (ShutdownWalk.move ⟨p,at_,lo,hi,clean,site⟩ loc next mem tail).expire stable file st dl tm
          rw [before] at moved
          exact .inr ⟨_,(step_next go).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
            ih moved (ag.expired ..) (run.expired ..) ⟨BuildTokenizerSampler.safeAfterExpiry dl tm h.safe found target,
              h.exit.expired,onlyTask_expiredKernel h.only file st dl tm,h.owner,h.absent,h.files⟩ (expired dl tm held found target) (by omega)⟩
      · obtain ⟨_,_,alone,_⟩ := h.exit.alone
        exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
      · exact .inl (.inl (engine_network_absent id ev (h.absent id)))
      · exact passive.elim

/-- Reflect a shutdown walk with only its exit-readiness invariant. -/
theorem ShutdownWalk.toCut {l : Launch} {endAt n x u} (walk : ShutdownWalk endAt n u)
    (stable : ∀ v f st dl tm, endAt v → endAt (v.withStore (expiredKernel v.cursor.store f st dl tm)))
    (suffix : Nat) (ends : ∀ {y v}, Agrees Img.instrs.lifting y → Running y l.tid v →
      TravelReady l y.machine → endAt v → ExitPath l y.machine (suffix + armedCount y.machine.external))
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u) (h : TravelReady l x.machine)
    (budget : Nat) (room : n + suffix + armedCount x.machine.external ≤ budget) :
    ExitPath l x.machine budget :=
  walk.toCutKeeping stable (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    suffix (fun ag run ready _ => ends ag run ready) ag run h trivial budget room

end ProvableZdr.Llama2c.Main.Exit

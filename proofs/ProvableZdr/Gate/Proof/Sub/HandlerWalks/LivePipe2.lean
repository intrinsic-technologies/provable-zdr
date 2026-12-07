import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveWalk
import ProvableZdr.Gate.Proof.Machine.Quiet.HandlerDispatch

/-! # `pipe2` keeps `PipesLive`; the driver sweep keeps `PipeFrame`

`pipe2` installs its two ends on the fresh pipe before it inserts the pipe, so it does not keep
`PipeFrame`. It keeps `PipesLive`: a description that names the fresh pipe is one of the two new
ends, which name a pipe of the result; any other description was in the kernel before the
installations, whose pipes stay. The run analysis is a copy of `Installs.pipe_run`
(Machine/ChildPipe.lean), whose conclusion forgets the ends' target and the pipe table. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

/-- `PipesLive` carries over. -/
def LiveTo (k u : KernelData) : Prop := PipesLive k → PipesLive u

namespace LiveTo

theorem refl (k : KernelData) : LiveTo k k := id

theorem trans {a b c : KernelData} (ab : LiveTo a b) (bc : LiveTo b c) : LiveTo a c :=
  fun h => bc (ab h)

instance : Pre LiveTo := ⟨refl, trans⟩

theorem of_frame {k u : KernelData} (fr : PipeFrame k u) : LiveTo k u := fr.live

end LiveTo

/-! ## The driver sweep -/

namespace PipeFrame

theorem releaseKvmFiles (k : KernelData) : PipeFrame k k.releaseKvmFiles := by
  unfold KernelData.releaseKvmFiles
  apply List.foldlRecOn (motive := PipeFrame k) _ _ (refl k)
  rintro u before ⟨id, f⟩ _
  dsimp only
  repeat first
    | exact before
    | exact before.trans (erase _ _)
    | exact (before.trans (releaseKvmVmIrqfds _ _)).trans (erase _ _)
    | split

theorem destroyKvmVm (k : KernelData) (space : AddressSpaceId) (id : KvmVmId) (vm : Kvm.Vm)
    (deleted : Bool) : PipeFrame k (k.destroyKvmVm space id vm deleted) := by
  unfold KernelData.destroyKvmVm
  repeat first
    | exact same
    | (refine PipeFrame.same ?_ ?_ <;> (ttys_eq; done))
    | split

theorem releaseKvm (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    PipeFrame k (k.releaseKvm space «slots») := by
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := PipeFrame k) _ _ (releaseKvmFiles k)
  rintro u before ⟨id, vm⟩ _
  dsimp only
  split
  · exact before
  · exact before.trans (destroyKvmVm _ _ _ _ _)

theorem driver {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((), last)) :
    PipeFrame ctx.kernel last.kernel := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair parsed
    cases ran
    exact releaseKvm ctx.kernel space (fun id => !_)

end PipeFrame

/-! ## `pipe2`'s installations -/

/-- Two descriptions on pipe `id`, then `id` inserted. -/
theorem pipe_tail {m : KernelData} (live : PipesLive m) (t : FileTableId) (d1 d2 : DescriptorNumber)
    {id : PipeId} {f1 f2 : OpenFile} (t1 : f1.target = .pipe id) (t2 : f2.target = .pipe id)
    (c : Bool) (pipe : LinuxUser.Pipe) :
    PipesLive { (m.installOpenFile t d1 f1 c).installOpenFile t d2 f2 c with
      pipes := ((m.installOpenFile t d1 f1 c).installOpenFile t d2 f2 c).pipes.insert id pipe } := by
  intro i f p got tgt
  change ((m.installOpenFile t d1 f1 c).installOpenFile t d2 f2 c).openFiles.openFiles.get? i = some f
    at got
  change (((m.installOpenFile t d1 f1 c).installOpenFile t d2 f2 c).pipes.insert id pipe).contains p = true
  rw [Std.TreeMap.contains_insert]
  rw [openFiles_installOpenFile] at got
  split at got
  · cases got
    rw [t2] at tgt
    cases tgt
    simp
  · rw [openFiles_installOpenFile] at got
    split at got
    · cases got
      rw [t1] at tgt
      cases tgt
      simp
    · have held : m.pipes.contains p = true := live got tgt
      exact Bool.or_eq_true_iff.mpr (.inr held)

/-! ## The run (a copy of `Installs.pipe_run`, with the ends' target and the pipe table) -/

private def Lands (k : KernelData) (op : SysM (BitVec 64)) : Prop :=
  ∀ {ctx last v}, PipeFrame k ctx.kernel → op.run ctx = .ok (v, last) → LiveTo k last.kernel

private theorem Lands.seq {k : KernelData} {α : Type} {op : SysM α}
    {f : α → SysM (BitVec 64)} (first : Walk.Act PipeFrame op) (rest : ∀ x, Lands k (f x)) :
    Lands k (op >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x (prior.trans (first left)) right

private theorem Lands.ret {k : KernelData} (v : BitVec 64) : Lands k (pure v) := by
  rintro _ _ _ prior ⟨⟩; exact prior.live

private theorem Lands.stop {k : KernelData} (err : Stop) : Lands k (throw err) := by
  rintro _ _ _ _ ⟨⟩

private theorem Lands.abort {k : KernelData} {α : Type} (err : Stop) (f : α → SysM (BitVec 64)) :
    Lands k ((throw err : SysM α) >>= f) := by
  rintro _ _ _ _ ⟨⟩

private theorem Lands.branch {k : KernelData} (c : Prop) [Decidable c] (yes no : SysM (BitVec 64))
    (left : Lands k yes) (right : Lands k no) : Lands k (if c then yes else no) := by
  split <;> assumption

private theorem Lands.install {k : KernelData} {f : Task → SysM (BitVec 64)}
    (rest : ∀ caller, ∀ {ctx last v}, ctx.kernel.currentTask? = some caller →
      PipeFrame k ctx.kernel → (f caller).run ctx = .ok (v, last) → LiveTo k last.kernel) :
    Lands k (getCurrentTask >>= f) := by
  intro ctx last v prior ran
  obtain ⟨caller, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := run_getCurrentTask got
  rw [same] at tail
  exact rest caller found prior tail

private theorem reads {α : Type} {op : SysM α} (r : ProvableZdr.Gate.Proof.Walk.Reads op) : Walk.Act PipeFrame op := by
  intro ctx last v ran
  rw [r ran]
  exact PipeFrame.refl _

set_option maxHeartbeats 1000000 in
private theorem pf_writeUserBytes (addr : BitVec 64) (bytes : List UInt8) (full : Bool) :
    Walk.Act PipeFrame (writeUserBytes addr bytes full) :=
  Walk.Act.of_from fun _ => by unfold writeUserBytes; repeat' hwalk

set_option maxHeartbeats 1600000 in
theorem pipe_live (fildes : BitVec 64) (flags : BitVec 32) {ctx last : Context} {v : BitVec 64}
    (ran : (Pipe.create fildes flags).run ctx = .ok (v, last)) : LiveTo ctx.kernel last.kernel := by
  refine (?_ : Lands ctx.kernel (Pipe.create fildes flags)) (PipeFrame.refl _) ran
  clear ran
  unfold Pipe.create
  repeat' (try dsimp only) <;> first
    -- lean-x86: `pipe2` first reads its allocation answer (`Pipe.Allocation.read`).
    | with_reducible refine Lands.seq (reads ProvableZdr.Gate.Proof.Walk.Reads.allocation) (fun _ => ?_)
    | with_reducible refine Lands.seq (reads ProvableZdr.Gate.Proof.Walk.Reads.table) (fun _ => ?_)
    | with_reducible refine Lands.seq (reads (ProvableZdr.Gate.Proof.Walk.Reads.limit _)) (fun _ => ?_)
    | with_reducible refine Lands.seq (reads ProvableZdr.Gate.Proof.Walk.Reads.getState) (fun _ => ?_)
    | with_reducible refine Lands.seq (reads ProvableZdr.Gate.Proof.Walk.Reads.answer) (fun _ => ?_)
    | with_reducible refine Lands.seq (reads (ProvableZdr.Gate.Proof.Walk.Reads.reservation ..)) (fun _ => ?_)
    | with_reducible refine Lands.seq (pf_writeUserBytes ..) (fun _ => ?_)
    | with_reducible apply Lands.ret
    | with_reducible apply Lands.stop
    | with_reducible apply Lands.abort
    | with_reducible apply Lands.branch
    | split
  all_goals
    refine Lands.install (fun caller => ?_)
    intro ctx last v found prior ran
    have tail := Transfers.run_get_bind ran
    try dsimp only at tail
    simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind] at tail
    obtain ⟨_, c1, first, tail⟩ := run_bind_ok tail
    cases first
    obtain ⟨_, c2, second, tail⟩ := run_bind_ok tail
    cases second
    obtain ⟨_, c3, third, tail⟩ := run_bind_ok tail
    cases third
    cases tail
    exact fun live => pipe_tail (prior.live live) _ _ _ rfl rfl _ _

/-- `pipe2`'s catalog row, with its stack-growth retries. -/
theorem live_pipe2 (raw : RawArguments) :
    Walk.Act LiveTo (Handler.returning (fun raw =>
      growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) raw) := by
  refine act_returning (R := LiveTo) ?_
  intro ctx last v ran
  exact Installs.retry_fields (P := fun x => LiveTo ctx.kernel x) (Q := fun x => LiveTo ctx.kernel x)
    (fun _ _ _ _ _ _ h => h.trans (LiveTo.of_frame (PipeFrame.grow _ _ _ _ _ _)))
    (fun prior ran => prior.trans (pipe_live _ _ ran)) (LiveTo.refl _) ran

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live

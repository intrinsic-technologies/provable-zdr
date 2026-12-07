import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites.Entry

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Img Musl.Stdio Musl.Stdio.Interior Mallocng Mallocng.ScratchDepth.Interior Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointSiteStages
open Llama2c.ReadCheckpoint.CheckpointClosure ConfigSites

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

abbrev outer := frames 18 0x40208f []
noncomputable abbrev B18 (o : Fdopen.Out) := block 18 (Fn.read_checkpoint.b18 place_read_checkpoint) o.values o.store []

section
variable {l ds0 H0 c ds x} (h : OpenAt l ds0 H0 c ds x)
include h

theorem OpenAt.entry : CallEntry l "open" c.args ds x (openThread c.args c.mem) outer :=
  ⟨h.mem ▸ enterOpen ..,h.actual.frame.ex,h.actual.frame.at_,h.actual.agrees,
    h.actual.running,h.actual.only,h.actual.frame.physical,h.actual.frame.kernel⟩

theorem OpenAt.floor : 0x401000+checkpointNoHeapClosure.names.maxDepth+8 ≤ (reg x.machine .rsp).toNat := by
  have sp : word c.args 4 = reg x.machine .rsp := congrArg (Value.get 64)
    ((running_relation h.actual.agrees h.actual.running).boundary.at_knows 4 4 (by
      change (4,4) ∈ entryMap (Fn.open_.live 0); decide +kernel)).2
  rw [←sp,h.regs.rsp]
  change 0x401000+248+8 ≤ (readerSp l ds0-BitVec.ofNat 64 96).toNat
  have := h.actual.frame.statics.floor
  rw [rsp_sub_toNat (by omega)]; omega

theorem OpenAt.ranked : GenericRankedReturnLogged l ds x outer openSpec (c.args,c.mem) :=
  reopenRankedReturn h.pre (Classical.choice h.raw.lookup) h.raw.tree h.flags h.raw.pathApart
    h.actual.frame.kernel.quiet.current h.actual.frame.kernel.noKvm h.entry.1 h.actual.agrees
    h.actual.running h.actual.only h.floor h.actual.frame.kernel.socketAbsent
    h.actual.frame.kernel.staged.choose_spec.choose_spec.1.zombies

theorem OpenAt.popped {o rs} (post : openSpec.post (c.args,c.mem) o rs) :
    Thread.ret image outer o = .next (B18 o) := retTo rfl (h.ret ▸ tag post)

theorem OpenAt.returned {o rs} (post : openSpec.post (c.args,c.mem) o rs) :
    RawReopenFrame c o l.ports.model :=
  (TimerReader.checkpointReopened l (h.mem.symm ▸ h.pre) (exactPost post)
    (Classical.choice h.raw.lookup) h.raw.tree h.flags h.raw.pathApart).1

theorem OpenAt.pipes {o rs} (post : openSpec.post (c.args,c.mem) o rs) : o.store.pipes = c.mem.pipes := by
  obtain ⟨_,_,_,s,_,_,k,_,_,_,_,before,reply,wrap⟩ := rawCheckpointOpenReturned l
    (h.mem.symm ▸ h.pre) (exactPost post) (Classical.choice h.raw.lookup) h.raw.tree h.flags
    (fun r hr => List.mem_singleton.mp hr ▸ h.raw.pathApart)
  have same {a b tid w} (f : Musl.CallsKeptApart a b tid id w) : b.pipes = a.pipes := by
    obtain ⟨⟨_,_,_,_,t,eqn⟩,_⟩ := f
    rw [eqn]; exact (timerPipes t).trans rfl
  have mid : k.pipes = s.external.pipes := by
    rcases reply with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
  exact (same wrap.2.2.2.2).trans (mid.trans (same before))

omit h
structure ReturnedAt (o : Fdopen.Out) (rs : List (KernelState × Decision))
    (now : List Decision) (y : State image) : Prop where
  post : openSpec.post (c.args,c.mem) o rs
  agrees : Agrees instrs.lifting y
  run : Running y l.tid (B18 o)
  only : OnlyTask y.machine l.tid
  fail : (word o.values 0).setWidth 32 = 0xffffffff → ReaderFrame l ds0 H0 .closed now y.machine
  ok : word o.values 0 = 3 → ReaderFrame l ds0 H0 .reopened now y.machine ∧ ReaderSentinels l ds0 y.machine.external

include h
theorem OpenAt.atReturn (rules : LocalRules) {p z o rs i y}
    (inside : AllocatorInterior l instrs ds x outer (ds++p) z) (post : openSpec.post (c.args,c.mem) o rs)
    (go : (linuxUserVM image instrs.knows).step z (.run i) = .next y [])
    (ag : Agrees instrs.lifting y) (run : Running y l.tid (B18 o)) (only : OnlyTask y.machine l.tid)
    (ph : ReaderPhysical l y.machine) (ker : KernelFacts l y.machine) :
    ReturnedAt (c:=c) (ds0:=ds0) (H0:=H0) (l:=l) o rs ((ds++p)++[.run i]) y := by
  have walk := reopenWalked (entry:=ds) h.pre (Classical.choice h.raw.lookup) h.raw.tree h.flags h.raw.pathApart
    h.actual.frame.kernel.quiet.current h.actual.frame.kernel.noKvm h.entry.1 h.actual.agrees
    h.actual.running h.actual.only h.floor h.actual.frame.kernel.socketAbsent
    h.actual.frame.kernel.staged.choose_spec.choose_spec.1.zombies
  have nx := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
  have pref := (List.prefix_append ds p).trans (List.prefix_append (ds++p) [.run i])
  have no := walk.noEntry_next checkpointNoHeapClosure_excludesHeap inside (.run i)
  have store : o.store = y.machine.external := (running_relation ag run).store
  have fr := h.actual.frame
  have pre := h.pre
  have extra : ReaderExtra l ds0 x.machine.external := h.mem ▸ h.extra
  refine ⟨post,ag,run,only,fun bad => rules.afterOpenFail l fr pre h.flags h.path h.regs h.entry post bad
    pref nx.1 nx.2 no store ph ker,fun good => ?_⟩
  exact ⟨rules.afterOpen l fr pre h.flags h.path h.regs extra h.entry post good pref nx.1 nx.2 no store ph ker,
    rules.afterOpenSentinels l fr (h.mem ▸ h.layout_.sentinels') pre h.flags h.path h.regs extra h.entry post good
      pref nx.1 nx.2 no store ph ker⟩

theorem OpenAt.play (rules : LocalRules) {stop : Pin}
    (finish : ∀ {now y o rs}, ReturnedAt (c:=c) (l:=l) (ds0:=ds0) (H0:=H0) o rs now y → Next l now stop) :
    Next l ds stop := by
  let mid : Pin := fun _ now => ∃ y o rs, ReturnedAt (c:=c) (l:=l) (ds0:=ds0) (H0:=H0) o rs now y
  apply bind (mid:=mid) _ (by rintro _ ⟨_,_,_,ret⟩; exact finish ret)
  have ob := rules.checkpointOpenObligations l h.actual.frame h.pre h.flags h.path h.regs (h.mem ▸ h.extra) h.entry
  obtain ⟨n,segs⟩ := openSpec_satisfies.callSteps_mayFault h.pre h.entry.1
  have steps := segs instrs.knows instrs.lifting l.tid h.actual.running.current h.actual.only _ ReplyHistory []
  have rank : ScopedRank l openSpec (c.args,c.mem) outer (n+1) [] x :=
    .running h.actual.agrees h.actual.running h.actual.only steps
  intro tail live
  have inside : AllocatorInterior l instrs ds x outer (ds++[]) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) h.actual.frame.ex h.actual.frame.at_
  have logged : NativeReplies l ds (ds++[]) [] := by rw [List.append_nil]; exact .start
  rw [←List.append_nil ds]
  apply replay ob h.ranked (fun _ _ bad => bad.elim) mid (fun _ _ post => ⟨_,h.popped post⟩) _ tail
    inside logged rank h.actual.frame.physical h.actual.frame.kernel (by simpa using live)
  intro p z u o rs i y v ins _ _ _ post pop go ag run only ph ker
  cases (h.popped post).symm.trans pop
  exact ⟨_,_,_,h.atReturn rules ins post go ag run only ph ker⟩

end
end ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites

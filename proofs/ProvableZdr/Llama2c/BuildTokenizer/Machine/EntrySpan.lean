import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontSeams
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowSites
import ProvableZdr.Llama2c.BuildTokenizer.Machine.Locality
import ProvableZdr.Llama2c.CallLegs.LocalExpiryThen
import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Llama2c.Main.BuildTransformer.Prefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.OrdinaryCut
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeRun
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Interior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Backing
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Keep

/-! Block 0 of `build_tokenizer`, from the physical entry cut to the public
vocabulary malloc, as a timer-aware span. The position follows the sampler's
template: a retimed source state, the thread exactly `j` instructions into
block 0 from that source, and the actual decision suffix outside the public
heap entries. At the malloc entry the caller's continuation takes over. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 8000

/-- Block 0 at a (possibly retimed) source state. -/
noncomputable abbrev srcThread (g : KernelState) : Thread KernelData :=
  Build.block 0 Fn.build_tokenizer.b0 (argsOf (Machine.ThreadContext.capture g)) g.external entryStack

/-- From the source, block 0 reaches a timer-shifted vocabulary-malloc entry. -/
def EntryWalkAt (l : Launch) (entry : List Decision) (g : KernelState) : Prop :=
  ∃ w e, Build.TableArgs (entryCall (atPrefix l entry)) w ∧
    StepsN image 15 (srcThread g) e ∧ Shifted (tableTarget (atPrefix l entry) w) e

/-- A reached state of block 0. -/
def EntryPos (l : Launch) (entry : List Decision) (H₀ : HeapState) (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = entry ++ p ∧ OutsidePrefix l entry p) ∧ atPrefix l now = y.machine ∧
  ∃ g t j, Retimed l entry H₀ g ∧ EntryWalkAt l entry g ∧ StepsN image j (srcThread g) t ∧ j ≤ 15 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem blockLength :
    ((Fn.build_tokenizer.ir place_build_tokenizer).counts 0).length = 15 := by decide +kernel

/-- Strictly inside block 0 the thread is the builder's, with a local cursor. -/
theorem entryInside {g t j} (path : StepsN image j (srcThread g) t) (lt : j < 15) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body := by
  have inner := localInsideBlock path Build.lookup
    (by change 0+j<((Fn.build_tokenizer.ir place_build_tokenizer).counts 0).length; rw [blockLength]; omega)
    (Locality.b0 _ _)
  exact ⟨inner.1,inner.2.2.2⟩

/-- The thread reached after all fifteen instructions is the walk's endpoint. -/
theorem entryEnd {g t e} (path : StepsN image 15 (srcThread g) t) (walk : StepsN image 15 (srcThread g) e) :
    t = e := by
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest; rfl

/-- Before the end, the thread has a next instruction on the walk. -/
theorem entryNext {g t e j} (path : StepsN image j (srcThread g) t) (walk : StepsN image 15 (srcThread g) e)
    (lt : j < 15) : ∃ t', t.step image = .next t' := by
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (by omega)
  exact firstInstruction rest (by omega)

theorem tableTargetPc (s : KernelState) (w : Regs) :
    Thread.pc image (tableTarget s w) = some 0x40639d := by
  rfl

theorem shiftedPc {source actual : Thread KernelData} (h : Shifted source actual) :
    Thread.pc image actual = Thread.pc image source := by
  obtain ⟨k,_,rfl⟩ := h
  rfl

theorem runningUnique {x : State image} {tid u t} (a : Running x tid u) (b : Running x tid t) : u = t :=
  LinuxUserProofs.VM.Position.user.inj (Option.some.inj (a.position.symm.trans b.position))

/-- A thread away from the malloc entry is strictly inside block 0. -/
theorem EntryPos.inside {l entry H₀ now y u} (h : EntryPos l entry H₀ now y) (run : Running y l.tid u)
    (away : Thread.pc image u ≠ some 0x40639d) :
    ∃ g t j, Retimed l entry H₀ g ∧ EntryWalkAt l entry g ∧ StepsN image j (srcThread g) t ∧ j < 15 ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_,_,g,t,j,src,walkAt,path,le,active,only⟩ := h
  have same := runningUnique run active.running
  subst same
  refine ⟨g,u,j,src,walkAt,path,?_,active,only,rfl⟩
  rcases Nat.lt_or_ge j 15 with lt | ge
  · exact lt
  · obtain rfl : j = 15 := by omega
    exfalso
    obtain ⟨w,e,_,walk,shifted⟩ := walkAt
    cases entryEnd path walk
    exact away ((shiftedPc shifted).trans (tableTargetPc _ w))

private theorem stored {g t j} {y : State image} {tid} (path : StepsN image j (srcThread g) t)
    (active : AtThread tid y t) : y.machine.external={g.external with backing:=y.machine.external.backing} := by
  rw [←active.relation.store]
  exact stepsN_store path

/-- The physical facts strictly inside block 0, read off the retimed source. -/
theorem EntryPos.physical {l entry H₀ g t j} {y : State image} (src : Retimed l entry H₀ g)
    (path : StepsN image j (srcThread g) t) (lt : j < 15) (active : AtThread l.tid y t) :
    Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧ PipeFrame l y.machine ∧
    (∀ id, y.machine.external.socket? id=none) ∧ NoExternalZombie y.machine.external := by
  have mem := stored path active
  refine ⟨?_,pipeFrameBacking src.files.endpoints mem,fun id => ?_,?_⟩
  · obtain ⟨_,files⟩ := insideBlock path Build.lookup
      (by change 0+j<((Fn.build_tokenizer.ir place_build_tokenizer).counts 0).length; rw [blockLength]; omega)
      frontBodies.1 (show Files g.external g.external from ⟨src.kernel.filesApart,rfl,fun _ _ _ _ => rfl⟩)
    exact safeBacking src.safe mem (by rw [←active.relation.store]; exact files.2.2)
  · rw [mem]; exact src.kernel.socketAbsent id
  · obtain ⟨_,_,staged,_,_⟩ := src.kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

/-- The thread's RIP is its program counter. -/
theorem ripOfPc {l : Launch} {y : State image} {u p}
    (ag : Agrees instrs.lifting y) (run : Running y l.tid u) (pc : Thread.pc image u = some p) :
    (Machine.ThreadContext.capture y.machine).RIP = p := by
  obtain ⟨_,found,phase⟩ := run.user
  obtain ⟨_,_,_,bd,_,_⟩ := (ag.tasks l.tid _ run.position).user found phase
  exact Option.some.inj ((instrs.lifting.resumes bd).1.symm.trans pc)

/-- Block 0 never reaches main's return. -/
theorem EntryPos.notBack {l entry H₀ now y} (h : EntryPos l entry H₀ now y)
    (done_ : RowStop l .tokenizer (atPrefix l entry) y.machine) : False := by
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  obtain ⟨_,state,g,t,j,src,walkAt,path,le,active,only⟩ := h
  rcases Nat.lt_or_ge j 15 with lt | ge
  · exact builderNotAtBack active state.symm (entryInside path lt).1 (state ▸ rip)
  · obtain rfl : j = 15 := by omega
    obtain ⟨w,e,_,walk,shifted⟩ := walkAt
    cases entryEnd path walk
    have at_ := ripOfPc active.agrees active.running ((shiftedPc shifted).trans (tableTargetPc _ w))
    rw [at_] at rip
    exact absurd rip (by decide)

/-- The block-0 span, handing over at the public vocabulary malloc. -/
noncomputable def entrySpan (l : Launch) (entry : List Decision) (H₀ : HeapState) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) 0x40639d where
  holds := EntryPos l entry H₀
  physical h := h.2.1
  safe h run away := by
    obtain ⟨g,t,j,src,_,path,lt,active,_,rfl⟩ := h.inside run away
    exact (EntryPos.physical src path lt active).1
  network h run away id event := by
    obtain ⟨g,t,j,src,_,path,lt,active,_,rfl⟩ := h.inside run away
    exact engine_network_absent id event ((EntryPos.physical src path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨g,t,j,src,_,path,lt,active,_,rfl⟩ := h.inside run away
    exact (EntryPos.physical src path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨g,t,j,src,_,path,lt,active,_,rfl⟩ := h.inside run away
    exact builderSiteFacts active h.2.1.symm (entryInside path lt).1
  boundary h done_ := (h.notBack done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨g,t,j,src,walkAt,path,lt,active,only,rfl⟩ := h.inside run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    obtain ⟨w,e,args,walk,shifted⟩ := walkAt
    obtain ⟨t',step⟩ := entryNext path walk lt
    obtain ⟨after_,alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm (entryInside path lt).1
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    refine ⟨⟨p++[.run i],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      g,t',j+1,src,⟨w,e,args,walk,shifted⟩,path.trans (.succ step (.zero _)),by omega,after_,alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨g,t,j,src,walkAt,path,lt,active,only,rfl⟩ := h.inside run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    have away' := builderRequestNone active state.symm (entryInside path lt).1
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p++[.schedule d],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      g,u,j,src,walkAt,path,by omega,active,only⟩
  keepTrigger := by
    intro now y z f a u h _ run away go
    obtain ⟨g,t,j,src,walkAt,path,lt,active,only,rfl⟩ := h.inside run away
    obtain ⟨⟨p,rfl,outside⟩,state,_⟩ := h
    obtain ⟨w,e₀,args,walk,shifted⟩ := walkAt
    have away' := builderRequestNone active state.symm (entryInside path lt).1
    obtain ⟨outside',state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every f a with no|⟨opened,st,dl,tm,found,kind,armed,go',_⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    let ex : Expiration := ⟨f,st,dl,tm⟩
    have same : y.machine.external.openFiles=g.external.openFiles := by rw [stored path active]
    have arm : ex.armed g.external := ⟨opened,same ▸ found,kind,armed⟩
    have path' := expiredPath path (fun pre short => (entryInside pre (by omega)).2) f st dl tm
    have walk' := expiredPath walk (fun pre short => (entryInside pre short).2) f st dl tm
    have endFiles : e₀.cursor.store.openFiles = g.external.openFiles := by rw [stepsN_store walk]
    have shifted' := shifted.afterTimer tm (by rw [endFiles,←same]; exact found) kind armed
    have runs : Running (expiredState y f st dl tm) l.tid (u.withStore (expiredKernel u.cursor.store f st dl tm)) := by
      rw [active.relation.store]; exact active.running.expired ..
    exact ⟨⟨p++[.trigger f a],by rw [List.append_assoc],outside'⟩,by rw [List.append_assoc]; exact state',
      ex.atState g,_,j,src.expired ex arm src.files.noFiles,⟨w,_,args,walk',shifted'⟩,path',by omega,
      ⟨active.agrees.expired f st dl tm,runs⟩,onlyTask_expiredKernel only f st dl tm⟩
  decode := by
    intro now y z i u h _ run away go
    obtain ⟨g,t,j,src,_,path,lt,active,_,rfl⟩ := h.inside run away
    refine ⟨by simp [Composition.callAt],?_⟩
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact builderDecoded active (entryInside path lt).1

private theorem entryStackOk : instrs.lifting.StackOk "build_tokenizer" entryStack := by
  have tokEntry : image.entry "build_tokenizer" = some ⟨Fn.build_tokenizer.fn,place_build_tokenizer⟩ := rfl
  have mainEntry : image.entry "main" = some ⟨Fn.main.fn,place_main⟩ := rfl
  exact ⟨_,tokEntry,.call mainEntry rfl (by decide +kernel) (.nil (by decide +kernel))⟩

/-- From the tokenizer cut, block 0 runs to the vocabulary malloc's entry; the
caller continues there with any reached position. -/
theorem entryWalk {l entry H₀} (cut : CutState l .tokenizer entry H₀)
    (here : Here carry l .tokenizer (atPrefix l entry))
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) {b : Nat}
    (next : ∀ {now y th}, EntryPos l entry H₀ now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some 0x40639d →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) entry (atPrefix l entry)
      (b + (15 + armedCount (atPrefix l entry).external)) := by
  obtain ⟨th,entered,ag,run,only⟩ := enterCut here instrs entryStack entryStackOk
    (by intro r hr; cases hr <;> rename_i h <;> cases h)
  have place : Thread.enter image Cut.tokenizer.block.1 Cut.tokenizer.block.2
      (argsOf (Machine.ThreadContext.capture (atPrefix l entry))) (atPrefix l entry).external entryStack =
      some (srcThread (atPrefix l entry)) := by
    change Thread.enter image "build_tokenizer" 0 _ _ _ = _
    rw [Thread.enter_of_func Build.lookup]; rfl
  obtain rfl := Option.some.inj (place.symm.trans entered)
  obtain ⟨w,args,_,steps⟩ := tableProgram cut cut.extra.1
  have held : EntryPos l entry H₀ entry (launchThread image (atPrefix l entry) l.tid (some (srcThread (atPrefix l entry)))) :=
    ⟨⟨[],by simp,OutsidePrefix.start ex⟩,rfl,atPrefix l entry,_,0,Retimed.start (by decide) cut here.1,
      ⟨w,_,args,steps,Shifted.start _⟩,.zero _,by decide,⟨ag,run⟩,only⟩
  have walk := Walk.ofBlock steps Build.lookup
    (by change 0+15≤((Fn.build_tokenizer.ir place_build_tokenizer).counts 0).length; rw [blockLength]; omega) (Locality.b0 _ _)
  exact (entrySpan l entry H₀).indexedThen next _ ⟨_,_,held,ag,run,only,walk,tableTargetPc _ w⟩ (Nat.le_refl _)

/-- What the walk delivers at the public vocabulary malloc: the timer-shifted
`tableTarget` thread on the reached store `k`, with the store history since
block 0's last write, the builder's malloc arguments, the actual decision
suffix, and the retimed source whose store differs from `k` only in backing. -/
theorem EntryPos.atTarget {l entry H₀ now y th} (h : EntryPos l entry H₀ now y)
    (run : Running y l.tid th) (pc : Thread.pc image th = some 0x40639d) :
    ∃ p w k g, now = entry ++ p ∧ OutsidePrefix l entry p ∧ atPrefix l now = y.machine ∧
      Build.TableArgs (entryCall (atPrefix l entry)) w ∧
      TimersExpired (Build.firstMem (entryCall (atPrefix l entry))) k ∧ y.machine.external = k ∧
      th = (tableTarget (atPrefix l entry) w).withStore k ∧
      AtThread l.tid y th ∧ OnlyTask y.machine l.tid ∧
      Retimed l entry H₀ g ∧ y.machine.external = {g.external with backing := y.machine.external.backing} := by
  obtain ⟨⟨p,rfl,outside⟩,state,g,t,j,src,walkAt,path,le,active,only⟩ := h
  have same := runningUnique run active.running
  subst same
  obtain ⟨w,e,args,walk,shifted⟩ := walkAt
  rcases Nat.lt_or_ge j 15 with lt | ge
  · exfalso
    obtain ⟨e',found,rip⟩ := active.relation.boundary.rip
    have at_ := ripOfPc active.agrees active.running pc
    exact builderNotAtSite active state.symm (entryInside path lt).1 0x40639d (by decide) (state ▸ at_)
  obtain rfl : j = 15 := by omega
  cases entryEnd path walk
  obtain ⟨k,times,rfl⟩ := shifted
  have store : ((tableTarget (atPrefix l entry) w).withStore k).cursor.store = y.machine.external :=
    active.relation.store
  refine ⟨p,w,k,g,rfl,outside,state,args,?_,?_,?_,active,only,src,stored path active⟩
  · exact times
  · exact store.symm.trans rfl
  · rfl

end ProvableZdr.Llama2c.BuildTokenizer.Machine

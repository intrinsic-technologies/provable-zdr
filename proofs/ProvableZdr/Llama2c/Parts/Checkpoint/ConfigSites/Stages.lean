import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Walk
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Memory
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Config
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointShortConsumed

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Mallocng.ScratchDepth.Interior Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations

abbrev blank := fun (_ : KernelState) (_ : Decision) => ([] : List Unit)

abbrev Next (l : Launch) (ds : List Decision) (stop : Pin) : Prop :=
  ∀ tail, (Ladder.trace P l.initial (ds ++ tail)).ending = .exhausted →
    SiteFacts l (ds ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ stop l (ds ++ front)

theorem bind {l ds stop mid} (first : Next l ds mid)
    (then_ : ∀ q, mid l (ds++q) → Next l (ds++q) stop) : Next l ds stop := by
  intro tail live
  rcases first tail live with facts | ⟨q,r,rfl,end_⟩
  · exact .inl facts
  rw [←List.append_assoc] at live
  rcases then_ q end_ r live with facts | ⟨a,b,rfl,end_⟩
  · exact .inl (List.append_assoc .. ▸ facts)
  · exact .inr ⟨q++a,b,(List.append_assoc ..).symm,List.append_assoc .. ▸ end_⟩

structure Anchor (l : Launch) (ds0 : List Decision) (H0 : HeapState) (p : FileMalloc l)
    (pages : ReadFileVector.Pages) (first : Call) : Prop where
  context : ReaderFopenContext l ds0 H0 p.a
  origin : FileOrigin p pages
  close : B16CloseSite l p
  owner : FileOwner p
  closeContext : B16CloseContext l p (reg (atPrefix l ds0) .rdi)
  apart : ReaderPathApart l ds0 p.J
  opened : ∃ n o rs, p.openResult n o rs ∧ word o.values 0 ≠ 0 ∧ First o first

noncomputable abbrev readThread (b : Nat) (pc : Ptr) (v : Regs) (k : KernelData) : Thread KernelData :=
  ⟨"fread",0,0,⟨v,Fn.fread.b0 place_fread,k⟩,frames b pc []⟩

theorem enterRead (b : Nat) (pc : Ptr) (v : Regs) (k : KernelData) :
    Thread.enterFn image "fread" v k (frames b pc []) = some (readThread b pc v k) := by
  rw [Thread.enterFn_of_func Fread.lookup,Thread.enter_of_func Fread.lookup]; rfl

abbrev ctrl (v : Regs) := (savedControls v).2 = Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80

theorem readCtrl {l : Launch} {x : State image} {b pc v k} (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (readThread b pc v k)) :
    (argsOf (LinuxUser.Machine.ThreadContext.capture x.machine))[39] = v[39] := by
  rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
  exact ((running_relation ag run).boundary.at_knows 39 39 (by
    change (39,39) ∈ entryMap (Fn.fread.live 0); decide +kernel)).2.symm

structure Entry {l ds0 H0 p pages first} (a : Anchor l ds0 H0 p pages first)
    (b pos : Nat) (pc : Ptr) (c : Call) (ds : List Decision) (x : State image) : Prop where
  actual : AtThread l ds0 H0 (.fileOpen (Fread.fp c) p.J) ds x (readThread b pc c.args c.mem)
  reads : HeaderReads blank first [] 488 l.initial l.ports.model pages l.body pos c []
  item : TimerItem c 488 l.initial l.ports.model pages l.body pos
  mem : c.mem = x.machine.external
  ret : c.ret = pc
  regs : ReaderCallEntry l ds0 c.args
  shape : layout l ds0 c.args c.mem
  path : pathAt l ds0 c.mem
  gs : Writable code c.mem 0x417324 4
  source : sourceAt l ds0 x.machine

theorem Entry.memory {l ds0 H0 p pages first a b pos pc c ds x}
    (e : @Entry l ds0 H0 p pages first a b pos pc c ds x) : MemoryAt l ds0 c.mem :=
  ⟨e.shape.2.2.2.2.2.2.2.1,e.shape.2.2.2.2.2.2.2.2,e.path,e.gs,e.mem ▸ e.actual.reads,e.mem ▸ e.actual.tidWord⟩

theorem Entry.control {l ds0 H0 p pages first a b pos pc c ds x}
    (e : @Entry l ds0 H0 p pages first a b pos pc c ds x) : ctrl c.args := by
  have h := e.actual.control
  rw [readCtrl e.actual.agrees e.actual.running] at h
  exact h

theorem Entry.afterRead {l ds0 H0 p pages first a b pos pc c ds x body stop}
    (e : @Entry l ds0 H0 p pages first a b pos pc c ds x) (rules : LocalRules)
    (back : (Fn.read_checkpoint.ir place_read_checkpoint).blocks b = some body)
    (dst : HeaderDestination c)
    (cont : ∀ {now y o rs}, Fread.Timer.regularSpec.post c o rs →
      ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) p.J) now y.machine → Agrees instrs.lifting y →
      Running y l.tid (block b body o.values o.store []) → OnlyTask y.machine l.tid → Next l now stop) :
    Next l ds stop := by
  let mid : Pin := fun _ now => ∃ y o rs, Fread.Timer.regularSpec.post c o rs ∧
    ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) p.J) now y.machine ∧ Agrees instrs.lifting y ∧
    Running y l.tid (block b body o.values o.store []) ∧ OnlyTask y.machine l.tid
  apply bind (mid:=mid)
  · exact freadSegment rules e.actual e.item e.mem e.regs (enterRead ..) e.ret back dst mid
      (fun post fr ag run only => ⟨_,_,_,post,fr,ag,run,only⟩)
  · rintro _ ⟨_,_,_,post,fr,ag,run,only⟩; exact cont post fr ag run only

theorem frameAfterWalk {l ds0 H0 ph ds x m t now y u k kMid W} (rules : LocalRules)
    (frame : ReaderFrame l ds0 H0 ph ds x.machine) (run : Running x l.tid t)
    (ag : Agrees instrs.lifting x) (store : t.cursor.store = m)
    (reach : AtPrefixVM l ds now y u) (endStore : u.cursor.store = k)
    (kept : KeptBytes m kMid W) (time : TimersExpired kMid k)
    (within : ∀ r ∈ W, InDest (readerSp l ds0) r.1 r.2 4096) :
    ReaderFrame l ds0 H0 ph now y.machine := by
  obtain ⟨pref,ex,same,out,ag',run',_,phys,pipe,kern⟩ := reach
  have h1 : m = x.machine.external := store.symm.trans (running_relation ag run).store
  have h2 : k = y.machine.external := endStore.symm.trans (running_relation ag' run').store
  exact rules.ofKeptBytes l frame (h1 ▸ kept) within (h2 ▸ time)
    pref ex same out ⟨phys,pipe⟩ kern

theorem pushRetime {o : KernelData} {a pc : Ptr} {k} (h : TimersExpired (memStore o a pc) k) :
    ∃ m, TimersExpired o m ∧ k = memStore m a pc := by
  generalize heq : memStore o a pc = m0 at h
  induction h generalizing o with
  | refl => exact ⟨o,.refl _,heq.symm⟩
  | @expire src next f opened st dl time found target armed _ ih =>
    subst src
    have same : (memStore o a pc).openFiles = o.openFiles := by
      obtain ⟨_,eqn⟩ := (KeptBytes.store o a pc).eq; rw [eqn]
    rw [same] at found
    obtain ⟨m,h,eqn⟩ := ih (o:=expiredKernel o f st dl time) (memStore_expiredKernel ..)
    exact ⟨m,.expire time found target armed h,eqn⟩

theorem blockWalk {b body v m u} (back : (Fn.read_checkpoint.ir place_read_checkpoint).blocks b = some body)
    (write : Llama2c.Main.BuildTokenizerSampler.BodyKeeps body)
    (positive : 0 < (Fn.read_checkpoint.counts b).length)
    (step : (block b body v m []).blockStep image = .next u) :
    ReaderWalk (block b body v m []) u := by
  apply ReaderWalk.ofBlock (StepsN.of_blockStep (F:=Fn.read_checkpoint.ir place_read_checkpoint) Llama2c.ReadCheckpoint.lookup step) rfl
  · change 0 + max 1 ((Fn.read_checkpoint.counts b).length-0) ≤ (Fn.read_checkpoint.counts b).length
    omega
  · exact CheckpointNative.Locality.read_checkpoint.blocks b _ back
  · exact write

theorem ReaderWalk.trans {a b c} (h : ReaderWalk a b) (k : ReaderWalk b c) : ReaderWalk a c := by
  induction h with
  | done => exact k
  | next fn loc writes step rest ih => exact .next fn loc writes step (ih k)

end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites

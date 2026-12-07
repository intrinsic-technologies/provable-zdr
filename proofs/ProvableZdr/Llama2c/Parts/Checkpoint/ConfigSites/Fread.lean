import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Replay
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderPath

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Interior Mallocng Mallocng.ScratchDepth.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointClosure

theorem timesTrans {a b c : KernelData} (h : TimersExpired a b) (h' : TimersExpired b c) :
    TimersExpired a c := by
  induction h with
  | refl => exact h'
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih h')

theorem retimePost {c o rs m} (post : Fread.Timer.regularSpec.post c o rs)
    (time : TimersExpired o.store m) : Fread.Timer.regularSpec.post c {o with store := m} rs := by
  obtain ⟨nom,abi,res,df,t,eqn⟩ := post
  exact ⟨nom,abi,res,df,timesTrans t time,congrArg (fun out : Fdopen.Out => {out with store := m}) eqn⟩

theorem exactPost {c o rs} (post : freadSpec.post c o rs) : Fread.Timer.regularSpec.post c o rs := by
  obtain ⟨nom,original,elapsed,eqn⟩ := post
  exact eqn ▸ retimePost original elapsed

abbrev InDest (sp dst : Ptr) (n : Nat) (depth : Nat) : Prop :=
  ((sp - BitVec.ofNat 64 depth).toNat ≤ dst.toNat ∧ dst.toNat+n ≤ (sp-48).toNat) ∨
  ((sp+104).toNat ≤ dst.toNat ∧ dst.toNat+n ≤ (sp+392).toNat)

theorem destWithin {l ds0 H0 ph ds s c pos pages} (frame : ReaderFrame l ds0 H0 ph ds s)
    (regs : ReaderCallEntry l ds0 c.args) (dst : HeaderDestination c)
    (item : TimerItem c 488 l.initial l.ports.model pages l.body pos)
    {depth : Nat} (lo : 96 ≤ depth) (hi : depth ≤ 4096) :
    InDest (readerSp l ds0) (Fread.dst c) (Fread.size c).toNat depth := by
  have win := item.room.window
  have sp : c.rsp = readerSp l ds0 - 96 := regs.rsp
  have floor := frame.statics.floor
  have sub (j : Nat) (h : j ≤ 4096) :
      (readerSp l ds0 - BitVec.ofNat 64 j).toNat = (readerSp l ds0).toNat - j :=
    rsp_sub_toNat (by omega)
  have at96 := sub 96 (by decide)
  change (readerSp l ds0 - 96).toNat = _ at at96
  rcases dst with ⟨k,small,addr,width⟩ | ⟨addr,width⟩
  · left
    have a := toNat_add_ofNat win.high (i:=k) (by omega)
    rw [addr,a,sp,at96,sub depth hi]
    change _ ∧ _ ≤ (readerSp l ds0 - BitVec.ofNat 64 48).toNat
    rw [sub 48 (by decide)]
    omega
  · right
    have top := frame.statics.top
    have high : (readerSp l ds0).toNat + 393 ≤ Memory.userLimit := by
      have lim : AddressSpace.userAddressLimit + 393 ≤ Memory.userLimit := by decide
      omega
    have a : c.rsp + 200 = readerSp l ds0 + 104 := by rw [sp]; bv_omega
    rw [addr,a,width]
    exact ⟨Nat.le_refl _,by
      change (readerSp l ds0 + BitVec.ofNat 64 104).toNat + 28 ≤ (readerSp l ds0 + BitVec.ofNat 64 392).toNat
      rw [toNat_add_ofNat high (by decide),toNat_add_ofNat high (by decide)]; omega⟩

/-- Physical fread invocation at a reader call site. The terminal predicate
    receives its actual output and its frame at the first post-RET prefix. -/
theorem freadSegment {l ds0 H0 ds c H pages pos b body pc x t}
    (rules : LocalRules) (atT : AtThread l ds0 H0 (.fileOpen (Fread.fp c) H) ds x t)
    (item : TimerItem c 488 l.initial l.ports.model pages l.body pos)
    (mem : c.mem = x.machine.external) (regs : ReaderCallEntry l ds0 c.args)
    (entered : Thread.enterFn image "fread" c.args c.mem (frames b pc []) = some t)
    (ret : c.ret = pc) (back : (Fn.read_checkpoint.ir place_read_checkpoint).blocks b = some body)
    (dst : HeaderDestination c)
    (stop : Pin)
    (finish : ∀ {now z o rs}, Fread.Timer.regularSpec.post c o rs →
      ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) H) now z.machine →
      Agrees instrs.lifting z → Running z l.tid (block b body o.values o.store []) →
      OnlyTask z.machine l.tid → stop l now)
    (tail : List Decision) (live : (Ladder.trace P l.initial (ds ++ tail)).ending = .exhausted) :
    SiteFacts l (ds ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ stop l (ds ++ front) := by
  let outer := frames b pc []
  have ent : Thread.enterFn image "fread" c.args x.machine.external outer = some t := mem ▸ entered
  have ready : freadSpec.pre c c.args x.machine.external := ⟨⟨rfl,mem.symm⟩,item.ready⟩
  have frame := atT.frame
  have entry : CallEntry l "fread" c.args ds x t outer :=
    ⟨ent,frame.ex,frame.at_,atT.agrees,atT.running,atT.only,frame.physical,frame.kernel⟩
  have local_ := rules.checkpointFreadObligations l frame ready rfl rfl regs entry
  have sp : word c.args 4 = reg x.machine .rsp := by
    have run := atT.running
    rw [Thread.enterFn_of_func Fread.lookup] at ent
    cases ent
    exact congrArg (Value.get 64) ((running_relation atT.agrees run).boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Fn.fread.live 0); decide +kernel)).2
  have floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _
    rw [←sp,regs.rsp]
    have h := frame.statics.floor
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0 - BitVec.ofNat 64 96).toNat
    rw [rsp_sub_toNat (by omega)]; omega
  obtain ⟨_,_,staged,_,_⟩ := frame.kernel.staged
  have walk := freadWalked (entry:=ds) ready frame.kernel.quiet.current frame.kernel.noKvm ent
    atT.agrees atT.running atT.only floor frame.kernel.socketAbsent staged.zombies
  have checked := noFaultSpec_rankedReturn walk Fread.Timer.regular_contract
    (fun _ _ _ _ _ _ h => h) ready ent atT.running atT.only (fun _ _ h => h.elim)
  have contract := noFaultSpec_satisfies Fread.Timer.regular_contract (fun _ _ _ _ _ _ h => h)
  obtain ⟨n,segments⟩ := contract.callSteps_mayFault ready ent
  have steps := segments instrs.knows instrs.lifting l.tid atT.running.current atT.only _ ReplyHistory []
  have rank : ScopedRank l freadSpec c outer (n+1) [] x :=
    .running atT.agrees atT.running atT.only steps
  have popped {o rs} (post : freadSpec.post c o rs) :
      Thread.ret image outer o = .next (block b body o.values o.store []) :=
    retTo back ((TimerItem.returnedABI (exactPost post)).1.1.trans (congrArg (fun a => some (⟨64,a⟩ : Value)) ret))
  have ins : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_
  have logged : NativeReplies l ds (ds ++ []) [] := by simp only [List.append_nil]; exact .start
  suffices h : SiteFacts l ((ds ++ []) ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ stop l ((ds ++ []) ++ front) by
    simpa only [List.append_nil] using h
  refine replay local_ checked (fun _ _ h => h.elim) stop (fun _ _ h => ⟨_,popped h⟩)
      ?_ tail ins logged rank frame.physical frame.kernel (by simpa using live)
  intro p z u o rs i y v interior _ _ _ post pop go agree run only phys ker
  cases (popped post).symm.trans pop
  have nx := rowPrefixNext interior.physical.1 (interior.physical.2.symm ▸ (step_next go).1)
  have after := rules.afterFread l frame ready rfl rfl regs entry post
    (destWithin frame regs dst item (by decide) (by decide))
    ((List.prefix_append ds p).trans (List.prefix_append _ _)) nx.1 nx.2
    (walk.noEntry_next checkpointNoHeapClosure_excludesHeap interior _)
    (running_relation agree run).store phys ker
  exact finish (exactPost post) after agree run only

end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites

import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.LineWalk
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.LineSetup

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem retTimes {c : Call} {k} (el : TimersExpired c.mem k) :
    (Call.ret ⟨c.args,k⟩) = c.ret := loadTimes el _ _

theorem returnableTimes {c : Call} {k} (el : TimersExpired c.mem k) (ret : c.Returnable) :
    (Call.Returnable ⟨c.args,k⟩) := by
  have read {m n} (el : TimersExpired m n) (rd : Readable m c.rsp 8) : Readable n c.rsp 8 := by
    induction el with
    | refl => exact rd
    | expire _ _ _ _ _ ih => exact ih rd
  exact ⟨read el ret.1,retTimes el ▸ ret.2⟩

theorem guardTimes {c : Call} {k st} (el : TimersExpired c.mem k) (guard : ReturnGuard c st) :
    ReturnGuard ⟨c.args,k⟩ st := by
  cases st with
  | nil => exact guard
  | cons fr rest => cases fr <;> simp only [ReturnGuard, retTimes el] at guard ⊢ <;> exact guard

theorem chatFrame (k : Nat) (pc : BitVec 64) :
    ChatStack (.call "chat" k (some ⟨64,pc⟩) :: mainCaller) := by
  refine ⟨[_],rfl,?_⟩
  intro fr hit
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨_,_,_,rfl,.inl (by decide),trivial⟩

theorem fsKept {v w : Regs} (ctrl : savedControls v = savedControls w) : word v 53 = word w 53 :=
  congrArg Prod.fst ctrl

theorem eosOutput {l ds H t out p x store phase epoch user}
    (cut : CutState l .chat ds H) (transport : PureTransport l ds)
    (newline : FileCall .newline l ds) (f : CounterFacts l ds H t out)
    (mem : Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop t.tokens)
      store t.J phase epoch user (t.pos+1))
    (count : memLoad store (Alloc.sp (chatActivationAt l ds H).caller + 92) 32 = Assistant.length t.v)
    (spent : Loop.pipeSpent l store ≤ prefixLimit t.pos + Output.guideBytes t.pos t.fresh)
    (run : Running x l.tid ((t.site.atPhase .finish Img.place_chat out store).withStack mainCaller))
    (mark : Mark l ds t.J t.visits p x) (eos : Output.eos t.site out = true) :
    Chunk .output l ds t.J t.visits (StageAt l ds H .limit) p x := by
  let entry := atPrefix l ds
  have fit := mem.capacity
  rw [show memLoad store (Alloc.sp ((chatActivationAt l ds H).loop t.tokens).caller + 92) 32 =
      Assistant.length t.v from count] at fit
  have i := f.selected.indexBound
  obtain ⟨w,path,pass⟩ := route t.site out store (by rw [f.index]; omega) (by rw [f.length]; omega)
  have branch : Output.action (Output.pending out) (Output.eos t.site out) = .newline := by simp [Output.action,eos]
  rw [branch] at path
  have same : store = x.machine.external := (running_relation mark.agrees run).store
  have pers : ChatPersistent l entry store := same ▸ mark.persistent
  have apart : Basic.Space.FilesApart store := same ▸ mark.phys.kernel.filesApart
  have sp : word w 4 = Alloc.sp (chatCaller entry) :=
    (congrArg (Value.get 64) pass.kept.stack).trans (f.sampled.stack.trans f.selected.stack)
  have fs : word w 53 = 0x418078 := (fsKept pass.kept.controls).trans ((fsKept f.sampled.controls).trans
    ((fsKept f.selected.controls).trans (chatFsBase_of_cut cut)))
  have dir : w[22].get 1 = 0 := pass.kept.df ▸ f.sampled.df ▸ f.selected.df
  have slot : Musl.Fmt.Region store (word w 4 - 8) 8 := by
    rw [sp]
    change Musl.Fmt.Region store (Alloc.sp ((chatActivationAt l ds H).loop t.tokens).caller - 8) 8
    simpa using mem.room.sub 0 8 (by decide) (by decide)
  obtain ⟨c,push,args⟩ := pushLine t.site w store slot
  obtain ⟨n,_,walk⟩ := path.trans push apart
  have budget := f.cost (piece := 0) (by decide)
  rw [branch] at budget
  have price : Loop.pipeSpent l store + 1 ≤ prefixLimit (t.pos+1) :=
    Nat.le_trans (Nat.add_le_add_right spent 1) budget
  have enough : Loop.pipeSpent l store + 1 ≤ Llama2c.outMax := by
    have := Llama2c.ChatLoop.total (Nat.succ_le_of_lt f.short) price (Nat.zero_le 1)
    simpa using this
  obtain ⟨ready,⟨ep,atCall⟩,cnt,sorted,cost⟩ := lineSetup (H := H) (ds := ds) (tokens := t.tokens) (s := t.site) pers mem sp fs dir enough args
  cases n with
  | zero =>
    have fn {a b} (h : Walk 0 a b) : a.fn = b.fn := by cases h; rfl
    exact (by decide : "chat" ≠ "putchar") (fn walk) |>.elim
  | succ n =>
    apply bind (Chunk.ofPure (k := .output) (transport mark.cursor run walk.steps (walk.purePath apart)))
    rintro q y ⟨cur,active,elapsed⟩
    change TimersExpired c.mem y.machine.external at elapsed
    let d : Call := ⟨c.args,y.machine.external⟩
    have frame := heldTimes ready.alive atCall elapsed
    have alive := ready.alive.afterTimers elapsed
    have entryD : FileEntry .newline l entry t.J d phase :=
      ⟨ready.arg,returnableTimes elapsed ready.ret,ready.rsp,ready.fs,ready.df,alive,frame.stdio,
        frame.input,frame.task,(spentTimes elapsed l) ▸ ready.credit⟩
    have call := (newline entryD cur (chatFrame _ _) (guardTimes elapsed (ReturnGuard.newline args _))
      (Output.Newline.entry (.eos t.site) d mainCaller) active).chunk
    apply mapChunk call
    rintro r z ⟨o,rs,u,_,post,ret,returned,last⟩
    have abi : c.Returns o :=
      ⟨post.abi.1.trans (congrArg (fun ptr : BitVec 64 => some (⟨64,ptr⟩ : Value)) (retTimes elapsed)),post.abi.2⟩
    cases Thread.Outcome.next.inj (ret.symm.trans (Output.Newline.resume args abi mainCaller))
    have full := widenFrame alive post.frame
    obtain ⟨⟨ep',held⟩,cnt',sort',_⟩ := afterOutput (ds := ds) (H := H) (tokens := t.tokens) alive post.alive frame post.stdio post.input post.task post.space post.fs full
    have rsp : word o.values 4 = word out 4 := by
      rw [abi.2.1,args.rsp,BitVec.sub_add_cancel]
      exact congrArg (Value.get 64) pass.kept.stack
    have df : o.values[22] = out[22] := post.df.trans (args.df.trans pass.kept.df)
    have limit := Loop.afterNewline pass args abi rsp df eos f.sampled.token
    have storeEq : o.store = z.machine.external := (running_relation last.agrees returned).store
    apply f.limit limit held (cnt'.trans ((loadTimes elapsed _ _).trans (cnt.trans count)))
    · have bill := post.spent
      change Loop.pipeSpent l o.store ≤ Loop.pipeSpent l y.machine.external + 1 at bill
      rw [spentTimes elapsed,cost] at bill
      exact Nat.le_trans bill price
    · exact returned
    · apply last.mark (storeEq ▸ post.alive) (storeEq ▸ held.heap)
      rw [←storeEq,sort',loadTimes elapsed,sorted,same]
      exact mark.sorted

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput

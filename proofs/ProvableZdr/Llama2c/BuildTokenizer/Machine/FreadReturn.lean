import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecord
import ProvableZdr.Llama2c.Musl.Stdio.FreadTimer

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Musl.Stdio Img

/-- The regular destination contract has only a normal return. -/
def regularRead : CallsSpec where
  Ctx := Call
  pre := Fread.Timer.regularSpec.pre
  post := Fread.Timer.regularSpec.post
  size := Fread.Timer.regularSpec.size

theorem regularReadBudget (limit : Nat) : CallsBudgetAt image "fread" regularRead limit (144 * limit + 100) := by
  intro c args m bound ready stack
  obtain ⟨t,entered,game⟩ := Fread.Timer.regular_budget limit c args m bound ready stack
  refine ⟨t,entered,?_⟩
  intro K L tid current alone α obs acc
  apply Calls.mapEnd (game K L tid current alone α obs acc)
  rintro log u (normal | ⟨_,_,impossible,_⟩)
  · exact normal
  · exact impossible.elim

theorem freadReturnPC {c : Call} {f : Build.Field} {v w m}
    (call : c = ⟨w,Build.pushed v (f.store v m) f.pc⟩)
    (args : Build.ReadArgs f v w m) (wr : Writable image.code m (Build.slot v) 8) : c.ret = f.pc := by
  subst c
  change memLoad _ (word w 4) 64 = _
  rw [args.stack]
  apply memLoad_memStore_kernel image.code _ _ (by decide) (by decide)
  cases f with
  | header | score | length => exact wr
  | piece => exact (KeptBytes.store m (word v 14) (word v 0)).writable wr

/-- The physical comparison after a one-item fread chooses the next
    builder block or its shared short-read diagnostic. -/
def ReadGuard (f : Build.Field) (out : Fread.Out) (outer : Build.Frames) : Prop :=
    (word out.values 0 = 1 ∧ ∃ w,
      (Build.block (f.label+1) f.afterBody out.values out.store outer).blockStep image =
        .next (Build.block (f.label+2) f.successBody w out.store outer) ∧ RegistersKeptBut [19] out.values w) ∨
    (word out.values 0 = 0 ∧ ∃ w,
      (Build.block (f.label+1) f.afterBody out.values out.store outer).blockStep image =
        .next (Build.block 22 Fn.build_tokenizer.b22 w out.store outer) ∧ RegistersKeptBut [19] out.values w)

theorem freadBranch {c : Call} {f : Build.Field} {out rs}
    (post : Fread.Timer.regularSpec.post c out rs) (outer : Build.Frames) :
    ReadGuard f out outer := by
  obtain ⟨nominal,_,result,_,_,same⟩ := post
  have values := congrArg (fun z : Fread.Out => z.values) same
  change out.values = nominal.values at values
  cases result with
  | full hist one =>
    have count : word out.values 0 = 1 := values.symm ▸ one
    exact .inl ⟨count,Build.fullRead f _ _ _ count⟩
  | sticky hist less sticky zero | stopped hist less callback stopped mem zero =>
    have count : word out.values 0 = 0 := values.symm ▸ zero
    exact .inr ⟨count,Build.shortRead f _ _ _ (by rw [count]; decide)⟩

private theorem popRead {c : Call} {f : Build.Field} {o rs}
    (post : regularRead.post c o rs) (returnPC : c.ret = f.pc) (outer : Build.Frames) :
    Thread.ret image (Build.frames (f.label+1) f.pc outer) o =
      .next (Build.block (f.label+1) f.afterBody o.values o.store outer) := by
  obtain ⟨nominal,abi,_,_,_,same⟩ := post
  have tag := congrArg (fun z : Fread.Out => z.tag) same
  change o.tag = nominal.tag at tag
  unfold Build.frames
  rw [Thread.ret_call,tag,abi.1,returnPC,ite_eq_left (by cases f <;> decide),Thread.enter_of_func Build.lookup]
  cases f <;> rfl

/-- Continue a regular tokenizer fread at its physical RET, with its actual
    arguments, store, ordered reply history and branch on the item count. -/
theorem freadThen {l : Launch} {dest stop ds entry I suffix} {c : Call} {f : Build.Field} {outer : Build.Frames}
    (returnPC : c.ret = f.pc)
    (next : ∀ p i y (out : Fread.Out) rs, I (p ++ [.run i]) y →
      Agrees instrs.lifting y → Running y l.tid (Build.block (f.label+1) f.afterBody out.values out.store outer) →
      OnlyTask y.machine l.tid →
      (Ladder.trace P l.initial ((ds ++ p) ++ [.run i])).ending = .exhausted →
      atPrefix l ((ds ++ p) ++ [.run i]) = y.machine → out.store = y.machine.external →
      Fread.Timer.regularSpec.post c out rs → NativeReplies l entry (ds ++ p) rs →
      ReadGuard f out outer →
      IndexedToCut l dest stop ((ds ++ p) ++ [.run i]) y.machine suffix) :
    IndexedResume l instrs dest stop ds entry I regularRead c (Build.frames (f.label+1) f.pc outer) suffix := by
  intro p z u out rs prior live atZ ag run only ret post history
  refine ⟨_,popRead post returnPC outer,?_⟩
  intro i y before go inv agree returned alone ex atY store
  exact next p i y out rs inv agree returned alone ex atY
    (store.trans (congrArg (fun s : KernelState => s.external) atY)) post history (freadBranch post outer)

/-- Play the native one-item call from the actual entry and its placed frames. -/
theorem freadToCut {l : Launch} {dest stop ds I suffix limit} {c : Call} {f : Build.Field} {outer : Build.Frames}
    {F : CallerFrame l instrs stop}
    (handoff : NativeHandoff l instrs dest stop ds F I
      (NativeEnd l instrs regularRead c (Build.frames (f.label+1) f.pc outer)))
    {p x t} (ready : Fread.Timer.RegularReady c) (bound : (Fread.size c).toNat ≤ limit)
    (entered : Thread.enterFn image "fread" c.args c.mem (Build.frames (f.label+1) f.pc outer) = some t)
    (entryMem : x.machine.external = c.mem)
    (ex : (Ladder.trace P l.initial (ds++p)).ending = .exhausted) (atX : atPrefix l (ds++p) = x.machine)
    (inv : I p x) (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (room : F.expiryBudget ≤ suffix)
    (resume : IndexedResume l instrs dest stop ds (ds++p) I regularRead c (Build.frames (f.label+1) f.pc outer) suffix) :
    IndexedToCut l dest stop (ds++p) x.machine (suffix+1+(144*limit+100)) := by
  obtain ⟨thread,en,game⟩ := regularReadBudget limit c c.args c.mem bound ⟨⟨rfl,rfl⟩,ready⟩ _
  cases Option.some.inj (en.symm.trans entered)
  exact allocatorToCutAndSites handoff (game _ instrs.lifting l.tid (entryMem ▸ run.current) (entryMem ▸ only) _ ReplyHistory [])
    ex atX inv ag run only room (fun _ _ h => h.elim) resume

end ProvableZdr.Llama2c.BuildTokenizer.Machine

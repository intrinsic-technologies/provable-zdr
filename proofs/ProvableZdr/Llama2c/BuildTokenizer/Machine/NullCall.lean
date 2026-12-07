import ProvableZdr.Llama2c.BuildTokenizer.Machine.NullGame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadReturn

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.NullRead
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Musl.Stdio Img

/-- The only returning NULL-destination read yields zero items in the actual
    output registers, after all expiries at the outer RET. -/
theorem returned {c : Call} {o rs} (post : spec.post c o rs) :
    c.Returns o ∧ word o.values 0=0 := by
  obtain ⟨_,nominal,abi,_,zero,_,_,same⟩ := post
  have values := congrArg (fun x : Fread.Out => x.values) same
  have tag := congrArg (fun x : Fread.Out => x.tag) same
  change o.values=nominal.values at values
  change o.tag=nominal.tag at tag
  exact ⟨⟨tag.trans abi.1,values ▸ abi.2⟩,values ▸ zero⟩

/-- The result returns to the recorded builder instruction, whose item-count
    comparison enters block 22. The continuation receives both physical prefixes. -/
theorem thenShort {l : Launch} {dest stop ds entry I suffix} {c : Call} {f : Build.Field} {outer : Build.Frames}
    (pc : c.ret=f.pc)
    (next : ∀ p i y (out : Fread.Out) rs, I (p++[.run i]) y → Agrees instrs.lifting y →
      Running y l.tid (Build.block (f.label+1) f.afterBody out.values out.store outer) → OnlyTask y.machine l.tid →
      (Ladder.trace P l.initial ((ds++p)++[.run i])).ending=.exhausted → atPrefix l ((ds++p)++[.run i])=y.machine →
      out.store=y.machine.external → spec.post c out rs → NativeReplies l entry (ds++p) rs →
      (∃ w, (Build.block (f.label+1) f.afterBody out.values out.store outer).blockStep image =
        .next (Build.block 22 Fn.build_tokenizer.b22 w out.store outer) ∧ RegistersKeptBut [19] out.values w) →
      IndexedToCut l dest stop ((ds++p)++[.run i]) y.machine suffix) :
    IndexedReturn l instrs dest stop ds entry I spec c (Build.frames (f.label+1) f.pc outer) suffix := by
  intro p z u out rs inv live at_ ag run only ret post log
  obtain ⟨abi,zero⟩ := returned post
  refine ⟨Build.block (f.label+1) f.afterBody out.values out.store outer,?_,?_⟩
  · unfold Build.frames
    rw [Thread.ret_call,abi.1,pc,ite_eq_left (by cases f <;> decide),Thread.enter_of_func Build.lookup]
    cases f <;> rfl
  · intro i y _ _ kept agree active alone ex atY store
    exact next p i y out rs kept agree active alone ex atY
      (store.trans (congrArg (fun s : KernelState => s.external) atY)) post log
      (Build.shortRead f _ _ _ (by rw [zero]; decide))

/-- The FILE read and the row continuation share the same decision history.
    Only the certified store branch invokes the caller's SIGSEGV cleanup. -/
theorem toCut {l : Launch} {dest stop ds I suffix} {c : Call} {f : Build.Field} {outer : Build.Frames}
    {F : CallerFrame l instrs stop}
    (handoff : NativeHandoff l instrs dest stop ds F I (CallsEnd (K:=instrs.knows) image spec c
      (Build.frames (f.label+1) f.pc outer) l.tid ReplyHistory []))
    {p x t} (ready : spec.pre c c.args c.mem)
    (entered : Thread.enterFn image "fread" c.args c.mem (Build.frames (f.label+1) f.pc outer)=some t)
    (entryMem : x.machine.external=c.mem)
    (live : (Ladder.trace P l.initial (ds++p)).ending=.exhausted) (state : atPrefix l (ds++p)=x.machine)
    (inv : I p x) (agree : Agrees instrs.lifting x) (running : Running x l.tid t) (alone : OnlyTask x.machine l.tid)
    (room : F.expiryBudget≤suffix)
    (fatal : ∀ {q y rs u}, NativeReplies l (ds++p) (ds++q) rs → I q y →
      (Ladder.trace P l.initial (ds++q)).ending=.exhausted → atPrefix l (ds++q)=y.machine →
      Agrees instrs.lifting y → Running y l.tid u → OnlyTask y.machine l.tid →
      StoreFaultThread instrs.knows image l.tid u → spec.fault instrs.knows c l.tid u rs →
      IndexedToCut l dest stop (ds++q) y.machine suffix)
    (resume : IndexedReturn l instrs dest stop ds (ds++p) I spec c (Build.frames (f.label+1) f.pc outer) suffix) :
    IndexedToCut l dest stop (ds++p) x.machine (suffix+1+147) := by
  obtain ⟨t',en,walk⟩ := budget 0 c c.args c.mem (Nat.zero_le _) ready _
  cases Option.some.inj (en.symm.trans entered)
  apply handoff.returnOrFinish (walk _ instrs.lifting l.tid (entryMem ▸ running.current) (entryMem ▸ alone) _ ReplyHistory [])
    live state inv agree running alone room _ resume
  intro q y rs u log kept ex at_ ag run only finish
  have observed (events : List (KernelState × Decision)) : callsObserved ReplyHistory events=events := by
    induction events with
    | nil => rfl
    | cons h tail ih => simpa only [callsObserved,List.flatMap_cons,ReplyHistory,List.singleton_append] using congrArg (List.cons h) ih
  rcases finish with (⟨fn,out,events,found,last,stack,ret,post,history⟩ | ⟨_,_,no,_⟩) | ⟨evidence,events,fault,history⟩
  · have same : rs=events := by simpa only [List.nil_append,observed] using history
    exact .inl ⟨out,⟨fn,found,last,stack,ret⟩,same ▸ post⟩
  · exact no.elim
  · have same : rs=events := by simpa only [List.nil_append,observed] using history
    obtain ⟨cert⟩ := evidence.resolve (fun _ h => (Option.some.inj h).symm)
    exact .inr (fatal log kept ex at_ ag run only cert (same ▸ fault))

end ProvableZdr.Llama2c.BuildTokenizer.Machine.NullRead

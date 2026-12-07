import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Wrapper
import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Core

/-! **Public `fseek(f, 0, SEEK_END)`** on the unlocked read-only checkpoint FILE, from the public
entry to the caller: the unlocked tail jump to `__fseeko_unlocked`, `lseek(3, 0, SEEK_END)` through
the FILE's seek callback, and the return of zero with the FILE's read and write windows cleared and
`F_EOF` cleared. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

def prepared (c : Call) := Fseek.linked {c with mem := Fflush.pushed c}

structure Ready (a : Fseek.Activation) : Prop where
  entry : Fflush.Entry a.caller
  rep : FileRep a.caller.mem (Fseek.fp a.caller) .checkpoint
  ret : a.caller.Returnable
  whence : (word a.caller.args 2).setWidth 32=2
  offset : word a.caller.args 6=0
  site : prepared a.caller=a.snapshot
  quiet : CurrentQuiet a.snapshot
  handler : ∀ tid, a.snapshot.current=some tid → ¬HandlerAt a.snapshot tid 0x410a6f
  kvm : NoKvm a.snapshot
  noTimer : NoArmedTimer a.snapshot

abbrev childActivation (a : Fseek.Activation) (inner : Call) : Fseek.Activation := ⟨inner,a.snapshot,a.desc⟩

theorem Tail.ret {c inner} (tail : Tail c inner) (h : Fflush.Entry c) (ret : c.Returnable) : inner.ret=c.ret := by
  unfold Call.ret; rw [tail.stack,tail.memory]
  simpa [StackWords.slot,readSaved,Fflush.spills] using (Fflush.ExitFrame.pushed h ret).saved 0 (by decide)

theorem Tail.linked {c inner} (tail : Tail c inner) : Fseek.linked inner=prepared c := by
  unfold prepared Fseek.linked Fseek.cleared Fflush.pushed Fflush.spills Fseek.seekSlot Fseek.fp
  simp only [save,StackWords.slot,tail.memory,tail.stack,tail.file,tail.saved.1,tail.saved.2.1,tail.saved.2.2.1]
  rfl

theorem Ready.core {a inner} (h : Ready a) (tail : Tail a.caller inner) : Fseek.Ready (childActivation a inner) := by
  let c := a.caller
  have fr := Fflush.pushFrame c
  have view : Memory.space inner.mem=Memory.space c.mem := tail.memory ▸ fr.space
  have pc := tail.ret h.entry h.ret
  have addr (i : Fflush.Slot) : StackWords.slot inner i=StackWords.slot c i := by unfold StackWords.slot; rw [tail.stack]
  have file : FileAccess inner.mem (Fflush.fp inner) := by
    change FileAccess inner.mem (word inner.args 7); rw [tail.file]
    exact WriteRequest.fileAccessOfSpace h.entry.file view
  have rep : FileRep inner.mem (Fseek.fp inner) .checkpoint := by
    change FileRep inner.mem (word inner.args 7) .checkpoint
    rw [tail.memory,tail.file]
    apply h.rep.ofFieldsWithFlags fr.space
    · rw [Fflush.pushedField h.entry 0 32 (by decide) (by decide)]; exact h.rep.flags
    · intro off bits hi; exact Fflush.pushedField h.entry off bits hi.2.2 hi.2.1
  have site := tail.linked.trans h.site
  have fileEq : Fflush.fp inner=Fflush.fp c := tail.file
  refine ⟨⟨file,?_,?_,⟨?_,?_,?_⟩,?_⟩,rep,?_,?_,?_,site,?_,?_,?_,?_⟩
  · rw [fileEq]; exact h.entry.nonnull
  · rw [tail.memory,fileEq]; exact (Fflush.pushedField h.entry 140 32 (by decide) (by decide)).trans h.entry.unlocked
  · intro i; rw [addr,tail.memory]; exact fr.readable (h.entry.room.read _)
  · intro i nz; rw [addr,tail.memory]; exact fr.writable (h.entry.room.write i nz)
  · intro i j ne; rw [addr,addr]; exact Apart.of_space' view (h.entry.room.apart i j ne)
  · intro i; rw [addr,fileEq]; exact Apart.of_space' view (h.entry.apart i)
  · exact ⟨by rw [tail.stack,tail.memory]; exact fr.readable h.ret.1,pc ▸ h.ret.2⟩
  · change (word inner.args 2).setWidth 32=2; rw [tail.whence]; exact h.whence
  · change word inner.args 6=0; rw [tail.offset]; exact h.offset
  · change CurrentQuiet (Fseek.linked inner); rw [site]; exact h.quiet
  · change ∀ tid, (Fseek.linked inner).current=some tid → ¬HandlerAt (Fseek.linked inner) tid 0x410a6f
    rw [site]; exact h.handler
  · change NoKvm (Fseek.linked inner); rw [site]; exact h.kvm
  · change NoArmedTimer (Fseek.linked inner); rw [site]; exact h.noTimer

def Post (a : Fseek.Activation) (o : Fseek.Out) (rs : List (KernelState × Decision)) : Prop :=
  a.caller.Returns o ∧ word o.values 0=0 ∧ ∃ inner, Tail a.caller inner ∧ Fseek.Post (childActivation a inner) o rs

def spec : CallsSpec true where
  Ctx := Fseek.Activation
  pre a v m := a.caller.Holds v m ∧ Ready a
  post a o rs := Post a o rs ∧ o.values[22]=a.caller.args[22]

theorem finish {a inner o rs} (h : Ready a) (tail : Tail a.caller inner)
    (body : Fseek.Post (childActivation a inner) o rs) : Post a o rs := by
  have abi := body.1
  have pc := tail.ret h.entry h.ret
  exact ⟨⟨abi.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) pc),abi.2.1.trans (congrArg (·+8) tail.stack),
    tail.saved.trans abi.2.2⟩,body.2.1,inner,tail,body⟩

theorem budget : ∀ lim, CallsBudgetAt image "fseek" spec lim 80 := by
  intro lim a v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨t₀,inner,start₀,child,go⟩ := enter h.entry h.ret []
  obtain ⟨u₀,ent₀⟩ : ∃ u₀, Thread.enterFn image "__fseeko_unlocked" inner.args inner.mem []=some u₀ := by
    rw [Thread.enterFn_of_func Fseek.lookup]; exact ⟨_,rfl⟩
  obtain ⟨t,u',start,childEnt,route,dfChild⟩ :=
    Direction.tailPrefix (f:="fseek") (by decide) start₀ ent₀ (go u₀ ent₀) s
  obtain ⟨u,entered,body⟩ := Fseek.budget 0 (childActivation a inner) _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,h.core child⟩ s
  have same : u'=u := Option.some.inj (childEnt.symm.trans entered)
  subst u'
  obtain ⟨j,cap,path⟩ := route
  obtain ⟨back,store⟩ := (Fflush.pushFrame a.caller).eq
  have input := child.memory.trans store
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry inner.mem tid :=
    (show CallsTaskEntry a.caller.mem tid from ⟨cur,only⟩).of_tasks (by rw [input]) (by rw [input])
  have segment := Calls.mapEnd (body K L tid nested.current nested.alone α obs acc)
    (Q:=fun observed u => CallsEnd image spec a s tid obs acc observed u K) (by
      intro observed end_ endpoint
      rcases endpoint with ((⟨F,o,rs,found,last,stack,what,post,log⟩|⟨_,_,impossible,_⟩)|⟨_,_,impossible,_⟩)
      · exact CallsEnd.of_returnThread ⟨F,found,last,stack,what⟩ ⟨finish h child post.1,post.2.trans dfChild⟩ log
      · exact impossible.elim
      · exact impossible.elim)
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) path segment).mono (by omega)

/-- **Public `fseek` satisfies its contract** for SEEK_END at offset zero on the checkpoint FILE. -/
theorem contract : SatisfiesCalls image "fseek" spec := fun N => ⟨80,budget N⟩

end ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public

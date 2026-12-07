import ProvableZdr.Llama2c.Musl.Stdio.VfprintfBufferMode
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure FormatContext (dry : FnSpec KernelData) (body : CallsSpec true) where
  caller : Call
  inspect : Call → dry.Ctx
  render : Call → body.Ctx
  drySize : Nat
  outputSize : Nat

structure FormatRoom {dry : FnSpec KernelData} (B : dry.Ctx → Nat) {body : CallsSpec true} (a : FormatContext dry body) (first : Bool := false) : Prop where
  inspect : DryFacts dry a.inspect a.caller
  dryBound : ∀ inner, CoreChild a.caller inner 0 → inner.mem=dryMem a.caller → Arrived a.caller inner 2 dryPC → B (a.inspect inner)≤a.drySize
  checked : ∀ inner, CoreChild a.caller inner 0 → inner.mem=dryMem a.caller → Arrived a.caller inner 2 dryPC → ∀ o, dry.post (a.inspect inner) o →
    ((word o.values 0).setWidth 32).msb=false ∧ BufferRoom first a.caller o.store ∧
    o.store.current=a.caller.mem.current ∧ o.store.tasks=a.caller.mem.tasks
  output : ∀ inner, CoreChild a.caller inner 0 → inner.mem=dryMem a.caller → Arrived a.caller inner 2 dryPC → ∀ o, dry.post (a.inspect inner) o →
    ∀ actual, CoreChild a.caller actual (stream a.caller) → word actual.args 5=0 → actual.mem=renderMem first a.caller o.store →
    Arrived a.caller actual 19 OutputSite.buffered.pc →
    body.size (a.render actual)≤a.outputSize ∧ body.pre (a.render actual) actual.args actual.mem ∧
      ∀ mid rs, body.post (a.render actual) mid rs →
        actual.Returns mid ∧ OutputFooter a.caller mid.store ∧ memLoad mid.store (errSlot a.caller) 32=oldError a.caller o.store ∧ NoArmedTimer mid.store

def AtRender {dry body} (a : FormatContext dry body) (actual : Call) (first : Bool := false) : Prop :=
  ∃ d checked, CoreChild a.caller d 0 ∧ d.mem=dryMem a.caller ∧ dry.post (a.inspect d) checked ∧
    CoreChild a.caller actual (stream a.caller) ∧ word actual.args 5=0 ∧ actual.mem=renderMem first a.caller checked.store ∧ Arrived a.caller actual 19 OutputSite.buffered.pc

/-- The dry formatter and emitting formatter may have different specs.
The only observed calls in this buffered path belong to the emitting pass. -/
def bufferedSpec {dry : FnSpec KernelData} (B : dry.Ctx → Nat) (body : CallsSpec true) (first : Bool := false) : CallsSpec true where
  Ctx := FormatContext dry body
  size a := a.drySize+a.outputSize
  pre a v m := a.caller.Holds v m ∧ FormatRoom B a first
  post a o rs := a.caller.Returns o ∧ ∃ d checked actual mid, CoreChild a.caller d 0 ∧ d.mem=dryMem a.caller ∧
    dry.post (a.inspect d) checked ∧ CoreChild a.caller actual (stream a.caller) ∧ actual.mem=renderMem first a.caller checked.store ∧
    body.post (a.render actual) mid rs ∧ word actual.args 5=0 ∧ Arrived a.caller actual 19 OutputSite.buffered.pc ∧
    o.store=restored a.caller mid.store ∧ memLoad mid.store (errSlot a.caller) 32=oldError a.caller checked.store ∧ NoArmedTimer o.store ∧
    word o.values 0=(status a.caller mid.store ((word mid.values 0).setWidth 32)).setWidth 64 ∧ Arrived a.caller d 2 dryPC
  exit a tid w rs := ∃ actual, AtRender a actual first ∧ body.exit (a.render actual) tid w rs
  faultMap := body.faultMap
  fault K a tid w rs := ∃ actual, AtRender a actual first ∧ body.fault K (a.render actual) tid w rs

theorem bufferModeBudget (first : Bool) {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (inspect : SatisfiesWithin image "printf_core" dry B)
    {body : CallsSpec true} {limit n} (render : CallsBudgetAt image "printf_core" body limit n) :
    CallsBudgetAt image "vfprintf" (bufferedSpec B body first) limit (limit+n+(if first then 107 else 71)) := by
  intro a v m size pre s
  obtain ⟨⟨rfl,rfl⟩,g⟩ := pre
  obtain ⟨t,checked,d,w,ent,found,dmem,arrivedDry,parsed,r,path⟩ := dryPhase inspect g.inspect s
  obtain ⟨accepted,room,curEq,taskEq⟩ := g.checked d found dmem arrivedDry checked parsed
  rw [accepted,ite_eq_right (by decide)] at path
  obtain ⟨actual,u,child,bp,mem,entered,route⟩ := renderRoute r room s
  have actualRun : Arrived a.caller actual 19 OutputSite.buffered.pc := ⟨s,t,u,_,ent,entered,path.trans route⟩
  obtain ⟨bounded,ok,footer⟩ := g.output d found dmem arrivedDry checked parsed actual child bp mem actualRun
  change a.drySize+a.outputSize≤limit at size
  obtain ⟨z,en,game⟩ := render (a.render actual) actual.args actual.mem (by omega) ok (frame 19 OutputSite.buffered.pc::s)
  obtain rfl := Option.some.inj (entered.symm.trans en)
  obtain ⟨_,written⟩ := renderFrame first a.caller checked.store
  obtain ⟨back,hm⟩ := written.eq
  have actualMem := mem.trans hm
  have enteredMem := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have arrived : AtRender a actual first := ⟨d,checked,found,dmem,parsed,child,bp,mem,actualRun⟩
  have db := g.dryBound d found dmem arrivedDry
  refine ⟨t,ent,?_⟩
  intro K L tid cur only α obs base_
  have atCore : CallsTaskEntry actual.mem tid := (show CallsTaskEntry a.caller.mem tid from ⟨cur,only⟩).of_tasks
    (by rw [actualMem]; exact curEq) (by rw [actualMem]; exact taskEq)
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (bufferedSpec B body first) a s tid obs base_)
      (n+(20+1)) base_ u := by
    apply Calls.resumeOrStop (b:=20) (game K L tid atCore.current atCore.alone α obs base_) (enteredMem ▸ atCore)
    · intro mid rs post _
      obtain ⟨abi,f,old,nt⟩ := footer mid rs post
      obtain ⟨fin,last,ret,rv,store⟩ := bufferedReturn child bp abi f
      refine ⟨_,outputResume .buffered child mem room.link abi s,?_⟩
      apply CallReturn.segment last rfl s nt (fun loc => loc "vfprintf" _ 19 _ lookup rfl)
      intro w end_
      have quiet : NoArmedTimer fin.store := by
        rw [store]; obtain ⟨_,eq⟩ := (KeptBytes.store mid.store (stream a.caller)
          (memLoad mid.store (stream a.caller) 32 ||| memLoad mid.store (errSlot a.caller) 32)).eq
        unfold restored; rw [eq]; exact nt
      exact CallsEnd.of_returnThread end_ ⟨ret,d,checked,actual,mid,found,dmem,parsed,child,mem,post,bp,actualRun,store,old,quiet,rv,arrivedDry⟩ rfl
    · intro w rs stopped log; exact .inl (.inr ⟨stopped,rs,⟨actual,arrived,log⟩,rfl⟩)
    · intro w rs fault log; exact .inr ⟨fault,rs,⟨actual,arrived,log⟩,rfl⟩
  obtain ⟨j,bound,steps⟩ := path.trans route
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps tail_).mono (by cases first <;> simp_all only [Bool.false_eq_true,↓reduceIte] <;> omega)

theorem bufferedBudget {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (inspect : SatisfiesWithin image "printf_core" dry B)
    {body : CallsSpec true} {limit n} (render : CallsBudgetAt image "printf_core" body limit n) :
    CallsBudgetAt image "vfprintf" (bufferedSpec B body) limit (limit+n+71) :=
  bufferModeBudget false inspect render

theorem firstContract {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (inspect : SatisfiesWithin image "printf_core" dry B)
    {body : CallsSpec true} (render : SatisfiesCalls image "printf_core" body) : SatisfiesCalls image "vfprintf" (bufferedSpec B body true) :=
  fun limit => let ⟨n,h⟩ := render limit; ⟨limit+n+107,bufferModeBudget true inspect h⟩

theorem bufferedContract {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (inspect : SatisfiesWithin image "printf_core" dry B)
    {body : CallsSpec true} (render : SatisfiesCalls image "printf_core" body) : SatisfiesCalls image "vfprintf" (bufferedSpec B body) :=
  fun limit => let ⟨n,h⟩ := render limit; ⟨limit+n+71,bufferedBudget inspect h⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf

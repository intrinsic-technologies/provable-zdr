import ProvableZdr.Llama2c.RunState.Machine.Retimed
import ProvableZdr.Llama2c.RunState.Machine.FieldWalk
import ProvableZdr.Mallocng.Calloc.Malloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.Locality.Calloc

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Composition.CallLegs Mallocng

/-- The executed instructions preceding the nested allocation are all in
    calloc. The endpoint alone can have malloc's exported symbol. -/
inductive CalleeFront : Nat → Thread KernelData → Thread KernelData → Prop where
  | end_ (t) : CalleeFront 0 t t
  | next {n t u z} (fn : t.fn="calloc") (local_ : ExpiryLocal image.code t.cursor.body)
    (step : t.step image=.next u) (tail : CalleeFront n u z) : CalleeFront (n+1) t z

theorem CalleeFront.append {n k t u z} (first : CalleeFront n t u) (last : CalleeFront k u z) :
    CalleeFront (n+k) t z := by
  induction first with
  | end_ => simpa using last
  | next fn local_ step rest ih => rw [Nat.succ_add];exact .next fn local_ step (ih last)

theorem CalleeFront.expire {n t u} (path : CalleeFront n t u) (f st dl tm) :
    CalleeFront n (t.withStore (expiredKernel t.cursor.store f st dl tm))
      (u.withStore (expiredKernel u.cursor.store f st dl tm)) := by
  induction path with
  | end_ => exact .end_ _
  | next fn loc step _ ih => exact .next fn loc (Llama2c.Main.BuildTokenizerSampler.stepExpiredOfLocal loc step f st dl tm) ih

theorem CalleeFront.walk {n t u} (h : CalleeFront n t u) : LocalExpiry.Walk image n t u := by
  induction h with
  | end_ => exact .zero _
  | next _ loc step _ ih => exact .succ loc step ih

private theorem withinBlock {n t u F} (path : LocalExpiry.Walk image n t u)
    (fn : t.fn="calloc") (found : image.func t.fn=some F)
    (room : t.index+n≤(F.counts t.label).length) : CalleeFront n t u := by
  induction path with
  | zero => exact .end_ _
  | @succ k t v z loc hit tail ih =>
    apply CalleeFront.next fn loc hit
    cases k with
    | zero => cases tail;exact .end_ _
    | succ k =>
      have before : t.index+1 < (F.counts t.label).length := by omega
      rw [Thread.step_inside found before] at hit
      split at hit
      · cases hit
        exact ih fn found (by change t.index+1+(k+1)≤(F.counts t.label).length;omega)
      · contradiction

private theorem bodyOfBlock {b f v m stack u} (n : Nat)
    (len : ((Fn.calloc.ir place_calloc).counts b).length=n) (pos : 0<n)
    (block : (Fn.calloc.ir place_calloc).blocks b=some (f place_calloc))
    (next : (Calloc.blk b f v m stack).blockStep image=.next u) :
    CalleeFront n (Calloc.blk b f v m stack) u := by
  have walk := StepsN.of_blockStep (F:=Fn.calloc.ir place_calloc) Calloc.lookup next
  have count : max 1 (((Fn.calloc.ir place_calloc).counts b).length-0)=n := by rw [len];omega
  rw [show max 1 (((Fn.calloc.ir place_calloc).counts (Calloc.blk b f v m stack).label).length-
       (Calloc.blk b f v m stack).index)=n from count] at walk
  have room : (Calloc.blk b f v m stack).index+n≤((Fn.calloc.ir place_calloc).counts b).length := by
    change 0+n≤_;simp only [Nat.zero_add,len,Nat.le_refl]
  exact withinBlock (LocalExpiry.Walk.ofBlock walk Calloc.lookup room (ScratchDepth.Interior.Locality.Calloc.blocks b _ block))
    rfl Calloc.lookup room

/-- The positive-width branch and the bounded product fix the three exact
    caller blocks, including after any timer shift of a proper prefix. -/
theorem markedFieldFront (f : Field) (c : HeapCall) (stack : Frames)
    (pre : HeapPre c c.call.args c.call.mem callocScratch (some (Calloc.count c.call)))
    (count : (word c.call.args 7).toNat=f.elements) (width : (word c.call.args 6).toNat=f.width) :
    ∃ args t, Thread.enterFn image "malloc" args (Calloc.pushed c.call Calloc.mallocPC)
        (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack)=some t ∧
      CalleeFront 12 (Calloc.blk 0 Fn.calloc.b0 c.call.args c.call.mem stack) t ∧
      Calloc.MallocSite c args := by
  have nz : word c.call.args 6≠0 := by
    intro zero
    have positive : 0<f.width := by cases f <;> decide
    rw [zero] at width;change 0=f.width at width;omega
  have bytes : Calloc.count c.call=f.bytes := by change _*_= _;rw [count,width];cases f <;> rfl
  have fits : Calloc.count c.call<2^64 := by rw [bytes];cases f <;> decide
  obtain ⟨u,first,input⟩ := Calloc.b0 pre
  rw [ite_eq_right nz] at first
  obtain ⟨v,second,input'⟩ := Calloc.b1 u (Calloc.prologue c.call)
  have product : (word u 7).toNat*(word u 6).toNat=Calloc.count c.call := congrArg (fun p => p.1.toNat*p.2.1.toNat) input
  rw [product,ite_eq_left fits] at second
  obtain ⟨args,third,site⟩ := Calloc.malloc_site pre (input'.trans input) fits stack
  have sym : image.func "malloc"=some (Fn.malloc.ir place_malloc) :=
    Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.malloc.fn,place_malloc⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="malloc")) rfl
  let back := Frame.call (σ:=KernelData) "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::stack
  obtain ⟨t,enter⟩ : ∃ t, Thread.enterFn image "malloc" args (Calloc.pushed c.call Calloc.mallocPC) back=some t := by
    rw [Thread.enterFn_of_func sym];exact ⟨_,rfl⟩
  change _=Thread.Outcome.ofOption (Thread.enterFn image "malloc" args (Calloc.pushed c.call Calloc.mallocPC) back) at third
  rw [enter] at third
  have a := bodyOfBlock (b:=0) (f:=Fn.calloc.b0) 6 rfl (by decide) rfl (Thread.blockStep_append_next first stack)
  have b := bodyOfBlock (b:=1) (f:=Fn.calloc.b1) 3 rfl (by decide) rfl (Thread.blockStep_append_next second stack)
  have d := bodyOfBlock (b:=2) (f:=Fn.calloc.b2) 3 rfl (by decide) rfl third
  exact ⟨args,t,enter,a.append (b.append d),site⟩

end ProvableZdr.Llama2c.RunState.Machine

import ProvableZdr.Llama2c.Musl.Stdio.Heap
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Stdio.FileHeap
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

def publicName (free : Bool) : Sym := if free then "free" else "malloc"
def implName (free : Bool) : Sym := if free then "__libc_free" else "__libc_malloc_impl"
noncomputable abbrev publicIR (free : Bool) := if free then Fn.free.ir place_free else Fn.malloc.ir place_malloc
noncomputable abbrev tailBody (free : Bool) := if free then Fn.free.b0 place_free else Fn.malloc.b0 place_malloc

set_option maxRecDepth 8192 in
theorem publicLookup (free : Bool) : image.func (publicName free)=some (publicIR free) := by
  cases free
  · exact Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.malloc.fn,place_malloc⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="malloc")) rfl
  · exact Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.free.fn,place_free⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="free")) rfl

private theorem identityArgs (v : Regs) (xs : Vector (Fin Reg.count) Reg.count)
    (identity : ∀ i : Fin Reg.count, xs[i]=i) : v.select xs=v := by
  apply Vector.ext
  intro i hi
  have eq := identity ⟨i,hi⟩
  simp only [Values.getElem_select]
  change xs[i]=⟨i,hi⟩ at eq
  exact congrArg (fun j : Fin Reg.count => v[j]) eq

/-- The public aliases each jump in one instruction with the same registers,
kernel state and return stack as the allocator implementation. -/
theorem jump (free : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ t, Thread.enterFn image (publicName free) v m s=some t ∧
      ∀ u, Thread.enterFn image (implName free) v m s=some u → StepsLe image 1 t u := by
  let t : Thread KernelData := ⟨publicName free,0,0,⟨v,tailBody free,m⟩,s⟩
  refine ⟨t,?_,?_⟩
  · rw [Thread.enterFn_of_func (publicLookup free)]; cases free <;> rfl
  · intro u ent
    apply StepsLe.blockAt (publicLookup free) _ (by cases free <;> decide)
    have step : t.blockStep image=.ofOption (Thread.enterFn image (implName free) v m s) := by
      dsimp only [t]
      rw [Thread.blockStep_enter (publicLookup free)]
      cases free
      · change Thread.transfer image _ _ _ (.jump ⟨.fn "__libc_malloc_impl", v.select (RegMap.args (entryMap (Fn.malloc.live 0)) 55),m⟩)=_
        rw [identityArgs v _ (by decide +kernel),Thread.transfer_jump_fn]; rfl
      · change Thread.transfer image _ _ _ (.jump ⟨.fn "__libc_free", v.select (RegMap.args (entryMap (Fn.free.live 0)) 55),m⟩)=_
        rw [identityArgs v _ (by decide +kernel),Thread.transfer_jump_fn]; rfl
    rw [ent] at step; exact step

/-- Export A's contracts at the two symbols called by __fdopen and fclose. -/
theorem publicBudget {S : CallsSpec} {limit N} (free : Bool) (body : CallsBudgetAt image (implName free) S limit N) :
    CallsBudgetAt image (publicName free) S limit (1+N) := by
  intro c v m size pre s
  obtain ⟨u,callee,run⟩ := body c v m size pre s
  obtain ⟨t,enter,path⟩ := jump free v m s
  obtain ⟨j,cap,steps⟩ := path u callee
  refine ⟨t,enter,?_⟩
  intro K L tid cur alone α obs acc
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) steps (run K L tid cur alone α obs acc)).mono (by omega)

theorem mallocPublic {tid} (heap : Mallocng.HeapContracts image (rule tid)) :
    SatisfiesCalls image "malloc" (Mallocng.mallocSpec (rule tid)) := by
  intro limit
  obtain ⟨N,body⟩ := heap.malloc limit
  exact ⟨1+N,publicBudget false body⟩

theorem freePublic {tid} (heap : Mallocng.HeapContracts image (rule tid)) :
    SatisfiesCalls image "free" (Mallocng.freeSpec (rule tid)) := by
  intro limit
  obtain ⟨N,body⟩ := heap.free limit
  exact ⟨1+N,publicBudget true body⟩

end ProvableZdr.Llama2c.Musl.Stdio.FileHeap

import ProvableZdr.Llama2c.Musl.Fn.ExitPureHook
import ProvableZdr.Llama2c.Musl.Fn.Clones
import ProvableZdr.Llama2c.Img.Evals147

namespace ProvableZdr.Llama2c.Exit.History
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img Fn.__funcs_on_exit

private theorem lookup : image.func "__funcs_on_exit"=some (ir place___funcs_on_exit) :=
  Image.ofList_func (code:=Img.code) namesNodup (e:=⟨fn,place___funcs_on_exit⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__funcs_on_exit")) rfl

noncomputable abbrev weakThread (c : Call) (rs : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__funcs_on_exit",0,0,⟨c.args,b0 place___funcs_on_exit,c.mem⟩,rs⟩

theorem enterWeak (c : Call) (rs : List (Frame KernelData)) :
    Thread.enterFn image "__funcs_on_exit" c.args c.mem rs = some (weakThread c rs) := by
  rw [Thread.enterFn_of_func lookup]
  rfl

/-- The registry hook consists of a single RET. Its physical output includes the
return tag read from the pushed stack word and the unchanged register frame. -/
theorem weakReturn (c : Call) (ready : c.Returnable) :
    ∃ o, (weakThread c []).blockStep image = .done o ∧ Crt.cloneSpec.post c o := by
  obtain ⟨rd,low⟩ := ready
  rw [Thread.blockStep_enter lookup,b0_eval]
  change Readable c.mem (c.args[4].get 64) 8 at rd
  change (memLoad c.mem (c.args[4].get 64) 64).toNat<Memory.userLimit at low
  rw [ite_eq_left ⟨rd,low⟩,Thread.transfer_returned,Thread.ret_nil]
  refine ⟨_,rfl,?_⟩
  refine ⟨⟨rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,rfl,rfl,?_⟩
  intro i hi
  simp only [calleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (e|e|e|e|e|e|e|e|e|e|e) <;> subst i <;> rfl

/-- Count the one-instruction registry hook and record that memory is identical. -/
theorem weakWithin : SatisfiesWithin image "__funcs_on_exit" Crt.cloneSpec (fun _ => 1) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ready⟩
  obtain ⟨o,ret,post⟩ := weakReturn c ready
  exact ⟨_,o,enterWeak c [],ExecWithin.doneAt lookup ret (by decide : (counts 0).length ≤ 1),post⟩

/-- Discharge the first of exit's three Hook premises from local memory
    facts at its push. No syscall, control-flow or termination premise remains. -/
theorem weakHook {K : Knows} (L : Lifting image K) (tid : Tid) {c : ExitCall} {I J : Invariant}
    (localMem : ∀ rs w m, AtHook c (I rs) w m → Readable m (word w 4-8) 8 ∧ NoArmedTimer m)
    (nextInv : ∀ rs w m, AtHook c (I rs) w m → ∀ v, VM.RegistersPreserved calleeSaved w v →
      v[4]=⟨64,word w 4⟩ → J rs v (push w m 16)) :
    Hook L tid c I J "__funcs_on_exit" 16 8 (Fn.exit.b8 place_exit) [4] 2 := by
  apply pureHook L tid (n:=1) weakWithin rfl
  intro rs w m old a sp incoming
  let x : Call := ⟨a,push w m 16⟩
  obtain ⟨read,unarmed⟩ := localMem rs w m old
  have stack : x.rsp=word w 4-8 := by change a[4].get 64=_; rw [sp]; rfl
  have wrote : KeptBytes m x.mem [(word w 4-8,8)] := KeptBytes.store ..
  have ret : x.ret=pc 16 := by unfold Call.ret; rw [stack]; exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ old.slot
  have ok : x.Returnable := ⟨stack ▸ wrote.readable read,ret ▸ (by decide +kernel : (pc 16).toNat<Memory.userLimit)⟩
  have nt : NoArmedTimer x.mem := by obtain ⟨_,eq⟩ := wrote.eq; rw [eq]; exact unarmed
  refine ⟨x,⟨⟨rfl,rfl⟩,ok⟩,Nat.le_refl _,nt,?_⟩
  rintro o ⟨abi,mem,rsp,saved⟩
  have reg : VM.RegistersPreserved calleeSaved w a := incoming.preserved (by decide +revert)
  have preserved := reg.trans saved
  have afterSp : word o.values 4=word w 4 := by rw [abi.2.1,stack]; exact BitVec.sub_add_cancel ..
  have afterRaw : o.values[4]=⟨64,word w 4⟩ := by rw [rsp,stack,BitVec.sub_add_cancel]
  refine ⟨by rw [abi.1,ret]; simp,?_,(preserved.get 3 (by decide) (by decide)).trans old.status,?_⟩
  · rw [mem]; exact nextInv rs w m old _ preserved afterRaw
  · change Writable image.code o.store (word o.values 4-8) 8
    rw [mem,afterSp]; exact wrote.writable old.slot

end ProvableZdr.Llama2c.Exit.History

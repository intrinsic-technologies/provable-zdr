import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Span
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Returns
import ProvableZdr.Llama2c.Main.Cleanup.TransformerInvoke
import ProvableZdr.Llama2c.Main.Cleanup.DestructorFrame

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Cleanup

set_option maxRecDepth 12000

noncomputable def wrapper (w : Regs) (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"free",0,0,⟨w,Img.Fn.free.b0 Img.place_free,m⟩,s⟩

theorem entered (w m stack) : Thread.enterFn Img.image "free" w m stack=some (wrapper w m stack) := by
  have fn : Img.image.func "free"=some (Img.Fn.free.ir Img.place_free) :=
    Image.ofList_func (code:=Img.code) Img.namesNodup (i:=39) rfl
  rw [Thread.enterFn_of_func fn]
  rfl

theorem wrapperAt {l row p H w m stack x} (at_ : AtCursor l row p H (wrapper w m stack) x) :
    TimersExpired m x.machine.external ∧ Running x l.tid (wrapper w x.machine.external stack) := by
  obtain ⟨_,run,k,hist,rfl⟩ := at_.runs
  have store : k=x.machine.external := (running_relation at_.agrees run).store
  subst k
  exact ⟨hist,run⟩

private theorem wrapperRegisters {x tid w m stack} (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid (wrapper w m stack)) :
    reg x.machine .rsp=word w 4 ∧ x.machine.RIP=0x406127 := by
  have here := (runningAt ag run).2
  have live : (4,4)∈entryMap (Img.Fn.free.live 0) := by decide +kernel
  have val := (here.at_knows 4 4 live).2
  obtain ⟨e,atFn,pc⟩ := here.rip
  have found : Img.image.entry "free"=some ⟨Img.Fn.free.fn,Img.place_free⟩ := rfl
  cases Option.some.inj (found.symm.trans atFn)
  exact ⟨(congrArg (Value.get 64) val).symm,pc⟩

private theorem stackBounds {l s z top} (h : Resources l s (top+8)) {k : Nat} (small : k≤32)
    (sp : reg z .rsp=top-BitVec.ofNat 64 k) :
    0x401100≤(reg z .rsp).toNat ∧ (reg z .rsp).toNat≤top.toNat ∧
    top.toNat+8≤AddressSpace.userAddressLimit := by
  have back := h.destructorReturnBound
  change (top+8-8).toNat+8≤AddressSpace.userAddressLimit at back
  rw [BitVec.add_sub_cancel] at back
  have pos := h.window.at_ (k:=976+k) (by omega)
  have outer_ := h.window.at_ (k:=976) (by decide)
  have floor := h.stackBase
  change 0x419000≤(top+8+968).toNat-32712 at floor
  rw [show top+8+968-BitVec.ofNat 64 (976+k)=top-BitVec.ofNat 64 k by rw [BitVec.ofNat_add]; bv_omega,←sp] at pos
  rw [show top+8+968-BitVec.ofNat 64 976=top by bv_omega] at outer_
  exact ⟨by omega,by omega,back⟩

/-- Admit one selected heap state on the actual wrapper-entry prefix. The
pointer and saved caller PC belong to this ordinal of the destructor. -/
theorem invoke {l row p H x I n b} {c : HeapCall} (site : InnerFreeReturn)
    (cut : CutState l .freeTokenizer row I) (at_ : Point l row p H x)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (wrapper c.call.args x.machine.external site.frames))
    (only : OnlyTask x.machine l.tid) (limit : CallsBudgetAt Img.image "free" (freeSpec replyRule) 0 n)
    (pre : (freeSpec replyRule).pre c c.call.args x.machine.external)
    (env : c.E=heapEnv l) (heap : c.H=H) (ret : c.call.ret=site.pc)
    {k : Nat} (small : k≤32) (sp : c.call.rsp=reg (atPrefix l row) .rsp-BitVec.ofNat 64 k)
    (next : ∀ {finish y o J}, Point l row finish J y → Agrees Img.instrs.lifting y →
      Running y l.tid (site.returned o) → OnlyTask y.machine l.tid →
      HeapAt l finish J → o.store=y.machine.external →
      HeapPost c o J freeScratch none → J.allocs=c.H.allocs.filter (·.1 != word c.call.args 7) →
      BytesKept c.call.mem o.store J.allocs → RowSuffix l .freeTokenizer (atPrefix l row) b finish y) :
    RowSuffix l .freeTokenizer (atPrefix l row) (b+(n+1+armedCount l.initial.external)) p x := by
  have mem : c.call.mem=x.machine.external := pre.1.holds.2.symm
  obtain ⟨rsp,rip⟩ := wrapperRegisters ag run
  have ptr : c.call.rsp=reg (atPrefix l p) .rsp := at_.state ▸ rsp.symm
  let s := atPrefix l row
  obtain ⟨⟨res,_,_⟩,_⟩ := (show FreeTokenizerSlot l I s from cut.extra)
  obtain ⟨floor,below,high⟩ := stackBounds res small (rsp.trans sp)
  have inv : HeapInv (heapEnv l) (atPrefix l p).external H := by rw [at_.state,←heap,←env]; exact pre.1.inv
  have paid := at_.history.heap inv
  have word_ : Composition.Word (atPrefix l p) (reg (atPrefix l p) .rsp) 8 site.pc.toNat := by
    apply wordOfLoad
    · rw [←ptr,at_.state,←mem]; exact pre.1.ret.1
    · decide
    · rw [at_.state]; omega
    · rw [←ptr,at_.state,←mem]; exact ret
  have pc : FreeEntryAt l site.pc p p := ⟨⟨⟨p,at_.exhausted,rfl⟩,at_.state ▸ run.current,at_.state ▸ run.user,at_.state ▸ rip⟩,rfl,word_⟩
  obtain ⟨_,_,one,_,_⟩ := at_.kernel.staged
  let data_ : ReleaseArrival l .freeTokenizer row p x c H site.pc :=
    ⟨trivial,at_.exhausted,at_.state,paid,at_.history.walk,at_.history.budget,at_.physical run,
      at_.kernel.armedBound,pc,env,heap,ptr,at_.state ▸ mem,ret,floor,at_.kernel.socketAbsent,one.zombies,
      at_.state ▸ below,Nat.lt_of_le_of_lt high (by decide)⟩
  obtain ⟨u,ent,body⟩ := limit c c.call.args x.machine.external (Nat.le_refl _) pre site.frames
  cases Option.some.inj ((entered ..).symm.trans ent)
  apply prependFree site data_ pre (entered ..) ag run only (body Img.instrs.knows Img.instrs.lifting l.tid run.current only _ ReplyHistory [])
  intro q i y o rs J finish _ output ex state ag' run' alone safe pipe after_ walk budget _ hp allocs bytes
  have stored := output.trans (congrArg (fun t : KernelState => t.external) state)
  have old : Transport l s c.call.mem := mem ▸ at_.carry
  have afterMem := old.free (mem ▸ run.current) (mem ▸ pre.1.inv) env hp
  apply next ⟨ex,state,.ofHeap after_ walk budget,safe,pipe,stored ▸ afterMem⟩ ag' run' alone after_ stored hp _ bytes
  rwa [heap]

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree

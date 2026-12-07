import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreeFrame
import ProvableZdr.Llama2c.Main.Cleanup.SamplerSaved
import ProvableZdr.Llama2c.Main.Cleanup.NativeEntry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Composition.CallLegs
open Mallocng Llama2c.Calls Llama2c.BuildTokenizer.Machine Cleanup

set_option maxRecDepth 12000

/-- RSP, RBX, FS and DF are live at main block 29 after the sorted-index free. -/
theorem registers {x tid o} (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid (LegPlans.Site.freeTokenizer.back o [])) :
    reg x.machine .rsp=word o.values 4 ∧ reg x.machine .rbx=word o.values 3 ∧
    word (argsOf (Machine.ThreadContext.capture x.machine)) 53=word o.values 53 ∧
    (argsOf (Machine.ThreadContext.capture x.machine))[22]=o.values[22] ∧
    x.machine.RIP=Cut.tokenizerFreed.pc ∧ x.machine.external=o.store := by
  have at_ := (runningAt ag run).2
  have live : ∀ i ∈ ([3,4,22,53] : List Nat), (i,i)∈entryMap (Img.Fn.main.live 29) := by decide +kernel
  have val (i : Nat) (hi : i<Reg.count) (member : i∈([3,4,22,53] : List Nat)) :
      (argsOf (Machine.ThreadContext.capture x.machine))[i]=o.values[i] := by
    rw [argsOf_get,Reg.ofContext_capture]
    exact (at_.at_knows i i (live i member)).2.symm
  have get (i : Nat) (hi : i<Reg.count) (member : i∈([3,4,22,53] : List Nat)) :
      word (argsOf (Machine.ThreadContext.capture x.machine)) i hi=word o.values i hi :=
    congrArg (Value.get 64) (val i hi member)
  refine ⟨(argsOf_get64 _ 4 (by decide)).symm.trans (get 4 (by decide) (by decide)),
    (argsOf_get64 _ 3 (by decide)).symm.trans (get 3 (by decide) (by decide)),
    get 53 (by decide) (by decide),val 22 (by decide) (by decide),?_,(runningAt ag run).1.symm⟩
  obtain ⟨e,entry,pc⟩ := at_.rip
  have mainEntry : Img.image.entry "main"=some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
  cases Option.some.inj (mainEntry.symm.trans entry)
  exact pc

private theorem mainRange {base ck : BitVec 64} : (base,976) ∈ objKeep base ck :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem wordKept {l base m₀ m H} (fr : FreeFrame l base m₀ m H) {off bits : Nat}
    (fits : off+bits/8≤976) :
    memLoad m (base+BitVec.ofNat 64 off) bits = memLoad m₀ (base+BitVec.ofNat 64 off) bits :=
  Musl.Stdio.FileHeap.fieldKept fr.kept mainRange fits

/-- After all 32,003 frees, the transformer's field words still name the
allocations retained by the last free. The mapped checkpoint remains readable. -/
theorem survivors {l s z base I J} (fr : FreeFrame l base s.external z.external J)
    (res : Resources l s base) (old : Transformer l I s base)
    (sp : reg z .rsp=base) (bx : reg z .rbx=base+80)
    (fs : word (argsOf (Machine.ThreadContext.capture z)) 53=0x418078)
    (df : (argsOf (Machine.ThreadContext.capture z))[22].get 1=0)
    (file : Musl.Stdio.DescriptorIs z.external 3 (.file l.ports.model)) :
    TokenizerFreedSlot l J z := by
  have load (k bits : Nat) (fits : 80+k+bits/8≤976) :
      memLoad z.external (base+80+BitVec.ofNat 64 k) bits=memLoad s.external (base+80+BitVec.ofNat 64 k) bits := by
    rw [show base+80+BitVec.ofNat 64 k=base+BitVec.ofNat 64 (80+k) by rw [BitVec.ofNat_add]; bv_omega]
    exact wordKept fr fits
  have field (i : Nat) (hi : i<26) :
      transformerField z.external (base+80) i=transformerField s.external (base+80) i := by
    apply load
    split <;> (try split) <;> (try split) <;> omega
  unfold TokenizerFreedSlot BeforeTransformer
  rw [sp]
  refine ⟨⟨fs,fr.here.errno,df,res.aligned,fr.here.window,res.foreignStack,res.stackBase⟩,
    bx,?_,?_,?_,(load 264 32 (by decide)).trans old.fd,file,(load 280 64 (by decide)).trans old.length,?_⟩
  · intro i hi; rw [field i hi]; exact fr.owns i hi
  · intro i hi j hj
    dsimp only
    rw [field i hi,field j (by omega)]
    exact old.distinct i hi j hj
  · rw [field 9 (by decide)]
    exact old.classifier
  · have pointer : modelBase z.external base = modelBase s.external base := load 272 64 (by decide)
    rw [pointer]
    let p := modelBase s.external base
    have kept : (p,mappingLength) ∈ objKeep base (ckptAt s.external base) :=
      List.mem_cons_of_mem _ (List.mem_cons_self ..)
    obtain ⟨align,limit,foreign,_,_⟩ := old.mapping
    exact ⟨align,limit,foreign,(fr.here.keepOff _ kept).1,fr.here.keepMapped _ kept⟩

private theorem physicalWord {l base s z H off value} (fr : FreeFrame l base s.external z.external H)
    (fit : off+8≤976) (old : Composition.Word s (base+BitVec.ofNat 64 off) 8 (BitVec.toNat (w:=64) value)) :
    Composition.Word z (base+BitVec.ofNat 64 off) 8 value.toNat := by
  have rd : Readable z.external base 976 := fr.here.keepMapped _ mainRange
  have addr := toNat_add_ofNat rd.1 (show off<976 by omega)
  have read : Readable z.external (base+BitVec.ofNat 64 off) 8 :=
    rd.sub (by rw [addr]; omega) (by rw [addr]; omega)
  exact wordOfLoad read (by decide) (old.bound (by decide)) ((wordKept fr (bits:=64) fit).trans (Epilogue.loadSaved old))

theorem saved {l ds finish J} (old : Saved l .freeTokenizer ds) (extends_ : ds <+: finish)
    (fr : FreeFrame l (reg (atPrefix l ds) .rsp+8) (atPrefix l ds).external (atPrefix l finish).external J)
    (pop : reg (atPrefix l finish) .rsp=reg (atPrefix l ds) .rsp+8) :
    Saved l .tokenizerFreed finish := by
  obtain ⟨entry,tail,split,main,_,sp,ret,words⟩ := old
  change reg (atPrefix l ds) .rsp+8=reg (atPrefix l entry) .rsp-968 at sp
  obtain ⟨turns,history⟩ := extends_
  refine ⟨entry,tail++turns,history.symm.trans ((congrArg (·++turns) split).trans (List.append_assoc ..)),
    main,trivial,?_,?_,?_⟩
  · change reg (atPrefix l finish) .rsp+0=_
    simpa using pop.trans sp
  · rw [←sp] at ret ⊢
    exact physicalWord fr (off:=968) (value:=0x405ef3#64) (by decide) ret
  · intro a member
    have initial := words a member
    rw [←sp] at initial ⊢
    apply physicalWord fr _ initial
    simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem shutdown {l base m₀ m H} (fr : FreeFrame l base m₀ m H)
    (exit : ExitReads m₀) (tid : memLoad m₀ 0x4180a8 32=BitVec.ofNat 32 l.tid.val) :
    ExitReads m ∧ memLoad m 0x4180a8 32=BitVec.ofNat 32 l.tid.val := by
  have cell {a : BitVec 64} {n : Nat} (hr : (a,n) ∈ staticKeep) :
      Readable m a n ∧ memLoad m a (8*n) = memLoad m₀ a (8*n) := by
    have member : (a,n)∈objKeep base (ckptAt m₀ base) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    have rd := fr.here.keepMapped _ member
    have word_ := Musl.Stdio.FileHeap.fieldKept (off:=0) (bits:=8*n) fr.kept member (by simp)
    exact ⟨rd.sub (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_right 1 n) _),
      by simpa only [Musl.Stdio.field,BitVec.add_zero] using word_⟩
  have f := cell (a:=0x416fa8) (n:=8) (by decide)
  have w := cell (a:=0x416fe0) (n:=8) (by decide)
  have lock := cell (a:=0x417328) (n:=4) (by decide)
  have word_ := cell (a:=0x4180a8) (n:=4) (by decide)
  exact ⟨⟨⟨f.1,f.2.trans exit.fini.2⟩,⟨w.1,w.2.trans exit.weak.2⟩,
    ⟨lock.1,lock.2.trans exit.lock.2⟩,word_.1,(cell (a:=0x417320) (n:=1) (by decide)).1⟩,word_.2.trans tid⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree

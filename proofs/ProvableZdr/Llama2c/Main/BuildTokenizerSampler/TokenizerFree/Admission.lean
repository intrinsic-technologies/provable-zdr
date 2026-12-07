import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreeReady
import ProvableZdr.Llama2c.Main.Cleanup.SamplerAdmission
import ProvableZdr.Llama2c.Main.Cleanup.SamplerPost

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng
open Llama2c.Calls Llama2c.BuildTokenizer Llama2c.BuildTokenizer.Machine Cleanup

set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

/-- The ranges retained by each free in the loop include the saved registers
and main's return word. The last free uses the outer stack pointer. -/
private theorem objectScratch {l H s base ck} (res : Resources l s base)
    (model : MappedModel l H s.external ck) (n len : Nat)
    (low : n ≤ 32712) (size : len + 968 ≤ n) :
    ∀ r ∈ objKeep base ck, NumDisjoint r (base+968-BitVec.ofNat 64 n,len) := by
  have edge := res.window.at_ low
  have floor := res.window.low
  have object := res.window.at_ (k:=600) (by decide)
  rw [show base+968-BitVec.ofNat 64 600=base+368 by bv_omega] at object
  have main := res.window.at_ (k:=968) (by decide)
  rw [show base+968-BitVec.ofNat 64 968=base by bv_omega] at main
  intro r member
  rcases List.mem_cons.mp member with rfl|rest
  · right; dsimp only; omega
  rcases List.mem_cons.mp rest with rfl|rest
  · obtain ⟨region,member,lo,hi⟩ := res.foreignStack
    have sub := HeapHere.within res.window (x:=(base+968-BitVec.ofNat 64 n,len))
      ⟨n,low,(by dsimp only; omega),rfl⟩
    exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
      ⟨Nat.le_trans lo sub.1,Nat.le_trans sub.2 hi⟩ (model.2.2.1 _ member)
  rcases List.mem_cons.mp rest with rfl|fixed
  · right; dsimp only; omega
  · left
    have := (staticKeepBounds fixed).2
    have := res.stackBase
    dsimp only; omega

/-- Use the complete native register file associated with this physical cut. -/
noncomputable def callAt (s : KernelState) : Call := ⟨argsOf (Machine.ThreadContext.capture s),s.external⟩

theorem callAt_rsp (s : KernelState) : (callAt s).rsp = reg s .rsp := by
  unfold callAt Call.rsp word
  rw [argsOf_get]
  rfl

private theorem entryOfFrame {l H s base t idx} {c : Call}
    (baseEq : c.rsp+8=base) (mem : c.mem=s.external) (obj : word c.args 7=base+368)
    (fs : word c.args 53=0x418078) (df : c.args[22].get 1=0)
    (res : Resources l s base) (tr : Transformer l H s base) (tok : Tokenizer H s base t idx)
    (inv : HeapInv (heapEnv l) s.external H) (sys : HeapSys s.external)
    (shutdown : CallLegs.ExitReads s.external) (current : s.external.current=some l.tid)
    (ret : Composition.Word s c.rsp 8 0x4012a5) : FreeEntry l c H t idx := by
  have init := Llama2c.Calls.initOfAlloc inv tok.records.scores
  have mapped := heapHereWithMapping (res.heapHere inv sys shutdown init) tr.mapping
  have errno : Outside (base+968) 32712 56 (errnoAddr 0x418078) 4 :=
    ⟨by decide,.inl (Nat.le_trans (by decide : (errnoAddr (0x418078 : BitVec 64)).toNat+4 ≤ 0x419000) res.stackBase)⟩
  have here : HeapHere (heapEnv l) H 0x418078 (objKeep base (ckptAt s.external base))
      s.external (base+968) 32712 56 := by
    unfold objKeep
    rw [show base+368=base+968-BitVec.ofNat 64 600 by bv_omega]
    exact keepWindow mapped (by decide) (by decide) (by decide) errno
  have bank : HeapHere (heapEnv l) H 0x418078 (Machine.freeKeep base (ckptAt s.external base))
      s.external (base+968) 32712 56 := by
    unfold Machine.freeKeep
    rw [show base-24=base+968-BitVec.ofNat 64 992 by bv_omega]
    exact keepWindow here (by decide) (by decide) (by decide) errno
  have tls : (0x418060,0x150) ∈ (heapEnv l).foreign :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have st : Statics l base := ⟨mainCodeForeign l,res.foreignStack,
    ⟨_,tls,by decide,by decide⟩,⟨_,tls,by decide,by decide⟩⟩
  have sp : base+968-BitVec.ofNat 64 976=c.rsp := by rw [←baseEq]; bv_omega
  have rd := res.window.readAt (k:=976) (n:=8) (by decide) (by decide)
  rw [sp] at rd
  have pc : c.ret = 0x4012a5 := by
    change memLoad c.mem c.rsp 64 = _
    rw [mem]
    have bound := res.destructorReturnBound
    rw [←baseEq,BitVec.add_sub_cancel] at bound
    exact loadOfWord rd (by decide) bound ret (by decide)
  constructor
  · constructor
    · rw [baseEq]; exact obj
    · exact fs
    · rw [baseEq]; exact res.aligned
    · rw [baseEq]; exact res.stackBase
    · rw [baseEq]; exact res.window.high
    · rw [baseEq]; exact st
    · rw [baseEq,mem]; exact tr.classifier
    · rw [baseEq,mem]; exact tok.separate
    · rw [baseEq,mem]; intro r hr
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right 1 r.2) _) (bank.keepMapped r hr).1
    · rw [baseEq,mem]
      intro r hr
      rcases List.mem_cons.mp hr with rfl|rest
      · right
        have floor := res.window.low
        have bankPos := res.window.at_ (k:=992) (by decide)
        rw [show base+968-BitVec.ofNat 64 992=base-24 by bv_omega] at bankPos
        have edge := res.window.at_ (k:=1008+freeScratch) (by decide)
        change (base+968-BitVec.ofNat 64 (1008+freeScratch)).toNat+(freeScratch+8)≤(base-24).toNat
        rw [bankPos,edge]; unfold freeScratch; omega
      · exact objectScratch res tr.mapping _ _ (by decide) (by decide) r rest
    · rw [baseEq,mem]
      exact objectScratch res tr.mapping _ _ (by decide) (by decide)
    · rw [pc]; decide
  · rw [baseEq,mem]; exact here
  · exact mem ▸ current
  · exact df
  · rw [baseEq,mem]; exact tok.vocab
  · rw [baseEq,mem,show base+368+8=base+376 by bv_omega]; exact tok.scores
  · rw [baseEq,mem,show base+368+16=base+384 by bv_omega]; exact tok.index
  · rw [baseEq,mem,show base+368+24=base+392 by bv_omega]; exact tok.count
  · exact mem ▸ tok.records
  · exact tok.indexOwned
  · rw [baseEq,mem]; exact tr.owns

private theorem objectArgument {l ds} (saved : Saved l .freeTokenizer ds) :
    reg (atPrefix l ds) .rdi = reg (atPrefix l ds) .rsp+8+368 := by
  obtain ⟨entered,_,_,_,arg,sp,_,_⟩ := saved
  change reg (atPrefix l ds) .rdi = (reg (atPrefix l entered) .rsp-968)+368 at arg
  change reg (atPrefix l ds) .rsp+8 = reg (atPrefix l entered) .rsp-968 at sp
  exact arg.trans (congrArg (fun b : BitVec 64 => b+368) sp.symm)

private theorem siteEntry {l ds H} (cut : CutState l .freeTokenizer ds H)
    (atFree : At l .freeTokenizer (atPrefix l ds)) :
    ∃ t sorted, FreeEntry l (callAt (atPrefix l ds)) H t sorted := by
  let s := atPrefix l ds
  let base := reg s .rsp+8
  have slot : FreeTokenizerSlot l H s := cut.extra
  obtain ⟨⟨res,tr,t,idx,tok⟩,ret⟩ := slot
  have arg : word (callAt s).args 7=reg s .rdi := argsOf_get64 _ 7 (by decide)
  have sp := callAt_rsp s
  have atRsp : Composition.Word s (callAt s).rsp 8 0x4012a5 := sp ▸ ret
  exact ⟨t,idx,entryOfFrame (l:=l) (s:=s) (base:=base) (c:=callAt s) (H:=H) (t:=t) (idx:=idx)
    (congrArg (fun x : BitVec 64 => x+8) sp) rfl (arg.trans (objectArgument cut.saved))
    res.fs res.df res tr tok cut.heap.inv (heapSysAtCut cut.kernel) cut.shutdown atFree.1.current atRsp⟩

theorem admission {l ds H} (cut : CutState l .freeTokenizer ds H)
    (atFree : At l .freeTokenizer (atPrefix l ds)) :
    ∃ t sorted, Free.Ready (freePlan l (callAt (atPrefix l ds)) H t sorted) := by
  obtain ⟨t,sorted,entry⟩ := siteEntry cut atFree
  exact ⟨t,sorted,entry.ready⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree

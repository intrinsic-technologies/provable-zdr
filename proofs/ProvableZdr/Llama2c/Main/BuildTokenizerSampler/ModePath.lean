import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ModeTest
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Inline

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main Mode
set_option maxRecDepth 18000

private theorem upper {m n sp mode} (h : Inputs m sp mode) (locals : Readable m sp 64)
    (fr : KeptBytes m n (stackWrites sp)) (d : Nat) (fits : d+8 ≤ 64) :
    Readable n (sp+BitVec.ofNat 64 d) 8 ∧ memLoad n (sp+BitVec.ofNat 64 d) 64 = memLoad m (sp+BitVec.ofNat 64 d) 64 := by
  have addr := toNat_add_ofNat locals.1 (by omega : d < 64)
  have read : Readable m (sp+BitVec.ofNat 64 d) 8 := by apply locals.sub <;> rw [addr] <;> omega
  refine ⟨fr.readable read,fr.load_disj h.injective read.1 ?_⟩
  intro cell member
  rcases List.mem_singleton.mp member with rfl
  refine ⟨h.retRead.1,Or.inr ?_⟩
  change (sp-8).toNat+8 ≤ (sp+BitVec.ofNat 64 d).toNat
  rw [addr,show (sp-8).toNat = sp.toNat-8 from rsp_sub_toNat h.low]
  have := h.low
  omega

/-- The last block consumes the same compared return values whose instruction
prefixes were checked, then pushes the linked chat return and its real arguments. -/
theorem modeWalk {v m outer} (layout : LegPlans.Layout .chat v m) :
    ∃ c k, k≤79 ∧ Walk k (LegPlans.Site.chat.start v m outer) (Inline.mode.entry c outer) ∧
      LegPlans.ChatArgs v m c ∧ c.ret=0x401293 := by
  obtain ⟨mode,h,locals,store,user,system,steps⟩ := layout
  let sp := word v 4
  obtain ⟨w,n,k,hk,modePath,rsp,saved,fr⟩ := modeComparisons v m h
  let stored := memStore n (sp+56) (word v 0)
  let pushed := memStore stored (sp-8) (0x401293 : BitVec 64)
  have written : KeptBytes m stored (chatWrites sp) := fr.trans (KeptBytes.store n (sp+56) (word v 0))
  have fr2 : KeptBytes m pushed (chatWrites sp) := written.extend (KeptBytes.store ..) (List.mem_cons_self)
    (Nat.le_refl _) (Nat.le_refl _) h.retRead.1
  have u := upper h locals fr 24 (by decide)
  have s := upper h locals fr 32 (by decide)
  have w56 := fr.writable store
  have retWrite := written.writable h.retWrite
  obtain ⟨a,move,bx,bp,sampler,usr,sys,limit,stack,callee⟩ : ∃ a, (block 25 (b25 Img.place_main) w n).blockStep Img.image =
      .next (chatEntry a pushed) ∧ word a 7 = word v 3 ∧ word a 6 = word v 5 ∧ word a 2 = sp+48 ∧
      word a 1 = 0 ∧ word a 8 = 0 ∧ word a 9 = 512 ∧ word a 4 = sp-8 ∧ Saved v a (word v 0) := by
    have rawSp : Value.get 64 w[4] = sp := rsp
    have raw13 : Value.get 64 w[13] = word v 0 := saved.r13
    have loadS : Readable n (sp+32) 8 := s.1
    have loadU : Readable n (sp+24) 8 := u.1
    have valS : memLoad n (sp+32) 64 = 0 := s.2.trans system
    have valU : memLoad n (sp+24) 64 = 0 := u.2.trans user
    have save : Writable Img.image.code n (sp+56) 8 := w56
    have push : Writable Img.image.code (memStore n (sp+56) (word v 0)) (sp-8) 8 := retWrite
    unfold block
    rw [Thread.blockStep_enter lookup,b25_eval]
    dsimp only
    rw [rawSp,raw13,ite_eq_left loadS,ite_eq_left loadU,ite_eq_left save,ite_eq_left push,
      valU,valS,(by decide +kernel : Img.place_main.pc code 115=0x401293),Thread.transfer_call_fn,Thread.enterFn_of_func ChatLoop.ForwardSite.lookup,Thread.enter_of_func ChatLoop.ForwardSite.lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    refine ⟨saved.bx,saved.bp,rfl,rfl,rfl,?_,rfl,⟨saved.bx,saved.bp,saved.r12,saved.r13,saved.r14,saved.r15,saved.ctrl⟩⟩
    change ((word w 12).setWidth 32).setWidth 64 = _
    rw [saved.r12,steps]; rfl
  have next := Walk.mainBlock (partBodies Mode.Test.chat).2.2 (modeBlocksLocal Img.place_main Img.code).2.2.2.2 move (show (counts 25).length=8 from rfl) (by decide)
  have path := (modePath.trans next).append outer
  have budget : k+8≤79 := by omega
  have native : StepsLe Img.image 79 (LegPlans.Site.chat.start v m outer) (Inline.mode.entry ⟨a,pushed⟩ outer) :=
    ⟨k+8,budget,path.steps⟩
  have df := Basic.Direction.steps Basic.Direction.frozen Main.lookup (b:=21) rfl native
  have pcWord : memLoad pushed (word a 4) 64 = 0x401293 := by
    rw [stack]
    exact memLoad_memStore_kernel Img.image.code stored _ (by decide) (by decide) _ retWrite
  refine ⟨⟨a,pushed⟩,k+8,budget,path,⟨bx,bp,sampler,usr,sys,limit,stack,(by change Readable pushed (word a 4) 8; rw [stack]; exact fr2.readable h.retRead),?_,fr2,callee,df⟩,pcWord⟩
  have read := (KeptBytes.store n (sp+56) (word v 0)).readable (upper h locals fr 56 (by decide)).1
  have sep : NumDisjoint (sp+56,8) (sp-8,8) := by
    apply Or.inr
    change (sp-8).toNat+8 ≤ (sp+56).toNat
    rw [show (sp-8).toNat = sp.toNat-8 from rsp_sub_toNat h.low,
      show (sp+56).toNat = sp.toNat+56 from toNat_add_ofNat locals.1 (by decide : 56 < 64)]
    have := h.low
    omega
  exact (memLoad_memStore_apart_kernel stored (0x401293 : BitVec 64) read.1
    ((h.injective.of_space written.space).apart read.1 retWrite.1 sep)).trans
    (memLoad_memStore_kernel Img.image.code n (sp+56) (by decide) (by decide) _ w56)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler

import ProvableZdr.Mallocng.Calloc.Zero
import ProvableZdr.Mallocng.Calloc.Pages

namespace ProvableZdr.Mallocng.Calloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.StackWords

set_option maxRecDepth 8192

theorem reuse_or_clear {c m₀ m p n v} (a : Area c m₀ p n) (f : ClearFrame c m₀ m p n) (b : Back c p v)
    (size : (word v 12).toNat=n) :
    ∃ o, ExecWithin image (2+clearBudget) (blk 12 Fn.calloc.b12 v m []) o ∧ ClearPost c m₀ p n o := by
  have branches : (∃ w, (blk 12 Fn.calloc.b12 v m []).blockStep image = .next (blk 5 Fn.calloc.b5 w m []) ∧
      Back c p w ∧ (word w 12).toNat=n) ∨
      (∃ w, (blk 12 Fn.calloc.b12 v m []).blockStep image = .next (blk 13 Fn.calloc.b13 w m []) ∧ Back c p w) := by
    rw [Thread.blockStep_enter lookup,Fn.calloc.b12_eval]; split
    · left; refine ⟨?_,?go,?_⟩
      case go => calloc_jump
      exact ⟨⟨b.ptr,b.sp,b.ctrl,b.df⟩,size⟩
    · right; refine ⟨?_,?go,?_⟩
      case go => calloc_jump
      exact ⟨b.ptr,b.sp,b.ctrl,b.df⟩
  rcases branches with ⟨w,test,live,sz⟩ | ⟨w,test,live⟩
  · obtain ⟨o,ex,post⟩ := clear_run a f live sz
    exact ⟨o,(StepsLe.blockAt lookup test (n:=2) (by decide)).exec ex,post⟩
  · have jump : ∃ x, (blk 13 Fn.calloc.b13 w m []).blockStep image = .next (blk 10 Fn.calloc.b10 x m []) ∧ Back c p x := by
      rw [Thread.blockStep_enter lookup,Fn.calloc.b13_eval]; refine ⟨?_,?go,?_⟩
      case go => calloc_jump
      exact ⟨live.ptr,live.sp,live.ctrl,live.df⟩
    obtain ⟨x,go,r⟩ := jump
    obtain ⟨o,ex,returns,ax,mem,flag⟩ := footer_back (a.foot f) a.ret r.sp r.ctrl
    exact ⟨o,(((StepsLe.blockAt lookup test (n:=2) (by decide)).trans (StepsLe.blockAt lookup go (n:=1) (by decide))).exec ex).mono
      (by decide),returns,ax.trans r.ptr,mem ▸ f,flag ▸ r.df⟩

def afterBudget := 3+3+213+(2+clearBudget)

theorem after_malloc {c u o rs Rule} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (site : MallocSite c u) (fits : count c.call < 2^64) (reply : (mallocSpec Rule).post (inner c u) o rs) :
    o.tag = some ⟨64,mallocPC⟩ ∧ ∃ final, ExecWithin image afterBudget (blk 3 Fn.calloc.b3 o.values o.store []) final ∧
      (callocSpec Rule).post c final rs := by
  obtain ⟨tr,J,post,users,res⟩ := reply
  have ret : (inner c u).call.ret = mallocPC := by
    change memLoad (pushed c.call mallocPC) (word u 4) 64 = _; rw [site.sp,pushed_return hp]
  refine ⟨post.returns.1.trans (by rw [ret]),?_⟩
  let p := word o.values 0
  have sz : (word o.values 12).toNat = count c.call := by rw [post.returns.2.2.2.2.1]; exact (congrArg BitVec.toNat site.r12).trans site.size
  have ctrl := (controls_saved post.returns.2.2).trans site.ctrl
  have sp : word o.values 4=c.call.rsp-24 := by rw [post.returns.2.1]; change word u 4+8=c.call.rsp-24; rw [site.sp]; change c.call.rsp-32+8=c.call.rsp-24; bv_omega
  change (p=0 ∧ J.allocs=c.H.allocs) ∨ NewAlloc c.E o.store c.H J p (word u 7).toNat at res
  rw [site.size] at res
  have step : ∃ w, (blk 3 Fn.calloc.b3 o.values o.store []).blockStep image = .next
      (if p=0 then blk 9 Fn.calloc.b9 w o.store [] else blk 4 Fn.calloc.b4 w o.store []) ∧
      Back c.call p w ∧ (word w 12).toNat=count c.call := by
    rw [Thread.blockStep_enter lookup,Fn.calloc.b3_eval,Refine.testFlags_ZF,BitVec.and_self]
    change ∃ w, Thread.transfer image _ _ _ (if (p == 0)=true then _ else _) = _ ∧ _
    by_cases z : p=0
    · simp only [z,beq_self_eq_true,↓reduceIte]
      refine ⟨?_,?go,?_⟩
      case go => calloc_jump
      exact ⟨⟨z,sp,ctrl,post.df⟩,sz⟩
    · simp only [z,beq_eq_false_iff_ne.mpr z,Bool.false_eq_true,↓reduceIte]
      refine ⟨?_,?go,?_⟩
      case go => calloc_jump
      exact ⟨⟨rfl,sp,ctrl,post.df⟩,sz⟩
  obtain ⟨w,cmp,b,size⟩ := step
  by_cases z : p=0
  · rw [ite_eq_left z] at cmp
    obtain ⟨x,go,bx,top,ctl,flag⟩ := clear_rax w o.store
    obtain ⟨end_,ex,back,ax,mem,dir⟩ := footer_back (returned_footer hp post) hp.ret (top.trans b.sp) (ctl.trans b.ctrl)
    exact ⟨end_,(((StepsLe.blockAt lookup cmp (n:=3) (by decide)).trans (StepsLe.blockAt lookup go (n:=1) (by decide))).exec ex).mono
      (by decide),malloc_post hp site fits tr post users res (W:=[]) (mem ▸ KeptBytes.refl _ []) (by simp)
        back ((ax.trans bx).trans z.symm) (by rw [dir,flag]; exact b.df)⟩
  · rw [ite_eq_right z] at cmp
    have fresh := res.resolve_left (fun h => z h.1)
    have a := area_of_malloc hp post fresh
    obtain ⟨x,replace_,b',s'⟩ := replaced_step post.inv b
    obtain ⟨y,helper,live,s''⟩ := zero_call hp post fresh b'
    have frm := a.pushed (KeptBytes.refl _ _) zeroPC
    obtain ⟨end_,ex,back,ax,frame,df⟩ := reuse_or_clear a frm live (((congrArg BitVec.toNat s'').trans (congrArg BitVec.toNat s')).trans size)
    exact ⟨end_,((((StepsLe.blockAt lookup cmp (n:=3) (by decide)).trans (StepsLe.blockAt lookup replace_ (n:=3) (by decide))).trans helper).exec ex),
      malloc_post hp site fits tr post users res frame (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl rfl
        · obtain rfl := List.mem_singleton.mp hw; exact .inr ⟨z,Nat.le_refl _,Nat.le_refl _⟩) back ax df⟩

end ProvableZdr.Mallocng.Calloc

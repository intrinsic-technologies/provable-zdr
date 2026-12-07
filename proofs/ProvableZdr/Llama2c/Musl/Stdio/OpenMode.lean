import ProvableZdr.Llama2c.Musl.Stdio.FmodeReturn
import ProvableZdr.Llama2c.Musl.Stdio.ModeSubframe
import ProvableZdr.Llama2c.Musl.Stdio.OpenDispatch

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev OuterSlot := Fin 15
abbrev Room (c : Call) := ModeSearch.Layout 14 c (mode c)
abbrev widen (l : List (Slot × Ptr)) : List (OuterSlot × Ptr) :=
  l.map (fun x => (ModeSearch.deeper 0 (by decide : 0+10≤14) x.1,x.2))
private theorem promote (c : Call) (l : List (Slot × Ptr)) :
    save c l c.mem=save c (widen l) c.mem :=
  ModeSearch.savedShift c c 0 (by decide : 0+10≤14) (by change c.rsp=c.rsp-0; bv_omega) l c.mem

abbrev flagsSpills (c : Call) : List (Fmode.Slot × Ptr) :=
  ((([(1,word c.args 7),(2,mode c)]++Fmode.stores .plus)++Fmode.stores .exclusive)++Fmode.stores .cloexec)
abbrev requestSpills (c : Call) : List (OuterSlot × Ptr) := widen (callSpills c false) ++
  (flagsSpills c).map (fun x => (ModeSearch.deeper 6 (by decide : 6+8≤14) x.1,x.2))
abbrev requestMem (c : Call) := save c (requestSpills c) c.mem

noncomputable abbrev fopenBlock (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData := ⟨"fopen",i,0,⟨v,body place_fopen,m⟩,s⟩

theorem flags {c} (h : Room c) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "fopen" c.args c.mem s=some t ∧
      StepsLe image 303 t (fopenBlock 3 Fn.fopen.b3 w (requestMem c) s) ∧
      word w 0=0 ∧ word w 4=slot c (5 : Slot) ∧ word w 3=mode c ∧ word w 5=word c.args 7 ∧
      word w 12=2 ∧ word w 14=word c.args 14 ∧ word w 15=word c.args 15 ∧ savedControls w=savedControls c.args := by
  obtain ⟨t,v,g,ent,callee,path,r⟩ := calls (h.shrink (by decide : 10≤14)) false s
  let inner : Call := ⟨v,callMem c false⟩
  have sp : inner.rsp=c.rsp-48 := r.stack
  have link : callMem c false=save c (widen (callSpills c false)) c.mem := promote c _
  have pc : inner.ret=calledPC false := by
    change memLoad (save c (callSpills c false) c.mem) (word v 4) 64=_
    rw [r.stack,callSpills,save_append]
    apply memLoad_memStore_kernel code _ _ (by decide) (by decide)
    exact (save_kept c (searched c false) c.mem).writable ((h.shrink (by decide : 10≤14)).room.write 6 (by decide))
  have geom : Fmode.Layout inner := by
    change ModeSearch.Layout 8 ⟨v,callMem c false⟩ (word v 7)
    rw [r.di,link]
    exact h.child _ v 6 (by decide) r.stack
  have rd : Readable inner.mem inner.rsp 8 := by
    have slot0 := geom.room.read 0
    simpa [slot] using slot0
  have pre : Fmode.spec.pre inner inner.args inner.mem := ⟨⟨rfl,rfl⟩,geom,rd,pc ▸ (by decide : (calledPC false).toNat<Memory.userLimit)⟩
  obtain ⟨o,post,start,n,u,entry,le,walk,done_⟩ := Fmode.within.under pre (calledFrame false::s)
  obtain ⟨ret,ax,mem⟩ := post
  have same : g=start := Option.some.inj (callee.symm.trans entry)
  subst start
  have acc : Frame.accepts (some ⟨64,calledPC false⟩) o.tag=true := by rw [ret.1,pc]; decide
  have here : Thread.enter image (name false) 3 o.values o.store s=some (fopenBlock 3 Fn.fopen.b3 o.values o.store s) := by
    change Thread.enter image (name false) 3 _ _ _=_
    rw [Thread.enter_of_func (lookup false)]; rfl
  have next : u.step image=.next (fopenBlock 3 Fn.fopen.b3 o.values o.store s) := by
    rw [done_,Thread.ret_call_of_accepts acc,here]; rfl
  have k : StepsLe image 239 g (fopenBlock 3 Fn.fopen.b3 o.values o.store s) :=
    ⟨n+1,by change n≤238 at le; omega,walk.trans (.succ next (.zero _))⟩
  have memory : o.store=requestMem c := by
    rw [mem,requestMem,requestSpills,save_append,← link]
    change save inner (Fmode.afterSearch inner .cloexec) inner.mem=_
    have exactSlots : Fmode.afterSearch inner .cloexec=flagsSpills c := by
      change ((([(1,word v 5),(2,word v 3)]++_)++_)++_)=_
      rw [r.bp,r.bx]; rfl
    rw [exactSlots]; exact ModeSearch.savedShift c inner 6 (by decide) sp _ _
  rw [memory] at k
  have saved := ret.2.2
  refine ⟨t,_,ent,path.trans k,ax,?_,saved.1.trans r.bx,saved.2.1.trans r.bp,saved.2.2.1.trans r.r12,
    saved.2.2.2.2.1.trans r.r14,saved.2.2.2.2.2.1.trans r.r15,saved.2.2.2.2.2.2.trans r.ctrl⟩
  rw [ret.2.1,sp]; unfold slot; dsimp; bv_omega

end ProvableZdr.Llama2c.Musl.Stdio.OpenEntry

import ProvableZdr.Llama2c.ChatLoop.Public.UserRead

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Loop Musl.Stdio Mallocng

/-- Geometry of the initial system read and the first user-guide printf in
    the memory where that system line was terminated. -/
def SystemReadAt {K : Knows} {α : Type} (a : Activation) (tokens : BitVec 64) (d : PromptCalls a.session)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (H : HeapState) (acc : List α) (v : Regs) (m : KernelData) (r : Call) : Prop :=
  Prompt.Room m (word v 4) ∧ StackApart m a.files [(Prompt.base (word v 4),3648)] ∧
  ∃ f : Fgets.Prompt, f.caller=r ∧ Guide.Gateway f a.session.systemLine a.session H a.files (.system 0) (.user 0) ∧
    ∀ o rs, (Fgets.promptSpec a.session.systemLine).post f o rs →
      history.holds rs ∧ outputUsed a.session o.store≤outputUsed a.session r.mem ∧
      ∀ w, let n := Guide.LineCall.finished .system o.values o.store (Fgets.dest r) a.session.systemLine
        CString n (word w 4+144) a.session.systemLine → word w 3=word w 4+144 → CallerRegs a w →
        w[22].get 1=0 → InputWindow a.session H a.files (.user 0) n →
        outputUsed a.session n≤outputUsed a.session a.caller.mem+32 → CallsTaskEntry n a.tid →
        GuidePrintAt (K:=K) a d obs Q (acc++callsObserved obs rs) .first w n H (.user 0)
          (FirstReadAt (K:=K) a tokens d obs Q H (outputUsed a.session a.caller.mem+38))

def FirstLayout {K : Knows} {α : Type} (a : Activation) (d : PromptCalls a.session)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop) (base : List α) : Prop :=
  ∀ o H' rs v, Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep a.tid o H' rs v replyRule →
    let m := Alloc.bufferSaved a.caller o
    InputWindow a.session H' a.files (.system 0) m ∧ outputUsed a.session m≤outputUsed a.session a.caller.mem ∧
    GuidePrintAt (K:=K) a d obs Q (base++callsObserved obs rs) .system v m H' (.system 0)
      (SystemReadAt (K:=K) a (word o.values 0) d obs Q H')

private theorem allocationRegs {a : Activation} {o H' rs v}
    (arrived : Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep a.tid o H' rs v replyRule) :
    CallerRegs a v ∧ word v 12=word a.caller.args 1 := by
  obtain ⟨_,sp,_,cli,sam,_,_,ctrl⟩ := arrived.kept
  obtain ⟨_,rsp,_,_,user,sampler,_,_,controls⟩ := arrived.heap.returns
  have stack : word o.values 4=Alloc.sp a.caller := by
    apply rsp.trans; change Alloc.bottom a.caller+1024+8=Alloc.sp a.caller; unfold Alloc.sp; bv_omega
  exact ⟨⟨(congrArg (Value.get 64) sp).trans stack,(congrArg (Value.get 64) sam).trans sampler,ctrl.trans controls⟩,
    (congrArg (Value.get 64) cli).trans user⟩

private theorem allocationTask {a : Activation} {o H' rs v}
    (entry : CallsTaskEntry a.caller.mem a.tid)
    (arrived : Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep a.tid o H' rs v replyRule) :
    CallsTaskEntry (Alloc.bufferSaved a.caller o) a.tid := by
  obtain ⟨_,eq⟩ := (Alloc.frame a.caller).eq
  have before : CallsTaskEntry (Alloc.stored a.caller) a.tid := entry.of_tasks (by rw [eq]) (by rw [eq])
  have after_ : CallsTaskEntry o.store a.tid :=
    ⟨arrived.heap.frame.current.trans before.current,arrived.heap.frame.taskAlone before.alone⟩
  obtain ⟨_,stored⟩ := (KeptBytes.store o.store (Alloc.sp a.caller+8) (word o.values 0)).eq
  exact after_.of_tasks (by unfold Alloc.bufferSaved; rw [stored]) (by unfold Alloc.bufferSaved; rw [stored])

/-- At either malloc outcome run both initial guide/line pairs, the first
    encode and the assistant printf to block 11. The allowance starts at
    chat's caller and covers the three actual guides, including short writes. -/
theorem FirstLayout.count {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base : List α}
    {a d} (admits : FirstLayout (K:=K) a d obs Q base) (task : CallsTaskEntry a.caller.mem a.tid)
    (cli : word a.caller.args 1=0) (fit : a.session.systemLine.length≤510) {o H' rs v}
    (arrived : Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep a.tid o H' rs v replyRule)
    (st : Frames) (b : Nat)
    (next : CountNext L a (word o.values 0) obs Q base false 0 (outputUsed a.session a.caller.mem+guideBytes 0 true) st b) :
    CallsSegment L a.tid obs Q (d.firstCost+b) (base++callsObserved obs rs) (Alloc.guide v (Alloc.bufferSaved a.caller o) st) := by
  obtain ⟨win,allocFee,guide⟩ := admits o H' rs v arrived
  obtain ⟨reg,argv⟩ := allocationRegs arrived
  have allocated : Logged obs base (base++callsObserved obs rs) := ⟨rs,arrived.calls,rfl⟩
  let userCost := d.guideCost .first+(d.userCost+b)
  have limit : CountNext L a (word o.values 0) obs Q base false 0 ((outputUsed a.session a.caller.mem+38)+11) st b := by
    rw [show guideBytes 0 true=49 from by decide +kernel] at next
    simpa only [Nat.add_assoc] using next
  have game := guide.run (L:=L) win (allocationTask task arrived) st
    (d.lineCost a.session.systemLine+5*(a.session.systemLine.length+1)+34+userCost)
    (fun x k io r readAt args saved _ user df log _ guideFee cur => by
      obtain ⟨room,whole,f,rfl,gateway,after_⟩ := readAt
      have zero := user.trans (argv.trans cli)
      have sysFee : outputUsed a.session f.caller.mem≤outputUsed a.session a.caller.mem+32 := by
        rw [show Guide.Site.system.bytes.length=32 from by decide +kernel] at guideFee; omega
      apply Guide.systemToUser (d.lineRead _ (.inl rfl)) args gateway room whole zero st cur
      intro out lines w
      dsimp only
      intro post system ptr sp sam ctrl flags trimFee input current
      obtain ⟨trace,readFee,first⟩ := after_ out lines post
      have r' := reg.afterRead saved
      have here : CallerRegs a w := ⟨sp.trans r'.stack,sam.trans r'.sampler,ctrl.trans r'.controls⟩
      have dir : w[22].get 1=0 := flags ▸ df ▸ arrived.df
      have fee : outputUsed _ _≤outputUsed a.session a.caller.mem+32 := Nat.le_trans trimFee (Nat.le_trans readFee sysFee)
      have ready := first w system ptr here dir input fee current
      apply ready.run input current st (d.userCost+b)
      intro w' k' lineIo call firstRead read keep bx _ flag userTrace _ firstFee task'
      have sysPtr : word w' 3=word w' 4+144 := bx.trans (ptr.trans (congrArg (·+144) keep.stack.symm))
      have cap : outputUsed a.session call.mem≤outputUsed a.session a.caller.mem+38 := by
        rw [show Guide.Site.first.bytes.length=6 from by decide +kernel] at firstFee; omega
      exact firstRead.count read (here.afterRead keep) sysPtr (flag ▸ dir) fit task'
        (((allocated.append log).append trace).append userTrace) cap st b limit)
  exact game.mono (m:=d.firstCost+b) (by unfold PromptCalls.firstCost userCost; omega)

end ProvableZdr.Llama2c.ChatLoop.Public

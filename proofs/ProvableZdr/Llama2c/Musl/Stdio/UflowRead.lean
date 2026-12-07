import ProvableZdr.Llama2c.Musl.Stdio.Uflow
import ProvableZdr.Llama2c.Musl.Stdio.ReadState

namespace ProvableZdr.Llama2c.Musl.Stdio.Uflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev readPC : Ptr := 0x40f23f

def frames (s : List (Frame KernelData)) : List (Frame KernelData) :=
  .call "__uflow" 3 (some ⟨64,readPC⟩) :: s

/-- The indirect read gets the address of the local byte at outer RSP−9.
Its return guard reuses the stack slot of the completed __toread call. -/
structure Reader (c : Call) (m : KernelData) (inner : Call) : Prop where
  file : word inner.args 7 = word c.args 7
  dest : word inner.args 6 = c.rsp-9
  count : word inner.args 2 = 1
  stack : inner.rsp = slot c 32
  bp : word inner.args 5 = word c.args 5
  r12 : word inner.args 12 = word c.args 12
  r13 : word inner.args 13 = word c.args 13
  r14 : word inner.args 14 = word c.args 14
  r15 : word inner.args 15 = word c.args 15
  control : savedControls inner.args = savedControls c.args
  memory : inner.mem = memStore m (slot c 32) readPC

theorem dispatch {c v m} (ready : AfterToread c v m) (room : Room c (word c.args 7))
    (live : word v 0 = 0) (ptr : field m (word c.args 7) 64 64 = link "__stdio_read")
    (s : List (Frame KernelData)) :
    ∃ inner t, Reader c m inner ∧ Thread.enterFn image "__stdio_read" inner.args inner.mem (frames s) = some t ∧
      StepsLe image 6 (block 1 Fn.__uflow.b1 v m s) t := by
  have br : ∃ w, (block 1 Fn.__uflow.b1 v m s).blockStep image = .next (block 2 Fn.__uflow.b2 w m s) ∧
      Saved c w ∧ word w 3 = word c.args 7 := by
    rw [Thread.blockStep_enter lookup___uflow,Fn.__uflow.b1_eval]
    unfold word at live
    simp only [live]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup___uflow,Fn.__uflow.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    obtain ⟨sp,bp,r12,r13,r14,r15,ctrl⟩ := ready.saved
    exact ⟨_,rfl,⟨sp,bp,r12,r13,r14,r15,ctrl⟩,ready.file⟩
  obtain ⟨w,br,keep,bx⟩ := br
  let k := memStore m (slot c 32) readPC
  have push := ready.frame.writable (room.write 32 (by decide) (by decide))
  have rd := ready.frame.readable (room.file.readAt 64 8 (by decide) (by decide))
  have call_ : ∃ args, (block 2 Fn.__uflow.b2 w m s).blockStep image =
      .ofOption (Thread.enterFn image "__stdio_read" args k (frames s)) ∧ Reader c m ⟨args,k⟩ := by
    have sp : Value.get 64 w[4] = c.rsp-24 := keep.rsp
    have addr : c.rsp-24-8 = slot c 32 := by unfold slot; bv_omega
    have dest : c.rsp-24+15 = c.rsp-9 := by bv_omega
    change Value.get 64 w[3] = word c.args 7 at bx
    change memLoad m (word c.args 7+64) 64 = link "__stdio_read" at ptr
    rw [Thread.blockStep_enter lookup___uflow,Fn.__uflow.b2_eval]
    dsimp only
    simp only [bx,sp,addr,dest,ptr,image_code]
    have low : (link "__stdio_read").toNat < Memory.userLimit := by decide +kernel
    erw [ite_eq_left ⟨⟨push,low⟩,rd⟩]
    have key : (dialect (σ := KernelData) code).key ⟨64,link "__stdio_read"⟩ =
        (place___uflow.sym "__stdio_read").toNat := rfl
    simp only [key,functionEdges,List.map_cons,List.map_nil,List.lookup,beq_self_eq_true,CFG.Edge.eval]
    rw [Thread.transfer_call_fn_of (hk := rfl)]
    have pc : place___uflow.pc Fn.__uflow.code 9 + 3 = readPC := rfl
    have last {n} (xs : Vector Value n) (x : Value) : (xs.push x)[Fin.last n] = x := Vector.getElem_push_eq
    simp only [pc,CFG.Cont.eval,Option.map_some,last]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[59]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[55]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[57]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · unfold Call.rsp word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[62]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[5]) = _
      simp (disch := decide) only [Vector.getElem_push_lt] <;> exact keep.bp
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[12]) = _
      simp (disch := decide) only [Vector.getElem_push_lt] <;> exact keep.r12
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[13]) = _
      simp (disch := decide) only [Vector.getElem_push_lt] <;> exact keep.r13
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[14]) = _
      simp (disch := decide) only [Vector.getElem_push_lt] <;> exact keep.r14
    · unfold word
      rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[15]) = _
      simp (disch := decide) only [Vector.getElem_push_lt] <;> exact keep.r15
    · apply Eq.trans _ keep.control
      apply savedControls_of_eq
      · rw [Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 65)[53]) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
      · rw [Values.getElem_select]
        change Prelude.Execution.CallingConvention.mxcsrControlBits (Value.get 32 ((_ : Vector Value 65)[39])) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
  obtain ⟨args,call_,child⟩ := call_
  obtain ⟨t,entry⟩ : ∃ t, Thread.enterFn image "__stdio_read" args k (frames s) = some t := by
    rw [Thread.enterFn_of_func (ReadRequest.syscallSite true).func]; exact ⟨_,rfl⟩
  rw [entry] at call_
  exact ⟨_,t,child,entry,(StepsLe.blockAt lookup___uflow br (by decide : max 1 (Fn.__uflow.counts 1).length ≤ 2)).trans
    (StepsLe.blockAt lookup___uflow call_ (by decide : max 1 (Fn.__uflow.counts 2).length ≤ 4))⟩

end ProvableZdr.Llama2c.Musl.Stdio.Uflow

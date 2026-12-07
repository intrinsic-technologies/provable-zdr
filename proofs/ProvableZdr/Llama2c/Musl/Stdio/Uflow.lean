import ProvableZdr.Llama2c.Img.Evals434
import ProvableZdr.Llama2c.Img.Evals435
import ProvableZdr.Llama2c.Musl.Stdio.Toread

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img


namespace Musl.Stdio.Uflow

set_option maxRecDepth 8192 in
theorem lookup___uflow : image.func "__uflow" = some (Fn.__uflow.ir place___uflow) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__uflow.fn, place___uflow⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__uflow")) rfl

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData) (stack : List (Frame KernelData) := []) :
    Thread KernelData := ⟨"__uflow", b, 0, ⟨v, body place___uflow, m⟩, stack⟩

/-- Byte ranges addressed by the two nested frames. Offset zero is the caller's
return word, offsets 8 and 40 save RBX, and offset 32 receives the call's return PC. -/
def slot (c : Call) (depth : Nat) := c.rsp - BitVec.ofNat 64 depth
def depths : List Nat := [0, 8, 32, 40]

structure Room (c : Call) (p : Ptr) : Prop where
  file : FileAccess c.mem p
  read : ∀ d ∈ depths, Readable c.mem (slot c d) 8
  write : ∀ d ∈ depths, d ≠ 0 → Writable code c.mem (slot c d) 8
  separate : ∀ d ∈ depths, ∀ e ∈ depths, d ≠ e → Apart c.mem (slot c d) 8 (slot c e) 8
  fileApart : ∀ d ∈ depths, Apart c.mem (slot c d) 8 p 232

def writes (c : Call) (p : Ptr) : List Range :=
  [(slot c 8, 8), (slot c 32, 8), (slot c 40, 8), (p, 232)]

/-- A readable stream with its sticky EOF flag set returns EOF through the
normal ABI. The footprint lists every stack and FILE byte the path may change. -/
def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Room c (word v 7) ∧
    field m (word v 7) 40 64 = field m (word v 7) 56 64 ∧
    (memLoad m (word v 7) 32).setWidth 8 &&& 4 = 0 ∧ memLoad m (word v 7) 32 &&& 16 ≠ 0
  post c o := c.Returns o ∧ word o.values 0 = 0xffffffff ∧
    KeptBytes c.mem o.store (writes c (word c.args 7))

structure Saved (c : Call) (v : Regs) : Prop where
  rsp : word v 4 = c.rsp - 24
  bp : word v 5 = word c.args 5
  r12 : word v 12 = word c.args 12
  r13 : word v 13 = word c.args 13
  r14 : word v 14 = word c.args 14
  r15 : word v 15 = word c.args 15
  control : savedControls v = savedControls c.args

theorem stickyReturn {c : Call} (v : Regs) (m : KernelData) (saved : Saved c v)
    (rc : word v 0 = 0xffffffff)
    (slotRead : Readable m (c.rsp - 8) 8) (retRead : Readable m c.rsp 8)
    (rbx : memLoad m (c.rsp - 8) 64 = word c.args 3) (target : memLoad m c.rsp 64 = c.ret)
    (low : c.ret.toNat < Memory.userLimit) :
    ∃ o, ExecWithin image 7 (block 1 Fn.__uflow.b1 v m) o ∧
      c.Returns o ∧ word o.values 0 = 0xffffffff ∧ o.store = m := by
  have branch : ∃ w, (block 1 Fn.__uflow.b1 v m).blockStep image = .next (block 6 Fn.__uflow.b6 w m) ∧
      Saved c w := by
    rw [Thread.blockStep_enter lookup___uflow, Fn.__uflow.b1_eval]
    unfold word at rc
    simp only [rc]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup___uflow, Fn.__uflow.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨saved.rsp, saved.bp, saved.r12, saved.r13, saved.r14, saved.r15, saved.control⟩⟩
  obtain ⟨w, branch, frame⟩ := branch
  have fail : ∃ u, (block 6 Fn.__uflow.b6 w m).blockStep image = .next (block 5 Fn.__uflow.b5 u m) ∧
      Saved c u ∧ word u 0 = 0xffffffff := by
    rw [Thread.blockStep_enter lookup___uflow, Fn.__uflow.b6_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup___uflow, Fn.__uflow.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨frame.rsp, frame.bp, frame.r12, frame.r13, frame.r14, frame.r15, frame.control⟩, rfl⟩
  obtain ⟨u, refuse, frame, rc⟩ := fail
  have finish : ∃ o, (block 5 Fn.__uflow.b5 u m).blockStep image = .done o ∧
      c.Returns o ∧ word o.values 0 = 0xffffffff ∧ o.store = m := by
    rw [Thread.blockStep_enter lookup___uflow, Fn.__uflow.b5_eval]
    have sp : Value.get 64 u[4] = c.rsp - 24 := frame.rsp
    have addr : c.rsp - 24 + 16 = c.rsp - 8 := by bv_omega
    have endSP : c.rsp - 24 + 32 = c.rsp + 8 := by bv_omega
    simp only [sp, addr, BitVec.sub_add_cancel, endSP, slotRead, retRead, rbx, target, low, and_self,
      ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, frame.bp, frame.r12, frame.r13, frame.r14, frame.r15, frame.control⟩, rc, rfl⟩
  obtain ⟨o, done_, post⟩ := finish
  exact ⟨o, ExecWithin.step lookup___uflow (N := 2) (by decide) (by decide) branch
    (ExecWithin.step lookup___uflow (N := 2) (by decide) (by decide) refuse
    (ExecWithin.doneAt lookup___uflow done_ (by decide : (Fn.__uflow.counts 5).length ≤ 3))), post⟩

def pushed (c : Call) :=
  memStore (memStore c.mem (slot c 8) (word c.args 3)) (slot c 32) (0x40f22b : Ptr)

/-- State at the test of the actual return value from the nested __toread call. -/
structure AfterToread (c : Call) (v : Regs) (m : KernelData) : Prop where
  saved : Saved c v
  file : word v 3 = word c.args 7
  result : word v 0 = Toread.eofResult (memLoad c.mem (word c.args 7) 32)
  frame : KeptBytes c.mem m (writes c (word c.args 7))
  returnWord : memLoad m c.rsp 64 = c.ret
  savedRbx : memLoad m (slot c 8) 64 = word c.args 3
  nested : ∃ inner o, inner.mem = pushed c ∧ inner.rsp = slot c 32 ∧
    word inner.args 7 = word c.args 7 ∧ Toread.Room inner (word c.args 7) ∧
    Toread.spec.post inner o ∧ o.store = m

theorem toTest (c : Call) (ret : c.Returnable) (room : Room c (word c.args 7))
    (empty : field c.mem (word c.args 7) 40 64 = field c.mem (word c.args 7) 56 64)
    (allowed : (memLoad c.mem (word c.args 7) 32).setWidth 8 &&& 4 = 0) (stack : List (Frame KernelData)) :
    ∃ t v m, Thread.enterFn image "__uflow" c.args c.mem stack = some t ∧
      StepsLe image 31 t (block 1 Fn.__uflow.b1 v m stack) ∧ AfterToread c v m := by
  let p := word c.args 7
  let m₁ := memStore c.mem (slot c 8) (word c.args 3)
  let pc : Ptr := 0x40f22b
  let m₂ := memStore m₁ (slot c 32) pc
  have ks : KeptBytes c.mem m₁ [(slot c 8, 8)] := KeptBytes.store _ _ _
  have kc : KeptBytes m₁ m₂ [(slot c 32, 8)] := KeptBytes.store _ _ _
  have k₂ := ks.trans kc
  have wa := room.write 8 (by decide) (by decide)
  have wb := ks.writable (room.write 32 (by decide) (by decide))
  have pcEq : place___uflow.pc Fn.__uflow.code 4 = pc := rfl
  have entry : Thread.enterFn image "__uflow" c.args c.mem stack = some (block 0 Fn.__uflow.b0 c.args c.mem stack) := by
    rw [Thread.enterFn_of_func lookup___uflow]; rfl
  have enter : ∃ v, (block 0 Fn.__uflow.b0 c.args c.mem stack).blockStep image =
      .ofOption (Thread.enterFn image "__toread" v m₂ (.call "__uflow" 1 (some ⟨64, pc⟩) :: stack)) ∧
      word v 3 = p ∧ word v 7 = p ∧ word v 4 = slot c 32 ∧ word v 5 = word c.args 5 ∧ word v 12 = word c.args 12 ∧
      word v 13 = word c.args 13 ∧ word v 14 = word c.args 14 ∧ word v 15 = word c.args 15 ∧
      savedControls v = savedControls c.args := by
    rw [Thread.blockStep_enter lookup___uflow, Fn.__uflow.b0_eval]
    dsimp only
    erw [ite_eq_left wa, ite_eq_left wb, pcEq]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨v, enter, bx, ptr, sp, bp, r12, r13, r14, r15, control⟩ := enter
  let inner : Call := ⟨v, m₂⟩
  have innerSp : inner.rsp = slot c 32 := sp
  have saveSp : inner.rsp - 8 = slot c 40 := by rw [innerSp]; unfold slot; bv_omega
  have pcLoad : inner.ret = pc := by
    change memLoad m₂ inner.rsp 64 = pc
    rw [innerSp]
    exact memLoad_memStore_kernel code m₁ _ (by decide) (by decide) _ wb
  have file : FileAccess m₂ p := ⟨k₂.readable room.file.read, k₂.writable room.file.write, by
    unfold Injective; rw [k₂.space]; exact room.file.injective⟩
  have room' : Toread.Room inner p := by
    refine ⟨file, ?_, ?_, ?_, ?_, ?_⟩
    · rw [saveSp]; exact k₂.readable (room.read 40 (by decide))
    · rw [saveSp]; exact k₂.writable (room.write 40 (by decide) (by decide))
    · rw [saveSp, innerSp]; exact Apart.of_space' k₂.space (room.separate 32 (by decide) 40 (by decide) (by decide))
    · rw [innerSp]; exact Apart.of_space' k₂.space (room.fileApart 32 (by decide))
    · rw [saveSp]; exact Apart.of_space' k₂.space (room.fileApart 40 (by decide))
  have same (i n : Nat) (bound : i + n/8 ≤ 232) (nz : 0 < n/8) :
      field m₂ p i n = field c.mem p i n := by
    apply k₂.load (room.file.readAt i (n/8) bound nz).1
    intro a ha
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact (room.file.apartFrame (room.fileApart 8 (by decide)) i (n/8) bound nz).symm
    · exact (room.file.apartFrame (room.fileApart 32 (by decide)) i (n/8) bound nz).symm
  have flags : memLoad m₂ p 32 = memLoad c.mem p 32 := by simpa [field] using same 0 32 (by decide) (by decide)
  have pre : Toread.spec.pre inner v m₂ := by
    refine ⟨⟨rfl, rfl⟩, ⟨?_, ?_⟩, ?_⟩
    · change Readable m₂ inner.rsp 8; rw [innerSp]; exact k₂.readable (room.read 32 (by decide))
    · rw [pcLoad]; decide
    · rw [ptr, same 40 64 (by decide) (by decide), same 56 64 (by decide) (by decide), flags]
      exact ⟨room', empty, allowed⟩
  obtain ⟨o, post, resume⟩ := StepsLe.call Toread.within lookup___uflow enter pre
  have ⟨returns, _, rc, frame⟩ := post
  have accept : Frame.accepts (some ⟨64, pc⟩) o.tag = true := by rw [returns.1, pcLoad]; rfl
  have resumed : Thread.enter image "__uflow" 1 o.values o.store stack = some (block 1 Fn.__uflow.b1 o.values o.store stack) := by
    simp [Thread.enter_of_func lookup___uflow, Fn.__uflow.ir]
  have toResume := resume _ accept resumed
  have kept : KeptBytes m₂ o.store [(slot c 40, 8), (p, 232)] := by
    change KeptBytes m₂ o.store [(inner.rsp - 8, 8), (word v 7, 232)] at frame
    rwa [saveSp, ptr] at frame
  have allKept : KeptBytes c.mem o.store (writes c p) := k₂.trans kept
  have reg : Saved c o.values := by
    obtain ⟨_, sp', _, bp', r12', r13', r14', r15', control'⟩ := returns
    exact ⟨by rw [sp', innerSp]; unfold slot; bv_omega, bp'.trans bp, r12'.trans r12,
      r13'.trans r13, r14'.trans r14, r15'.trans r15, control'.trans control⟩
  have zero : slot c 0 = c.rsp := by simp [slot]
  have retKept : memLoad o.store c.rsp 64 = c.ret := by
    apply allKept.load ret.1.1
    intro a ha
    simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simpa only [zero] using room.separate 0 (by decide) 8 (by decide) (by decide)
    · simpa only [zero] using room.separate 0 (by decide) 32 (by decide) (by decide)
    · simpa only [zero] using room.separate 0 (by decide) 40 (by decide) (by decide)
    · simpa only [zero] using room.fileApart 0 (by decide)
  have rbxKept : memLoad o.store (slot c 8) 64 = word c.args 3 := by
    have others := kc.trans kept
    rw [others.load (ks.readable (room.read 8 (by decide))).1 (by
      intro a ha
      simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact Apart.of_space' ks.space (room.separate 8 (by decide) 32 (by decide) (by decide))
      · exact Apart.of_space' ks.space (room.separate 8 (by decide) 40 (by decide) (by decide))
      · exact Apart.of_space' ks.space (room.fileApart 8 (by decide)))]
    exact memLoad_memStore_kernel code c.mem _ (by decide) (by decide) _ wa
  refine ⟨_,_,_,entry,toResume,reg,returns.2.2.1.trans bx,?_,allKept,retKept,rbxKept,inner,o,rfl,innerSp,ptr,room',post,rfl⟩
  change word o.values 0 = Toread.eofResult (memLoad m₂ (word v 7) 32) at rc
  rwa [ptr,flags] at rc

theorem sticky_within : SatisfiesWithin image "__uflow" spec (fun _ => 38) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, room, empty, allowed, eof⟩
  obtain ⟨t,v,m,entry,path,after⟩ := toTest c ret room empty allowed []
  have rc := after.result
  rw [Toread.eofBit,ite_eq_right eof] at rc
  obtain ⟨o,rest,abi,val,mem⟩ := stickyReturn v m after.saved rc (after.frame.readable (room.read 8 (by decide)))
    (after.frame.readable ret.1) after.savedRbx after.returnWord ret.2
  exact ⟨t,o,entry,path.exec rest,abi,val,mem ▸ after.frame⟩

/-- Calls on the release stdin satisfy the branch premises from StdioInv. -/
theorem stdin_pre {s owns files} (c : Call) (ret : c.Returnable) (room : Room c stdin)
    (ptr : word c.args 7 = stdin) (state : StdioInv s owns files .eof c.mem) :
    spec.pre c c.args c.mem := by
  refine ⟨⟨rfl, rfl⟩, ret, ?_⟩
  rw [ptr]
  have flags : memLoad c.mem stdin 32 &&& ~~~48 = 9 := by
    simpa [field, FileKind.baseFlags] using state.staticIn.flags
  refine ⟨room, state.staticIn.noPendingWrite (by decide) (by decide), ?_, ?_⟩
  · exact Toread.permitsRead _ flags
  · simpa [field] using state.eofFlag.mp rfl

end Musl.Stdio.Uflow
end ProvableZdr.Llama2c

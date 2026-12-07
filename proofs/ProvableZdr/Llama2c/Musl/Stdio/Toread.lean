import ProvableZdr.Llama2c.Img.Evals432
import ProvableZdr.Llama2c.Img.Evals433
import ProvableZdr.Llama2c.Musl.Stdio.Towrite
import ProvableZdr.Llama2c.Musl.Stdio.Inv

namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

namespace Musl.Stdio.Toread

set_option maxRecDepth 8192 in
private theorem lookup___toread : image.func "__toread" = some (Fn.__toread.ir place___toread) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__toread.fn, place___toread⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__toread")) rfl

private noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData) (v : Regs) (k : KernelData) :
    Thread KernelData := ⟨"__toread", b, 0, ⟨v, body place___toread, k⟩, []⟩

/-- The one saved word in this function and the caller's return word must be
physically apart from one another and from the stream. -/
structure Room (c : Call) (p : BitVec 64) : Prop where
  file : FileAccess c.mem p
  read : Readable c.mem (c.rsp - 8) 8
  write : Writable code c.mem (c.rsp - 8) 8
  retSlot : Apart c.mem c.rsp 8 (c.rsp - 8) 8
  retFile : Apart c.mem c.rsp 8 p 232
  slotFile : Apart c.mem (c.rsp - 8) 8 p 232

def push (c : Call) := memStore c.mem (c.rsp - 8) (word c.args 3)

def setMode (c : Call) (p : Ptr) : KernelData :=
  let old := memLoad c.mem (p + 136) 32
  memStore (push c) (p + 136) ((old - 1) ||| old)

def clearOutput (m : KernelData) (p : Ptr) :=
  memStore (memStore m (p + 56) (0 : BitVec 64)) (p + 32) (0 : BitVec 128)

def resetInput (m : KernelData) (p : Ptr) :=
  let last := memLoad m (p + 96) 64 + memLoad m (p + 88) 64
  memStore m (p + 8) (Towrite.writePair last last)

def eofResult (flags : BitVec 32) : BitVec 64 := (-(flags >>> 4 &&& 1)).setWidth 64

/-- Input streams have no pending output and permit reads. Both initial-buffer
setup and the subsequent sticky EOF case obey the same path through the ELF. -/
def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Room c (word v 7) ∧
    field m (word v 7) 40 64 = field m (word v 7) 56 64 ∧
    (memLoad m (word v 7) 32).setWidth 8 &&& 4 = 0
  post c o := c.Returns o ∧
    o.store = resetInput (clearOutput (setMode c (word c.args 7)) (word c.args 7)) (word c.args 7) ∧
    word o.values 0 = eofResult (memLoad c.mem (word c.args 7) 32) ∧
    KeptBytes c.mem o.store [(c.rsp - 8, 8), (word c.args 7, 232)]

private structure Saved (c : Call) (p : Ptr) (v : Regs) : Prop where
  file : word v 3 = p
  rsp : word v 4 = c.rsp - 8
  bp : v[5] = c.args[5]
  r12 : v[12] = c.args[12]
  r13 : v[13] = c.args[13]
  r14 : v[14] = c.args[14]
  r15 : v[15] = c.args[15]
  control : savedControls v = savedControls c.args

private theorem modeCalc (x : BitVec 32) : ((x.setWidth 64 - 1).setWidth 32 ||| x) = ((x - 1) ||| x) := by
  congr 1; bv_omega

theorem within : SatisfiesWithin image "__toread" spec (fun _ => 26) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, room, empty, allowed⟩
  change Call at c
  let p := word c.args 7
  let m₁ := push c
  let m₂ := setMode c p
  let m₃ := clearOutput m₂ p
  let m₄ := resetInput m₃ p
  have ks := KeptBytes.store c.mem (c.rsp-8) (word c.args 3)
  have space : Memory.space m₁ = Memory.space c.mem := ks.space
  have access : FileAccess m₁ p :=
    ⟨ks.readable room.file.read, ks.writable room.file.write, by
      unfold Injective; rw [space]; exact room.file.injective⟩
  let old := memLoad c.mem (p + 136) 32
  have kMode := KeptBytes.store m₁ (p + 136) ((old - 1) ||| old)
  have k₂ : KeptBytes m₁ m₂ [(p,232)] :=
    access.storeField (KeptBytes.refl _ _) 136 32 _ (by decide) (by decide)
  have k₃a := access.storeField k₂ 56 64 0 (by decide) (by decide)
  have k₃ : KeptBytes m₁ m₃ [(p,232)] := access.storeField k₃a 32 128 0 (by decide) (by decide)
  have k₄ : KeptBytes m₁ m₄ [(p,232)] := access.storeField k₃ 8 128 _ (by decide) (by decide)
  have kept : ∀ off n, 0 < n / 8 → off + n / 8 ≤ 136 →
      memLoad m₂ (p + BitVec.ofNat 64 off) n = memLoad c.mem (p + BitVec.ofNat 64 off) n := by
    intro off n nz bound
    have below := room.file.readAt off (n/8) (by omega) nz
    apply (ks.trans kMode).load below.1
    intro w hw
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (room.file.apartFrame room.slotFile off (n/8) (by omega) nz).symm
    · exact room.file.apartAt off (n/8) 136 4 (by omega) (by decide) nz (by decide) (Or.inl bound)
  have flag : memLoad m₂ p 32 = memLoad c.mem p 32 := by simpa using kept 0 32 (by decide) (by decide)
  have eqWin : memLoad m₂ (p + 40) 64 = memLoad m₂ (p + 56) 64 := by
    exact (kept 40 64 (by decide) (by decide)).trans (empty.trans (kept 56 64 (by decide) (by decide)).symm)
  have entry : Thread.enterFn image "__toread" c.args c.mem [] = some (block 0 Fn.__toread.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup___toread]; rfl
  have start : ∃ v, (block 0 Fn.__toread.b0 c.args c.mem).blockStep image = .next (block 2 Fn.__toread.b2 v m₂) ∧ Saved c p v := by
    have rm := room.file.readAt 136 4 (by decide) (by decide)
    have wm := access.writeAt 136 4 (by decide) (by decide)
    have r56 := k₂.readable (access.readAt 56 8 (by decide) (by decide))
    have r40 := k₂.readable (access.readAt 40 8 (by decide) (by decide))
    rw [Thread.blockStep_enter lookup___toread, Fn.__toread.b0_eval]
    dsimp only
    have pk : Value.get 64 c.args[7] = p := rfl
    have sp : Value.get 64 c.args[4] = c.rsp := rfl
    have m1eq : memStore c.mem (c.rsp - 8) (Value.get 64 c.args[3]) = m₁ := rfl
    have m2eq : memStore m₁ (p + 136) (((memLoad c.mem (p + 136) 32) - 1) ||| memLoad c.mem (p + 136) 32) = m₂ := rfl
    simp only [pk, sp, modeCalc, m1eq, m2eq, image_code, eqWin, cmpSpec_ZF, beq_self_eq_true]
    erw [ite_eq_left rm, ite_eq_left room.write, ite_eq_left wm, ite_eq_left r56, ite_eq_left r40]
    simp only [↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func lookup___toread, Fn.__toread.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨_, rfl, ?_⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v, s₀, hv⟩ := start
  have clear : ∃ w, (block 2 Fn.__toread.b2 v m₂).blockStep image = .next (block 3 Fn.__toread.b3 w m₃) ∧
      Saved c p w ∧ word w 0 = (memLoad c.mem p 32).setWidth 64 := by
    have rf : Readable m₂ p 4 := k₂.readable (by simpa using access.readAt 0 4 (by decide) (by decide))
    have w56 := k₂.writable (access.writeAt 56 8 (by decide) (by decide))
    have w32 := k₃a.writable (access.writeAt 32 16 (by decide) (by decide))
    rw [Thread.blockStep_enter lookup___toread, Fn.__toread.b2_eval]
    dsimp only
    have pk : Value.get 64 v[3] = p := hv.file
    have mask : (memLoad c.mem p 32).setWidth 8 &&& 4 = 0 := allowed
    simp only [pk, rf, flag, mask, ↓reduceIte, image_code]
    erw [ite_eq_left w56, ite_eq_left w32]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup___toread, Fn.__toread.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨_, rfl, ?_⟩
    exact ⟨⟨hv.file,hv.rsp,hv.bp,hv.r12,hv.r13,hv.r14,hv.r15,hv.control⟩, rfl⟩
  obtain ⟨w, s₂, hw, flags⟩ := clear
  have set : ∃ u, (block 3 Fn.__toread.b3 w m₃).blockStep image = .next (block 4 Fn.__toread.b4 u m₄) ∧
      Saved c p u ∧ word u 0 = eofResult (memLoad c.mem p 32) := by
    have r96 := k₃.readable (access.readAt 96 8 (by decide) (by decide))
    have r88 := k₃.readable (access.readAt 88 8 (by decide) (by decide))
    have w8 := k₃.writable (access.writeAt 8 16 (by decide) (by decide))
    rw [Thread.blockStep_enter lookup___toread, Fn.__toread.b3_eval]
    have pk : Value.get 64 w[3] = p := hw.file
    simp only [pk, image_code]
    erw [ite_eq_left r96, ite_eq_left r88, ite_eq_left w8]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup___toread, Fn.__toread.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨_, rfl, ?_⟩
    refine ⟨⟨hw.file,hw.rsp,hw.bp,hw.r12,hw.r13,hw.r14,hw.r15,hw.control⟩, ?_⟩
    change (-( (word w 0).setWidth 32 >>> 4 &&& 1)).setWidth 64 = _
    rw [flags]; simp [eofResult]
  obtain ⟨u, s₃, hu, result⟩ := set
  have saved : memLoad m₄ (c.rsp - 8) 64 = word c.args 3 := by
    rw [k₄.load (ks.readable room.read).1 (by
      intro r hr; rw [List.mem_singleton] at hr; subst r; exact Apart.of_space' ks.space room.slotFile)]
    exact memLoad_memStore_kernel code c.mem _ (by decide) (by decide) _ room.write
  have retMem : memLoad m₄ c.rsp 64 = c.ret := by
    apply (ks.trans k₄).load ret.1.1
    intro r hr
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact room.retSlot
    · exact room.retFile
  have rs := k₄.readable (ks.readable room.read)
  have rr := k₄.readable (ks.readable ret.1)
  have finish : ∃ o, (block 4 Fn.__toread.b4 u m₄).blockStep image = .done o ∧ spec.post c o := by
    rw [Thread.blockStep_enter lookup___toread, Fn.__toread.b4_eval]
    have sp : Value.get 64 u[4] = c.rsp - 8 := hu.rsp
    simp only [sp, BitVec.sub_add_cancel, rs, rr, ret.2, and_self, ↓reduceIte, saved, retMem,
      Thread.transfer_returned, Thread.ret_nil]
    refine ⟨_, rfl, ?_⟩
    refine ⟨⟨rfl, ?_, ?_⟩, rfl, result, ks.trans k₄⟩
    · change c.rsp - 8 + 16 = c.rsp + 8; bv_omega
    · exact ⟨rfl, congrArg (Value.get 64) hu.bp, congrArg (Value.get 64) hu.r12,
        congrArg (Value.get 64) hu.r13, congrArg (Value.get 64) hu.r14, congrArg (Value.get 64) hu.r15, hu.control⟩
  obtain ⟨o, done_, post⟩ := finish
  exact ⟨_, o, entry, ExecWithin.step lookup___toread (N := 9) (by decide) (by decide) s₀
    (ExecWithin.step lookup___toread (N := 6) (by decide) (by decide) s₂
    (ExecWithin.step lookup___toread (N := 9) (by decide) (by decide) s₃
    (ExecWithin.doneAt lookup___toread done_ (by decide : (Fn.__toread.counts 4).length ≤ 2)))), post⟩

/-- A caller can obtain the EOF branch directly from the stable stdio state. -/
def stdinSpec (s : Session) (owns : KernelData → Ptr → Nat → Prop)
    (files : List OpenFileSlot) (phase : InputPhase) : FnSpec KernelData where
  Ctx := Call
  pre c v k := c.Holds v k ∧ c.Returnable ∧ Room c stdin ∧ word v 7 = stdin ∧
    StdioInv s owns files phase k
  post c o := spec.post c o ∧ word o.values 0 = if phase = .eof then 0xffffffff else 0

theorem permitsRead (flags : BitVec 32) (h : flags &&& ~~~48 = 9) :
    flags.setWidth 8 &&& 4 = 0 := by
  have bit := congrArg (fun x : BitVec 32 => x.getLsbD 2) h
  rw [BitVec.getLsbD_and] at bit
  change (flags.getLsbD 2 && true) = false at bit
  simp only [Bool.and_true] at bit
  change flags.setWidth 8 &&& BitVec.twoPow 8 2 = _
  rw [BitVec.and_twoPow]
  simp only [BitVec.getLsbD_setWidth, bit]; rfl

theorem eofBit (flags : BitVec 32) :
    eofResult flags = if flags &&& 16 = 0 then 0 else 0xffffffff := by
  change _ = if flags &&& BitVec.twoPow 32 4 = 0 then 0 else 0xffffffff
  rw [BitVec.and_twoPow]
  cases h : flags.getLsbD 4 <;> have bit := h <;> rw [BitVec.getLsbD_eq_getElem (h := by decide)] at bit <;>
    simp [eofResult, BitVec.and_one_eq_setWidth_ofBool_getLsbD, bit] <;> decide

theorem stdin_within (s owns files phase) :
    SatisfiesWithin image "__toread" (stdinSpec s owns files phase) (fun _ => 26) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, room, ptr, inv⟩
  change Call at c
  have base := inv.staticIn.flags
  have mask : memLoad c.mem stdin 32 &&& ~~~48 = 9 := by
    simpa [field, FileKind.baseFlags] using base
  have pre : spec.pre c c.args c.mem := by
    refine ⟨⟨rfl, rfl⟩, ret, ?_⟩
    rw [ptr]
    exact ⟨room, inv.staticIn.noPendingWrite (by decide) (by decide), permitsRead _ mask⟩
  obtain ⟨t, o, ent, run, post⟩ := within c c.args c.mem pre
  refine ⟨t, o, ent, run, post, ?_⟩
  rw [post.2.2.1, ptr, eofBit]
  have eof : phase = .eof ↔ memLoad c.mem stdin 32 &&& 16 ≠ 0 := by
    simpa [field] using inv.eofFlag
  by_cases h : phase = .eof
  · rw [ite_eq_right (eof.mp h), ite_eq_left h]
  · have hz : memLoad c.mem stdin 32 &&& 16 = 0 := Classical.byContradiction (fun hn => h (eof.mpr hn))
    rw [ite_eq_left hz, ite_eq_right h]

end Musl.Stdio.Toread
end ProvableZdr.Llama2c

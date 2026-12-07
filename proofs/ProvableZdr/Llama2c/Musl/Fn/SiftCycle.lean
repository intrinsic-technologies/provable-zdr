import ProvableZdr.Llama2c.Musl.Fn.SiftRotation

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

def SiftCall.cycleCtx (c : SiftCall) (path : List Nat) (v : Regs) (m : KernelData) : CycleCtx :=
  ⟨⟨v, c.rotationMem m⟩, fun i => cell c.base (pathIndex path i)⟩

theorem Stack.rotationSP {c} (s : Stack c) :
    (c.table.sp-8).toNat = c.rsp.toNat-1024 := by
  have eq : c.table.sp-8 = c.rsp-1024 := by change c.rsp-1016-8 = _; bv_omega
  rw [eq]; exact rsp_sub_toNat (by have := s.low; omega : 1024 ≤ c.rsp.toNat)

theorem Stack.arrayNat {c} (s : Stack c) :
    (c.table.sp+48).toNat = c.rsp.toNat-968 := by
  have eq := localSlot c 48 121 (by decide)
  change c.table.sp+48 = slot c.toCall (121 : Slot) at eq
  rw [eq, s.slotNat]; rfl

theorem cycleReady (c : SiftCall) (stack : Stack c) (data : Data c)
    {path : List Nat} {last v w m} (tree : Path c.root last path) (args : RotationArgs c path v w)
    (df : v[22].get 1 = 0) (layout : Layout c.table m) (stored : Recorded c.table m path)
    (search : KeptBytes c.entryMem m c.table.writes) :
    (cycleSpec image.code).pre (c.cycleCtx path w m) w (c.rotationMem m) := by
  let cc := c.cycleCtx path w m
  have frame := beforeRotation stack search
  have n : cc.n = path.length := args.count
  have width : cc.width = 16 := by change (word w 7).toNat = _; rw [args.width]; rfl
  have ar : cc.ar = c.table.sp+48 := args.ar
  have sp : cc.call.rsp = c.table.sp-8 := args.sp
  have base : cc.call.rsp-304 = c.bottom := by rw [sp]; change c.rsp-1016-8-304 = c.rsp-1328; bv_omega
  have maxN := (tree.release_capacity data.rank).1
  have positive : 1 ≤ path.length := by cases tree <;> simp
  have stackLow := stack.low
  have b := stack.bottomNat
  have a := stack.arrayNat
  have sz : cc.ar.toNat + 8*(cc.n+1) ≤ c.bottom.toNat+1328 := by rw [ar,n,a,b]; omega
  have start : c.bottom.toNat ≤ cc.ar.toNat := by rw [ar,a,b]; omega
  have footprint : cc.ar.toNat + 8*(cc.n+1) ≤ c.bottom.toNat+1336 := by omega
  have guard : memLoad (c.rotationMem m) cc.call.rsp 64 = 0x4103f0 := by
    rw [sp]
    exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ (layout.write .pc)
  have saved : Recorded c.table (c.rotationMem m) path :=
    stored.kept layout (spot := .pc) (KeptBytes.store ..) maxN (by intro _ _ no; cases no)
  change (cycleSpec image.code).pre cc w (c.rotationMem m)
  refine ⟨⟨rfl,rfl⟩, AllInjective.of_space frame.space stack.injective, ?_, n ▸ positive,
    (by rw [n]; omega), (by rw [sp, stack.rotationSP]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w[22].get 1 = 0; rw [args.df, df]
  · rw [base]; exact frame.readable (stack.read.sub (Nat.le_refl _) (by omega))
  · rw [base]; exact frame.writable (stack.write.sub (Nat.le_refl _) (by omega))
  · change (memLoad (c.rotationMem m) cc.call.rsp 64).toNat < _
    rw [guard]; decide
  · exact frame.readable (stack.read.sub start footprint)
  · exact frame.writable (stack.write.sub start sz)
  · rw [base,ar]; exact Or.inl (by change c.bottom.toNat+312 ≤ (c.table.sp+48).toNat; omega)
  · intro i hi
    rw [n] at hi
    have ix := path_inside tree hi
    have rec_ := saved.get i hi
    rw [ar, pathSlot_addr, width]
    have dis : (cell c.base (pathIndex path i)).toNat+16 ≤ c.bottom.toNat ∨
        c.bottom.toNat+1336 ≤ (cell c.base (pathIndex path i)).toNat := data.cellApart ix.2
    refine ⟨rec_, frame.readable (data.read _ ix.1 ix.2), frame.writable (data.write _ ix.1 ix.2), ?_, ?_⟩
    · rw [base]
      rcases dis with before | after
      · exact Or.inr before
      · exact Or.inl (by change c.bottom.toNat+312 ≤ (cell c.base (pathIndex path i)).toNat;
                         change c.bottom.toNat+1336 ≤ _ at after; omega)
    · rcases dis with before | after
      · exact Or.inr (by change (cell c.base (pathIndex path i)).toNat+16 ≤ (c.table.sp+48).toNat;
                         change _ ≤ c.bottom.toNat at before; omega)
      · exact Or.inl (by change (c.table.sp+48).toNat+8*(cc.n+1) ≤ (cell c.base (pathIndex path i)).toNat;
                         change c.bottom.toNat+1336 ≤ _ at after; rw [ar] at footprint; omega)
  · intro i hi j hj diff
    rw [n] at hi hj
    have distinct := path_distinct tree hi hj diff
    have ai := data.cellNat (path_inside tree hi).2
    have aj := data.cellNat (path_inside tree hj).2
    rw [width]
    change (cell c.base (pathIndex path i)).toNat+16 ≤ (cell c.base (pathIndex path j)).toNat ∨
      (cell c.base (pathIndex path j)).toNat+16 ≤ (cell c.base (pathIndex path i)).toNat
    omega

/-- The bounded cycle contract is invoked on the path proved by the search, and
returns to the checked PC at the beginning of the sift epilogue. -/
theorem rotateBytes (c : SiftCall) (stack : Stack c) (data : Data c) {p : List Nat} {last v m}
    (path : Path c.root last p) (atCycle : AtCycle c.table p.length v)
    (df : v[22].get 1 = 0) (layout : Layout c.table m) (stored : Recorded c.table m p)
    (search : KeptBytes c.entryMem m c.table.writes) :
    ∃ (w : Regs) (o : Output Value KernelData Reg.count), StepsLe image (4 + (Cycle.bound (Memcpy.bound 256) 16 p.length + 1))
      (block 11 Fn.sift.b11 v m []) (block 12 Fn.sift.b12 o.values o.store []) ∧
      RotationArgs c p v w ∧ word o.values 4 = c.table.sp ∧ o.values[22] = v[22] ∧
      savedControls o.values = savedControls v ∧ KeptBytes (c.rotationMem m) o.store (cycleWrites (c.cycleCtx p w m)) ∧
      Cycle.Records (c.cycleCtx p w m) o.store p.length := by
  obtain ⟨w, call_, args⟩ := rotationCall c atCycle layout (path.release_capacity data.rank).1
  have ok := cycleReady c stack data path args df layout stored search
  obtain ⟨o, ⟨⟨ret, keptDF, frame⟩, content⟩, resume⟩ := StepsLe.call cycle_contents_within lookup call_ ok
  have pc : (c.cycleCtx p w m).call.ret = 0x4103f0 := by
    change memLoad (c.rotationMem m) (word w 4) 64 = _
    rw [args.sp]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ (layout.write .pc)
  have accepted : Frame.accepts (some ⟨64,0x4103f0⟩) o.tag = true := by rw [ret.1, pc]; rfl
  have ent : Thread.enter image "sift" 12 o.values o.store [] = some (block 12 Fn.sift.b12 o.values o.store []) := by
    simp [Thread.enter_of_func lookup, Fn.sift.ir]
  have count : (c.cycleCtx p w m).n = p.length := args.count
  have width : (c.cycleCtx p w m).width = 16 := by change (word w 7).toNat = _; rw [args.width]; rfl
  have endSp := ret.2.1
  change word o.values 4 = word w 4+8 at endSp
  rw [args.sp, BitVec.sub_add_cancel] at endSp
  refine ⟨w,o,(resume _ accepted ent).mono ?_, args, endSp, keptDF.trans args.df,
    ret.2.2.2.2.2.2.2.2.trans args.controls, frame, count ▸ content (by rw [width]; decide)⟩
  change max 1 (Fn.sift.counts 11).length + (Cycle.bound _ _ _ + 1) ≤ _
  rw [width, count]
  exact Nat.add_le_add_right (by decide) _

/-- The bounded cycle contract is invoked on the path proved by the search, and
returns to the checked PC at the beginning of the sift epilogue. -/
theorem rotate (c : SiftCall) (stack : Stack c) (data : Data c) {p : List Nat} {last v m}
    (path : Path c.root last p) (atCycle : AtCycle c.table p.length v)
    (df : v[22].get 1 = 0) (layout : Layout c.table m) (stored : Recorded c.table m p)
    (search : KeptBytes c.entryMem m c.table.writes) :
    ∃ (w : Regs) (o : Output Value KernelData Reg.count), StepsLe image (4 + (Cycle.bound (Memcpy.bound 256) 16 p.length + 1))
      (block 11 Fn.sift.b11 v m []) (block 12 Fn.sift.b12 o.values o.store []) ∧
      RotationArgs c p v w ∧ word o.values 4 = c.table.sp ∧ o.values[22] = v[22] ∧
      savedControls o.values = savedControls v ∧ KeptBytes (c.rotationMem m) o.store (cycleWrites (c.cycleCtx p w m)) := by
  obtain ⟨w,o,run,args,sp,dir,ctrl,frame,_⟩ := rotateBytes c stack data path atCycle df layout stored search
  exact ⟨w,o,run,args,sp,dir,ctrl,frame⟩

end ProvableZdr.Llama2c.Sift

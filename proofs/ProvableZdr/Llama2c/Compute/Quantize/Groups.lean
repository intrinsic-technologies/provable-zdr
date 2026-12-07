import ProvableZdr.Llama2c.Compute.Quantize.Scale
import ProvableZdr.Llama2c.Compute.Quantize.Bytes

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.quantize
set_option maxRecDepth 16000

variable {img : Image KernelData} {π : Placement} {m₀ m : KernelData} {b : Buffers}
variable (lookup : img.func "quantize" = some (ir π)) (p : MemoryPre img.code π m₀ b)
include lookup p

private theorem checkEnd {g : Nat} (v : Regs) (reg : GroupRegs b g v) (gb : g < b.count/64)
    (mem : BodyMem b m₀ m) (last : memLoad m₀ b.sp 64 = BitVec.ofNat 64 (b.count/64-1)) :
    ∃ w, StepsLe img 3 (atBlock 9 (b9 π) v m)
      (if g+1 = b.count/64 then atBlock 14 (b14 π) w m else atBlock 10 (b10 π) w m) ∧
      GroupRegs b g w ∧ word w 1 = word v 1 ∧ savedControls w = savedControls v := by
  have addr : b.sp-12+BitVec.ofNat 64 12 = word v 4 := by rw [reg.sp]; bv_omega
  have read := p.stackR mem (show Forward.Fits 12 8 28 from ⟨by decide,by decide⟩)
  rw [addr] at read
  change Readable m (Value.get 64 v[4]) 8 at read
  have eq : memLoad m (Value.get 64 v[4]) 64 = BitVec.ofNat 64 (b.count/64-1) := by
    change memLoad m (word v 4) 64 = _; rw [reg.sp,p.lastGroup mem,last]
  have branch : (cmpSpec (Value.get 64 v[12]) (memLoad m (Value.get 64 v[4]) 64)).ZF = true ↔ g+1 = b.count/64 := by
    rw [cmpSpec_ZF,beq_iff_eq,eq]
    change word v 12 = _ ↔ _
    rw [reg.group64]
    constructor
    · intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn
      rcases p.dimension with x|x <;> omega
    · intro h; congr 1; omega
  have run : ∃ w, (atBlock 9 (b9 π) v m).blockStep img =
      .next (if g+1 = b.count/64 then atBlock 14 (b14 π) w m else atBlock 10 (b10 π) w m) ∧
      GroupRegs b g w ∧ word w 1 = word v 1 ∧ savedControls w = savedControls v := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b9_eval]
    simp only [read,↓reduceIte,propext branch]
    by_cases finished : g+1 = b.count/64
    all_goals
      first | simp only [ite_eq_left finished] | simp only [ite_eq_right finished]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?advance,?_,?_,?_⟩
      case advance => rfl
      · exact ⟨reg.sp,reg.group,reg.group64,reg.input,reg.desc⟩
      all_goals rfl
  obtain ⟨w,move,rest⟩ := run
  exact ⟨w,StepsLe.blockAt lookup move (by decide : max 1 (counts 9).length ≤ 3),rest⟩

private theorem advanceGroup {g : Nat} (v : Regs) (reg : GroupRegs b g v) (gb : g < b.count/64)
    (gs : word v 1 = 64) :
    ∃ w, StepsLe img 5 (atBlock 10 (b10 π) v m) (atBlock 4 (b4 π) w m) ∧ GroupRegs b (g+1) w ∧
      word w 9 = BitVec.ofNat 64 (4*(g+1)) ∧ word w 1 = 64 ∧ savedControls w = savedControls v := by
  change Value.get 64 v[1] = 64 at gs
  have small : g+1 < 2^32 := by rcases p.dimension with d|d <;> omega
  have next : Value.get 64 v[12]+1 = BitVec.ofNat 64 (g+1) := by
    change word v 12+1 = _; rw [reg.group64,BitVec.ofNat_add]; rfl
  have narrowed : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (g+1))) = BitVec.ofNat 64 (g+1) := by
    rw [BitVec.setWidth_ofNat_of_le (by decide),BitVec.setWidth_ofNat_of_le_of_lt (by decide) small]
  have scaled : BitVec.ofNat 64 (g+1) <<< 2 = BitVec.ofNat 64 (4*(g+1)) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm 4 (g+1),BitVec.ofNat_mul]; rfl
  have run : ∃ w, (atBlock 10 (b10 π) v m).blockStep img = .next (atBlock 4 (b4 π) w m) ∧
      GroupRegs b (g+1) w ∧ word w 9 = BitVec.ofNat 64 (4*(g+1)) ∧ word w 1 = 64 ∧ savedControls w = savedControls v := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b10_eval]
    simp only [gs,next,narrowed,scaled]
    refine ⟨?_,?advance,?_,?_,?_,?_⟩
    case advance =>
      have branch : (!( (testFlags ((64 : BitVec 32) &&& 64)).ZF.getD false ||
        ((testFlags ((64 : BitVec 32) &&& 64)).SF.getD false != (testFlags ((64 : BitVec 32) &&& 64)).OF.getD false))) = true := by decide
      simp only [show BitVec.setWidth 32 (64 : BitVec 64) = 64 from rfl,branch,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func lookup]
      rfl
    · exact ⟨reg.sp,rfl,rfl,reg.input,reg.desc⟩
    · rfl
    · exact gs
    · rfl
  obtain ⟨w,move,rest⟩ := run
  exact ⟨w,StepsLe.blockAt lookup move (by decide : max 1 (counts 10).length ≤ 5),rest⟩

/-- All input groups of either release matrix width, starting at block 4. -/
theorem groups (round : img.func "roundf" = some (Img.Fn.roundf.ir (Musl.Libm.placement π.sym "roundf")))
    (v : Regs) (reg : GroupRegs b 0 v) (gs : word v 1 = 64) (scaleOffset : word v 9 = 0)
    (last : memLoad m₀ b.sp 64 = BitVec.ofNat 64 (b.count/64-1)) (mx : MxcsrMasked v)
    (constants : Constants π m₀) :
    ∃ w m', StepsLe img (3351*(b.count/64)) (atBlock 4 (b4 π) v m₀) (atBlock 14 (b14 π) w m') ∧
      BodyMem b m₀ m' ∧ word w 4 = b.sp ∧ savedControls w = savedControls v := by
  have loop (remaining : Nat) (positive : 0 < remaining) (g : Nat) (sum : g+remaining = b.count/64)
      (u : Regs) (k : KernelData) (regs : GroupRegs b g u) (stepSize : word u 1 = 64)
      (off : word u 9 = BitVec.ofNat 64 (4*g)) (masks : MxcsrMasked u) (frame : BodyMem b m₀ k) :
      ∃ w m', StepsLe img (3351*remaining) (atBlock 4 (b4 π) u k) (atBlock 14 (b14 π) w m') ∧
        BodyMem b m₀ m' ∧ word w 4 = b.sp ∧ savedControls w = savedControls u := by
    induction remaining generalizing g u k with
    | zero => omega
    | succ n ih =>
      have gb : g < b.count/64 := by omega
      obtain ⟨a,ka,scale,fa,ra,sa,ia,ca⟩ := scaleGroup lookup p u regs stepSize off gb masks frame constants
      obtain ⟨z,kz,write,fz,rz,sz,cz⟩ := bytes lookup round p a ra sa ia gb (MxcsrMasked.of_saved ca masks) fa
      obtain ⟨t,test,rt,st,ct⟩ := checkEnd lookup p z rz gb fz last
      have controls := ct.trans (cz.trans ca)
      cases n with
      | zero =>
        rw [ite_eq_left (by omega : g+1=b.count/64)] at test
        exact ⟨t,kz,((scale.trans write).trans test).mono (by decide),fz,rt.sp,controls⟩
      | succ n =>
        rw [ite_eq_right (by omega : g+1≠b.count/64)] at test
        obtain ⟨a',next,regs',off',gs',c'⟩ := advanceGroup (m := kz) lookup p t rt gb (st.trans sz)
        obtain ⟨w,m',rest,fw,sp,cw⟩ := ih (by omega) (g+1) (by omega) a' kz regs' gs' off'
          (MxcsrMasked.of_saved (c'.trans controls) masks) fz
        exact ⟨w,m',((((scale.trans write).trans test).trans next).trans rest).mono (by omega),
          fw,sp,cw.trans (c'.trans controls)⟩
  have pos : 0 < b.count/64 := by rcases p.dimension with h|h <;> omega
  exact loop (b.count/64) pos 0 (Nat.zero_add _) v m₀ reg gs scaleOffset mx (KeptBytes.refl ..)

end ProvableZdr.Llama2c.Compute.Quantize

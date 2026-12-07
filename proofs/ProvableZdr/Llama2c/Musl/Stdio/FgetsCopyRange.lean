import ProvableZdr.Llama2c.Musl.Stdio.FgetsScanRoom
import ProvableZdr.Llama2c.Musl.Fn.Memcpy

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev copyPC : Ptr := 0x408756

structure CopyRoom (c : Call) (m : KernelData) (n : Nat) (source : Ptr := first) (target : Ptr := dest c+1) : Prop where
  injective : AllInjective m
  pos : Readable m (stdin+8) 8
  read : Readable m (scratch c) 8
  write : Writable code m (scratch c) 8
  src : Readable m source n
  dst : Writable code m (target) n
  separate : NumDisjoint (source,n) (target,n)
  returnApart : NumDisjoint (scratch c,8) (target,n)
  sourceApart : NumDisjoint (source,n) (scratch c,8)

/-- With LF in the buffered window, the linked memcpy copies precisely
    through the LF from the current cursor to the current destination. -/
theorem copyBuffered {c v m} {d : Nat} {source target capacity : Ptr}
    (room : CopyRoom c m (d+1) source target) (fits : d+1 ≤ capacity.toNat) (capSmall : capacity.toNat ≤ 511) (sourceNZ : source ≠ 0)
    (regs : Registers c v) (pos : word v 12 = target) (len : word v 15 = capacity)
    (hit : word v 0 = source+BitVec.ofNat 64 d) (src : field m stdin 8 64 = source) (df : v[22].get 1 = 0) :
    ∃ w k, StepsLe image (4*(d+1)+25) (block 19 Fn.fgets.b19 v m) (block 21 Fn.fgets.b21 w k) ∧
      Registers c w ∧ word w 12 = target+BitVec.ofNat 64 (d+1) ∧ word w 5 = BitVec.ofNat 64 (d+1) ∧
      KeptBytes m k [(scratch c,8),(target,d+1)] ∧
      ∀ i < d+1, memByte k (target+BitVec.ofNat 64 i) = memByte m (source+BitVec.ofNat 64 i) := by
  let n := d+1
  have capBound := capacity.isLt
  have num : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by dsimp [n]; omega)
  have low := room.src.1
  have ptr := toNat_add_ofNat low (show d < n by unfold n; omega)
  have nz : source+BitVec.ofNat 64 d ≠ 0 := by
    intro eq; rw [eq] at ptr
    have baseNZ : source.toNat ≠ 0 := fun h => sourceNZ (BitVec.eq_of_toNat_eq h)
    change 0 = source.toNat+d at ptr
    omega
  have test_ : ∃ u, (block 19 Fn.fgets.b19 v m).blockStep image = .next (block 20 Fn.fgets.b20 u m) ∧
      Registers c u ∧ word u 12 = target ∧ word u 0 = source+BitVec.ofNat 64 d ∧ word u 6 = source ∧
      word u 2 = capacity ∧ u[22].get 1 = 0 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b19_eval]
    have bx : Value.get 64 v[3] = stdin := regs.file
    have ax : Value.get 64 v[0] = source+BitVec.ofNat 64 d := hit
    have cap : Value.get 64 v[15] = capacity := len
    rw [bx,ite_eq_left room.pos]
    simp only [ax,BitVec.and_self,testFlags,Option.getD_some,beq_iff_eq,ite_eq_right nz,
      Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some,cap]
    refine ⟨_,rfl,⟨regs.file,regs.sp,regs.dest,regs.lock,regs.ctrl⟩,pos,hit,src,?_,df⟩
    change (capacity.setWidth 32).signExtend 64 = capacity
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      omega
    · rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_setWidth]
      omega
  obtain ⟨u,test_,uf,up,ax,us,cap,udf⟩ := test_
  let k := memStore m (scratch c) copyPC
  have call_ : ∃ args, (block 20 Fn.fgets.b20 u m).blockStep image =
      .ofOption (Thread.enterFn image "memcpy" args k [.call "fgets" 21 (some ⟨64,copyPC⟩)]) ∧
      word args 4 = scratch c ∧ word args 7 = target ∧ word args 2 = BitVec.ofNat 64 n ∧ word args 6 = source ∧
      word args 3 = stdin ∧ word args 12 = target+BitVec.ofNat 64 n ∧ word args 13 = dest c ∧ word args 14 = 0 ∧
      word args 5 = BitVec.ofNat 64 n ∧ savedControls args = savedControls c.args ∧ args[22].get 1 = 0 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b20_eval]
    have sp : Value.get 64 u[4]-8 = scratch c := by change word u 4-8=_; rw [uf.sp]; unfold scratch; bv_omega
    have amount : Value.get 64 u[0]-Value.get 64 u[6]+1 = BitVec.ofNat 64 n := by
      change word u 0-word u 6+1 = _; rw [ax,us]; unfold n; rw [BitVec.ofNat_add]; bv_omega
    change Value.get 64 u[2] = capacity at cap
    dsimp only
    rw [sp,image_code,ite_eq_left room.write,Thread.transfer_call_fn]
    have choice : (if (!( (cmpSpec (BitVec.ofNat 64 n) capacity).CF || (cmpSpec (BitVec.ofNat 64 n) capacity).ZF)) then
        (capacity : Ptr) else BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
      by_cases full : BitVec.ofNat 64 n = capacity
      · rw [full]; simp
      · have lt : (BitVec.ofNat 64 n).toNat < capacity.toNat := by
          have ne : (BitVec.ofNat 64 n).toNat ≠ capacity.toNat := fun h => full (BitVec.eq_of_toNat_eq h)
          rw [num] at ne ⊢
          dsimp [n] at *
          omega
        have cf : (cmpSpec (BitVec.ofNat 64 n) capacity).CF = true := decide_eq_true lt
        simp [cf]
    simp only [amount,cap,choice]
    exact ⟨_,rfl,rfl,up,rfl,us,uf.file,congrArg (·+BitVec.ofNat 64 n) up,uf.dest,uf.lock,rfl,uf.ctrl,udf⟩
  obtain ⟨args,call_,sp,dst,sz,sa,bx,r12,r13,r14,bp,ctrl,adf⟩ := call_
  let cc : Call := ⟨args,k⟩
  have frame : KeptBytes m k [(scratch c,8)] := KeptBytes.store ..
  have rsp : cc.rsp = scratch c := sp
  have pc : cc.ret = copyPC := by
    change memLoad k cc.rsp 64 = _; rw [rsp]
    exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ room.write
  have ret : cc.Returnable := ⟨rsp ▸ frame.readable room.read,pc ▸ (by decide : copyPC.toNat < Memory.userLimit)⟩
  have count : (word cc.args 2).toNat = n := sz ▸ num
  have pre : (memcpySpec image.code).pre cc args k := by
    refine ⟨⟨rfl,rfl⟩,AllInjective.of_space frame.space room.injective,adf,?_,?_,?_,ret,?_⟩
    · rw [sa,count]; exact frame.readable room.src
    · rw [dst,count,image_code]; exact frame.writable room.dst
    · rw [sa,dst,count]; exact room.separate
    · rw [rsp,dst,count]; exact room.returnApart
  obtain ⟨out,⟨abi,_,_,memory,bytes⟩,path⟩ := StepsLe.call memcpy_within (t:=block 20 Fn.fgets.b20 u m)
    (c:=cc) lookup call_ pre
  have guard := abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) pc)
  have accept : Frame.accepts (some ⟨64,copyPC⟩) out.tag = true := by rw [guard]; decide
  have enter : Thread.enter image "fgets" 21 out.values out.store [] = some (block 21 Fn.fgets.b21 out.values out.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  have after := path _ accept enter
  change StepsLe image (8+(Memcpy.bound (word cc.args 2).toNat +1)) _ _ at after
  rw [count] at after
  have extent := (StepsLe.blockAt lookup test_ (by decide : max 1 (Fn.fgets.counts 19).length ≤ 4)).trans after
  obtain ⟨_,outsp,ob,orb,oa,oc,od,_,ctl⟩ := abi
  change KeptBytes k out.store [(word args 7,(word cc.args 2).toNat)] at memory
  rw [dst,count] at memory
  refine ⟨_,_,extent.mono (by unfold Memcpy.bound n; omega),⟨ob.trans bx,?_,oc.trans r13,od.trans r14,ctl.trans ctrl⟩,
    oa.trans r12,orb.trans bp,frame.trans memory,?_⟩
  · rw [outsp,rsp]; unfold scratch; bv_omega
  · intro i hi
    have val := bytes i (count ▸ hi)
    change memByte out.store (word args 7+_) = memByte k (word args 6+_) at val
    rw [dst,sa] at val; apply val.trans
    apply frame.2 _ (by have hi' := toNat_add_ofNat low hi; omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    apply room.injective.apart
    · have addr := toNat_add_ofNat low hi; omega
    · exact room.read.1
    · have addr := toNat_add_ofNat low hi
      have apart := room.sourceApart
      change source.toNat+n ≤ (scratch c).toNat ∨ (scratch c).toNat+8 ≤ source.toNat at apart
      change (source+BitVec.ofNat 64 i).toNat+1 ≤ (scratch c).toNat ∨ (scratch c).toNat+8 ≤ (source+BitVec.ofNat 64 i).toNat; omega

end ProvableZdr.Llama2c.Musl.Stdio.Fgets

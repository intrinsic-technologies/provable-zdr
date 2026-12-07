import ProvableZdr.Llama2c.Musl.Stdio.FgetsPipeScan
import ProvableZdr.Llama2c.Musl.Stdio.FgetsCopyRange

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- When a short refill has no LF, the actual NULL memchr result selects
    block 11. It receives the current FILE cursor and the remaining capacity. -/
theorem missToCopy {c v m target} {capacity : Ptr}
    (room : Readable m (stdin+8) 8) (regs : Registers c v) (pos : word v 12 = target)
    (len : word v 15 = capacity) (small : capacity.toNat ≤ 511) (miss : word v 0 = 0) :
    ∃ u, (block 19 Fn.fgets.b19 v m).blockStep image = .next (block 11 Fn.fgets.b11 u m) ∧
      Registers c u ∧ word u 12 = target ∧ word u 6 = field m stdin 8 64 ∧
      word u 2 = capacity ∧ u[22] = v[22] ∧ word u 15 = capacity := by
  rw [Thread.blockStep_enter lookup,Fn.fgets.b19_eval]
  have bx : Value.get 64 v[3] = stdin := regs.file
  have ax : Value.get 64 v[0] = 0 := miss
  have cap : Value.get 64 v[15] = capacity := len
  rw [bx,ite_eq_left room]
  simp only [ax,BitVec.and_self,testFlags,Option.getD_some,beq_self_eq_true,ite_true,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
    Thread.Outcome.ofOption_some,cap]
  refine ⟨_,rfl,⟨regs.file,regs.sp,regs.dest,regs.lock,regs.ctrl⟩,pos,rfl,?_,rfl,len⟩
  change (capacity.setWidth 32).signExtend 64 = capacity
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  · rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_setWidth]
    omega

private noncomputable abbrev missPC := place_fgets.pc Fn.fgets.code 50

/-- If a refill split the line, copy its whole LF-free window and reach
    the cursor update with the byte count and destination still live. -/
theorem copyMiss {c v m} {source target capacity : Ptr} {n : Nat}
    (room : CopyRoom c m n source target) (positive : 0 < n) (fits : n ≤ capacity.toNat)
    (small : capacity.toNat ≤ 511) (regs : Registers c v) (pos : word v 12 = target)
    (len : word v 15 = capacity) (miss : word v 0 = 0) (src : field m stdin 8 64 = source)
    (lastRead : Readable m (stdin+16) 8)
    (last : field m stdin 16 64 = source+BitVec.ofNat 64 n) (df : v[22].get 1 = 0) :
    ∃ w k, StepsLe image (4*n+26) (block 19 Fn.fgets.b19 v m) (block 12 Fn.fgets.b12 w k) ∧
      Registers c w ∧ word w 12 = target ∧ word w 15 = capacity ∧ word w 5 = BitVec.ofNat 64 n ∧
      KeptBytes m k [(scratch c,8),(target,n)] ∧
      ∀ i < n, memByte k (target+BitVec.ofNat 64 i) = memByte m (source+BitVec.ofNat 64 i) := by
  obtain ⟨u,test_,uf,up,us,cap,flag,u15⟩ := missToCopy room.pos regs pos len small miss
  rw [src] at us
  have udf : u[22].get 1 = 0 := flag ▸ df
  have low := room.src.1
  have num : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  let k := memStore m (scratch c) missPC
  have call_ : ∃ args, (block 11 Fn.fgets.b11 u m).blockStep image =
      .ofOption (Thread.enterFn image "memcpy" args k [.call "fgets" 12 (some ⟨64,missPC⟩)]) ∧
      word args 4 = scratch c ∧ word args 7 = target ∧ word args 2 = BitVec.ofNat 64 n ∧ word args 6 = source ∧
      word args 3 = stdin ∧ word args 12 = target ∧ word args 15 = capacity ∧ word args 13 = dest c ∧ word args 14 = 0 ∧
      word args 5 = BitVec.ofNat 64 n ∧ savedControls args = savedControls c.args ∧ args[22].get 1 = 0 := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b11_eval]
    have sp : Value.get 64 u[4]-8 = scratch c := by change word u 4-8=_; rw [uf.sp]; unfold scratch; bv_omega
    have bx : Value.get 64 u[3] = stdin := uf.file
    have amount : memLoad m (stdin+16) 64 - Value.get 64 u[6] = BitVec.ofNat 64 n := by
      change field m stdin 16 64 - word u 6 = _
      rw [last,us]; bv_omega
    change Value.get 64 u[2] = capacity at cap
    dsimp only
    rw [bx,ite_eq_left lastRead,sp,image_code,ite_eq_left room.write,Thread.transfer_call_fn]
    have choice : (if (!( (cmpSpec (BitVec.ofNat 64 n) capacity).CF || (cmpSpec (BitVec.ofNat 64 n) capacity).ZF)) then
        (capacity : Ptr) else BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
      by_cases full : BitVec.ofNat 64 n = capacity
      · rw [full]; simp
      · have lt : (BitVec.ofNat 64 n).toNat < capacity.toNat := by
          have ne : (BitVec.ofNat 64 n).toNat ≠ capacity.toNat := fun h => full (BitVec.eq_of_toNat_eq h)
          rw [num] at ne ⊢
          omega
        have cf : (cmpSpec (BitVec.ofNat 64 n) capacity).CF = true := decide_eq_true lt
        simp [cf]
    simp only [amount,cap,choice]
    exact ⟨_,rfl,rfl,up,rfl,us,uf.file,up,u15,uf.dest,uf.lock,rfl,uf.ctrl,udf⟩
  obtain ⟨args,call_,sp,dst,sz,sa,bx,r12,r15,r13,r14,bp,ctrl,adf⟩ := call_
  let cc : Call := ⟨args,k⟩
  have frame : KeptBytes m k [(scratch c,8)] := KeptBytes.store ..
  have rsp : cc.rsp = scratch c := sp
  have pc : cc.ret = missPC := by
    change memLoad k cc.rsp 64 = _; rw [rsp]
    exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ room.write
  have ret : cc.Returnable := ⟨rsp ▸ frame.readable room.read,pc ▸ (by decide : missPC.toNat < Memory.userLimit)⟩
  have count : (word cc.args 2).toNat = n := sz ▸ num
  have pre : (memcpySpec image.code).pre cc args k := by
    refine ⟨⟨rfl,rfl⟩,AllInjective.of_space frame.space room.injective,adf,?_,?_,?_,ret,?_⟩
    · rw [sa,count]; exact frame.readable room.src
    · rw [dst,count,image_code]; exact frame.writable room.dst
    · rw [sa,dst,count]; exact room.separate
    · rw [rsp,dst,count]; exact room.returnApart
  obtain ⟨out,⟨abi,_,_,memory,bytes⟩,path⟩ := StepsLe.call memcpy_within (t:=block 11 Fn.fgets.b11 u m)
    (c:=cc) lookup call_ pre
  have guard := abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) pc)
  have accept : Frame.accepts (some ⟨64,missPC⟩) out.tag = true := by rw [guard]; decide
  have enter : Thread.enter image "fgets" 12 out.values out.store [] = some (block 12 Fn.fgets.b12 out.values out.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  have after := path _ accept enter
  change StepsLe image (7+(Memcpy.bound (word cc.args 2).toNat +1)) _ _ at after
  rw [count] at after
  have extent := (StepsLe.blockAt lookup test_ (by decide : max 1 (Fn.fgets.counts 19).length ≤ 4)).trans after
  obtain ⟨_,outsp,ob,orb,oa,oc,od,oe,ctl⟩ := abi
  change KeptBytes k out.store [(word args 7,(word cc.args 2).toNat)] at memory
  rw [dst,count] at memory
  refine ⟨_,_,extent.mono (by unfold Memcpy.bound; omega),⟨ob.trans bx,?_,oc.trans r13,od.trans r14,ctl.trans ctrl⟩,
    oa.trans r12,oe.trans r15,orb.trans bp,frame.trans memory,?_⟩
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

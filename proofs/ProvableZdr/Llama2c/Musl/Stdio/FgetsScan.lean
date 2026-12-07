import ProvableZdr.Llama2c.Musl.Stdio.FgetsString
import ProvableZdr.Llama2c.Musl.Stdio.FgetsWindow
import ProvableZdr.Llama2c.Musl.Fn.MemchrSearch

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem scan {c v m} {tail : List UInt8} (room : ScanRoom c m (tail.length+1)) (win : Window m tail)
    (lf : (10 : UInt8) ∉ tail) (fits : tail.length ≤ 509)
    (regs : Registers c v) (pos : word v 12 = dest c+1) (len : word v 15 = 510) :
    ∃ w k, StepsLe image (9*tail.length+63) (block 17 Fn.fgets.b17 v m) (block 19 Fn.fgets.b19 w k) ∧
      Registers c w ∧ word w 12 = dest c+1 ∧ word w 15 = 510 ∧ word w 0 = first+BitVec.ofNat 64 tail.length ∧
      KeptBytes m k (scanWrites c) := by
  let n := tail.length+1
  have lim : n < 2^64 := by dsimp [n]; omega
  have num : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt lim
  have nz : BitVec.ofNat 64 n ≠ 0 := Memchr.nonzeroLen (by unfold n; omega) lim
  have different : first ≠ first+BitVec.ofNat 64 n := by bv_omega
  have test_ : ∃ u, (block 17 Fn.fgets.b17 v m).blockStep image = .next (block 18 Fn.fgets.b18 u m) ∧
      Registers c u ∧ word u 12 = dest c+1 ∧ word u 15 = 510 ∧
      word u 7 = first ∧ word u 2 = first+BitVec.ofNat 64 n := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b17_eval]
    have file : Value.get 64 v[3] = stdin := regs.file
    have a : memLoad m (stdin+8) 64 = first := win.pos
    have b : memLoad m (stdin+16) 64 = first+BitVec.ofNat 64 n := win.last
    rw [file,ite_eq_left room.pos,ite_eq_left room.last]
    simp only [cmpSpec_ZF,a,b,beq_iff_eq,ite_eq_right different,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.fgets.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨regs.file,regs.sp,regs.dest,regs.lock,regs.ctrl⟩,pos,len,rfl,rfl⟩
  obtain ⟨u,test_,uf,up,ul,src,last⟩ := test_
  let k := memStore m (scratch c) scanPC
  have call_ : ∃ args, (block 18 Fn.fgets.b18 u m).blockStep image =
      .ofOption (Thread.enterFn image "memchr" args k [.call "fgets" 19 (some ⟨64,scanPC⟩)]) ∧
      word args 4 = scratch c ∧ word args 7 = first ∧ word args 2 = BitVec.ofNat 64 n ∧ word args 6 = 10 ∧
      word args 3 = stdin ∧ word args 12 = dest c+1 ∧ word args 13 = dest c ∧ word args 14 = 0 ∧
      word args 15 = 510 ∧ savedControls args = savedControls c.args := by
    rw [Thread.blockStep_enter lookup,Fn.fgets.b18_eval]
    have sp : Value.get 64 u[4]-8 = scratch c := by change word u 4-8=_; rw [uf.sp]; unfold scratch; bv_omega
    have size : Value.get 64 u[2] - Value.get 64 u[7] = BitVec.ofNat 64 n := by
      change word u 2-word u 7=_; rw [src,last]; bv_omega
    dsimp only
    rw [sp,image_code,ite_eq_left room.write,Thread.transfer_call_fn]
    exact ⟨_,rfl,rfl,src,size,rfl,uf.file,up,uf.dest,uf.lock,ul,uf.ctrl⟩
  obtain ⟨args,call_,sp,sa,sz,needle,bx,r12,r13,r14,r15,ctrl⟩ := call_
  let sc : Memchr.SearchCall := ⟨⟨args,k⟩,tail.length⟩
  have frame : KeptBytes m k [(scratch c,8)] := KeptBytes.store ..
  have rsp : sc.rsp = scratch c := sp
  have pc : sc.ret = scanPC := by
    change memLoad k sc.rsp 64 = _; rw [rsp]
    exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ room.write
  have ret : sc.Returnable := ⟨rsp ▸ frame.readable room.read,pc ▸ (by decide : scanPC.toNat < Memory.userLimit)⟩
  have count : sc.count = n := by change (word args 2).toNat=_; rw [sz,num]
  have pre : Memchr.searchSpec.pre sc args k := by
    refine ⟨⟨rfl,rfl⟩,?_,?_⟩
    · have span := (win.span lf).scratch scanPC (w:=scratch c) (fun i _ hi => (room.source i hi).1)
      change Memchr.Span k (word args 7) sc.count tail.length ((word args 6).setWidth 8)
      rw [sa,count,needle]; exact span
    · change Memchr.SearchRoom sc.toCall (word args 7) sc.count tail.length
      rw [sa,count]; refine ⟨ret,fun j _ _ => ⟨?_,?_⟩⟩
      · exact ⟨ret,rsp ▸ frame.readable room.readBelow,rsp ▸ frame.writable room.writeBelow,
          rsp ▸ Apart.of_space' frame.space room.distinct⟩
      · intro i _ _ inside
        rw [rsp]; exact Apart.of_space' frame.space (room.source i inside).2
  obtain ⟨out,⟨abi,memory,found⟩,path⟩ := StepsLe.call Memchr.search_within (t:=block 18 Fn.fgets.b18 u m)
    (c:=sc) lookup call_ pre
  have guard := abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) pc)
  have accept : Frame.accepts (some ⟨64,scanPC⟩) out.tag = true := by rw [guard]; decide
  have enter : Thread.enter image "fgets" 19 out.values out.store [] = some (block 19 Fn.fgets.b19 out.values out.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  have after := path _ accept enter
  have bound : StepsLe image (3+(9*tail.length+53+1)) (block 18 Fn.fgets.b18 u m)
      (block 19 Fn.fgets.b19 out.values out.store) := after
  have extent := (StepsLe.blockAt lookup test_ (by decide : max 1 (Fn.fgets.counts 17).length ≤ 4)).trans bound
  obtain ⟨_,outsp,ob,_,oa,oc,od,oe,ctl⟩ := abi
  refine ⟨_,_,extent.mono (by omega),⟨ob.trans bx,?_,oc.trans r13,od.trans r14,ctl.trans ctrl⟩,
    oa.trans r12,oe.trans r15,?_,?_⟩
  · rw [outsp,rsp]; unfold scratch; bv_omega
  · rw [found,count]; change Memchr.answer (word args 7) n tail.length = _
    rw [sa,Memchr.answer,ite_eq_left (by unfold n; omega)]
  · rcases memory with h|h
    · rw [h]; exact frame.trans (KeptBytes.refl k [(scratch c-8,8)])
    · rw [h,Memchr.spilled,rsp]; exact frame.trans (KeptBytes.store ..)

end ProvableZdr.Llama2c.Musl.Stdio.Fgets

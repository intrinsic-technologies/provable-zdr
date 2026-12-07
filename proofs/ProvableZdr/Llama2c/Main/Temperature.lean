import ProvableZdr.Llama2c.Main.Dispatch
import ProvableZdr.Llama2c.Musl.Fn.CString
import ProvableZdr.Llama2c.Main.RestrictedAtof
import ProvableZdr.Llama2c.Launch.Safety
import ProvableZdr.Llama2c.Img.Evals5

namespace ProvableZdr.Llama2c.Main.Temperature
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main Musl.Fmt
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

structure Controls (v : Regs) : Prop where
  mx : MxDefault (v[39].get 32)
  cw : FcwMasked (v[51].get 16)
  es : fswES (v[48].get 16)=0
  empty : ftwTag (v[50].get 16) (fswTop (v[48].get 16)+7)=3

/-- B2's full floating-point entry requirements from the actual loader reset. -/
theorem atLaunch {s : KernelState} {tid : Tid} {input : Loader.Input} {launch : Loader.Launch}
    (loaded : LinuxUserPrelude.LoadedWith Spec.P elfBytes input launch s tid) : Controls (regsOf s) := by
  obtain ⟨_,cw,top,es,tag⟩ := loadedWith_x87Reset loaded
  have mx : s.MXCSR=0x1f80 := by
    obtain ⟨program,choice,_,_,ok⟩ := loaded
    obtain ⟨_,rfl⟩ := load_eq_build program input launch choice tid ok
    rfl
  constructor <;> rw [regsOf_get]
  · change MxDefault s.MXCSR
    exact ⟨0,mx⟩
  · exact cw
  · change fswES (fswRest s.FP87_Status)=0
    rw [Musl.Fmt.fswES_fswRest]; exact es
  · rw [regsOf_get]
    change ftwTag s.FP87_Tag_Word (fswTop (fswRest s.FP87_Status)+7)=3
    rw [Musl.Fmt.fswTop_fswRest,tag,top]; decide

/-- Reserved MXCSR bits participate in MxDefault, as do the control bits.
    The six sticky flags may change independently along the parsing path. -/
theorem Controls.ofKept {v w} (h : Controls v)
    (mx : (w[39].get 32).extractLsb' 6 26=(v[39].get 32).extractLsb' 6 26)
    (cw : w[51]=v[51]) (sw : w[48]=v[48]) (tw : w[50]=v[50]) : Controls w := by
  refine ⟨?_,cw ▸ h.cw,sw ▸ h.es,?_⟩
  · obtain ⟨sticky,e⟩ := h.mx
    refine ⟨(w[39].get 32).setWidth 6,?_⟩
    rw [e] at mx
    generalize w[39].get 32=x at mx ⊢
    have high : ∀ s : BitVec 6, ((0x1f80 : BitVec 32) ||| s.setWidth 32).extractLsb' 6 26=126 := by decide +kernel
    have full : ∀ s : BitVec 6, ((0x1f80 : BitVec 32) ||| s.setWidth 32).toNat=8064+s.toNat := by decide +kernel
    rw [high] at mx
    have hi := congrArg BitVec.toNat mx
    apply BitVec.eq_of_toNat_eq
    rw [full,BitVec.toNat_setWidth]
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at hi
    have size := x.isLt
    change x.toNat/64%67108864=126 at hi
    omega
  · rw [sw,tw]; exact h.empty

noncomputable abbrev retPC := Img.place_main.pc code 135

noncomputable def args (v : Regs) (m : KernelData) : Regs :=
  #v[v[0],v[1],v[2],v[3],⟨64,word v 4-8⟩,v[5],v[6],⟨64,memLoad m (word v 15+24) 64⟩,
    v[8],v[9],v[10],v[11],v[12],v[13],v[14],v[15],v[16],v[17],v[18],v[19],v[20],v[21],v[22],
    v[23],v[24],v[25],v[26],v[27],v[28],v[29],v[30],v[31],v[32],v[33],v[34],v[35],v[36],v[37],
    v[38],v[39],v[40],v[41],v[42],v[43],v[44],v[45],v[46],v[47],v[48],v[49],v[50],v[51],v[52],v[53],v[54]]

noncomputable def call (v : Regs) (m : KernelData) : Call := ⟨args v m,memStore m (word v 4-8) retPC⟩
noncomputable abbrev start (v : Regs) (m : KernelData) := block 32 (b32 Img.place_main) v m
noncomputable abbrev next (v : Regs) (m : KernelData) := block 33 (b33 Img.place_main) v m

theorem setup {v m} (src : Readable m (word v 15+24) 8) (slot : Writable Img.code m (word v 4-8) 8) :
    (start v m).blockStep Img.image=.ofOption (Thread.enterFn Img.image "atof" (call v m).args (call v m).mem
      [.call "main" 33 (some ⟨64,retPC⟩)]) := by
  unfold word at src slot
  dsimp only [start,block]; rw [Thread.blockStep_enter lookup,b32_eval]
  simp only [src,image_code,slot,↓reduceIte,Thread.transfer_call_fn]
  rfl

/-- All memory permissions and the release string are stated at block 32,
    before the call instruction overwrites its return slot. -/
structure MemoryInput (v : Regs) (m : KernelData) : Prop where
  argv : Readable m (word v 15+24) 8
  stack : Region m (word v 4-8672) 8672
  text : CString m (memLoad m (word v 15+24) 64) [48]
  srcApart : Apart m (memLoad m (word v 15+24) 64) 2 (word v 4-8672) 8672
  bits : Readable m Floatscan.bitsSlot 4
  emin : Readable m Floatscan.eminSlot 4

structure Input (v : Regs) (m : KernelData) : Prop extends MemoryInput v m where
  controls : Controls v

private theorem slotEq (v : Regs) : word v 4-8672+BitVec.ofNat 64 8664=word v 4-8 := by bv_omega

private theorem ready {v m} (p : Input v m) : Strtod.Input (call v m) := by
  let c := call v m
  have sp : c.rsp=word v 4-8 := rfl
  have bottom : c.rsp-8664=word v 4-8672 := by rw [sp]; bv_omega
  have ptr : word c.args 7=memLoad m (word v 15+24) 64 := rfl
  have read := (slotEq v) ▸ p.stack.readAt 8664 8 (by decide) (by decide)
  have write := (slotEq v) ▸ p.stack.writeAt 8664 8 (by decide) (by decide)
  have frame : KeptBytes m c.mem [(word v 4-8,8)] := KeptBytes.store ..
  have narrow := p.stack.apartOut p.srcApart 8664 8 (by decide) (by decide)
  rw [slotEq] at narrow
  have text := p.text
  have src : Readable m (word c.args 7) 2 := ptr ▸ text.2.1
  have apart : Apart m (word c.args 7) 2 (word v 4-8) 8 := ptr ▸ narrow
  have keep (off : Nat) (bound : off<2) :
      memLoad c.mem (word c.args 7+BitVec.ofNat 64 off) 8=memLoad m (word c.args 7+BitVec.ofNat 64 off) 8 := by
    have addr := toNat_add_ofNat src.1 bound
    have rd : Readable m (word c.args 7+BitVec.ofNat 64 off) 1 := src.sub (by omega) (by omega)
    apply frame.load rd.1
    intro r member; obtain rfl := List.mem_singleton.mp member
    exact (apart.symm.sub src.1 (by omega) (by omega)).symm
  have code : c.ret=retPC := by unfold Call.ret; rw [sp]; exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ write
  have region : Region c.mem (c.rsp-8664) 8672 := by
    rw [bottom]
    exact p.stack.ofSpace frame.space
  refine ⟨⟨sp ▸ frame.readable read,code ▸ (by decide +kernel : retPC.toNat<Memory.userLimit)⟩,region,frame.readable src,?_,?_,
    ?_,frame.readable p.bits,frame.readable p.emin,p.controls.mx,p.controls.cw,p.controls.es,p.controls.empty⟩
  · change memLoad c.mem (word c.args 7) 8=48
    simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using (keep 0 (by decide)).trans (ptr ▸ text.2.2 0 (by decide))
  · change memLoad c.mem (word c.args 7+1) 8=0
    exact (keep 1 (by decide)).trans (ptr ▸ text.2.2 1 (by decide))
  · rw [bottom,ptr]; exact Apart.of_space' frame.space p.srcApart

/-- Execute the release -t handler through the checked hardware return to
    0x4012e9. The binary64 result is positive zero and the entry MXCSR survives. -/
theorem runScopedWithFrame {v m} (p : Input v m) :
    ∃ o : Output Value KernelData Reg.count, ScopedLe Img.image parserFns 285 (start v m) (next o.values o.store) ∧
      Strtod.atofFrameSpec.post (call v m) o ∧ o.values[22]=v[22] := by
  have write := (slotEq v) ▸ p.stack.writeAt 8664 8 (by decide) (by decide)
  have entry : Strtod.atofSpec.pre (call v m) (call v m).args (call v m).mem := ⟨⟨rfl,rfl⟩,ready p⟩
  obtain ⟨o,post,back⟩ := Restricted.call (names:=parserFns) (S:=Strtod.atofFrameSpec) (t:=start v m)
    (c:=call v m) (args:=(call v m).args) (m:=(call v m).mem)
    atofFrameOnParserImage
    (by change "main"∈parserFns; decide) (by decide) lookup (setup p.argv write) entry
  have pc : (call v m).ret=retPC := memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ write
  have accepted : Frame.accepts (some ⟨64,retPC⟩) o.tag=true := by rw [post.1.1.1,pc]; simp
  have entered : Thread.enter Img.image "main" 33 o.values o.store []=some (next o.values o.store) :=
    Thread.enter_of_blocks lookup (by rfl) ..
  have go := back _ accepted entered
  exact ⟨o,go.mono (by change max 1 (counts 32).length+283≤285; decide),post,Basic.Direction.steps Basic.Direction.frozen lookup (b:=32) rfl go.steps⟩

theorem runScoped {v m} (p : Input v m) :
    ∃ o : Output Value KernelData Reg.count, ScopedLe Img.image parserFns 285 (start v m) (next o.values o.store) ∧
      Strtod.Post (call v m) o ∧ o.values[22]=v[22] := by
  obtain ⟨o,run,h,df⟩ := runScopedWithFrame p
  exact ⟨o,run,h.1,df⟩

theorem run {v m} (p : Input v m) :
    ∃ o : Output Value KernelData Reg.count, StepsLe Img.image 285 (start v m) (next o.values o.store) ∧
      Strtod.Post (call v m) o ∧ o.values[22]=v[22] := by
  obtain ⟨o,path,post,dir⟩ := runScoped p
  exact ⟨o,path.steps,post,dir⟩

end ProvableZdr.Llama2c.Main.Temperature

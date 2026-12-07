import ProvableZdr.Llama2c.Musl.Fmt.Scan.File
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Step
import ProvableZdr.Llama2c.Musl.Stdio.FileAccess
import ProvableZdr.Llama2c.Musl.Stdio.Inv
import ProvableZdr.Llama2c.Img.Evals465
import ProvableZdr.Llama2c.Img.Evals466

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

set_option maxRecDepth 8192 in
theorem lookupSnWrite : image.func "sn_write"=some (Fn.sn_write.ir place_sn_write) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.sn_write.fn,place_sn_write⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="sn_write")) rfl

noncomputable abbrev snAt (b : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"sn_write",b,0,⟨v,body place_sn_write,m⟩,s⟩

abbrev snSaved (c : Call) (S : BitVec 64) :=
  memStore (memStore (memStore (memStore (memStore c.mem (S+40#64) (word c.args 14))
    (S+32#64) (word c.args 13)) (S+24#64) (word c.args 12)) (S+16#64) (word c.args 5))
    (S+8#64) (word c.args 3)

structure SnRegisters (c : Call) (S cookie : BitVec 64) (v : Regs) : Prop where
  sp : word v 4=S+8#64
  file : word v 5=word c.args 7
  cookie : word v 13=cookie
  fresh : word v 14=word c.args 6
  count : word v 12=word c.args 2
  high : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args
  df : v[22]=c.args[22]

structure SnSlots (c : Call) (S : BitVec 64) (m : KernelData) : Prop where
  ret : memLoad m (S+48#64) 64=c.ret
  r14 : memLoad m (S+40#64) 64=word c.args 14
  r13 : memLoad m (S+32#64) 64=word c.args 13
  r12 : memLoad m (S+24#64) 64=word c.args 12
  rbp : memLoad m (S+16#64) 64=word c.args 5
  rbx : memLoad m (S+8#64) 64=word c.args 3

attribute [local irreducible] X86Proofs.memStore

/-- The callback saves the five callee-saved registers used for the cookie,
the source spans and the two memcpy lengths. Slot zero is available for
either memcpy return link. -/
theorem snWriteEnter {c : Call} {S} (sp : c.rsp=S+48#64) (room : Region c.mem S 56)
    (file : FileAccess c.mem (word c.args 7)) (apart : Apart c.mem S 48 (word c.args 7) 232)
    (s : List (Frame KernelData)) :
    ∃ v, (snAt 0 Fn.sn_write.b0 c.args c.mem s).blockStep image=.next (snAt 1 Fn.sn_write.b1 v (snSaved c S) s) ∧
      SnRegisters c S (field c.mem (word c.args 7) 152 64) v ∧ word v 7=word c.args 7 ∧
      word v 6=field c.mem (word c.args 7) 56 64 ∧ SnSlots c S (snSaved c S) ∧
      KeptBytes c.mem (snSaved c S) [(S,48)] := by
  have scratch : Region c.mem S 48 := by simpa using room.sub 0 48 (by decide) (by decide)
  have kept : KeptBytes c.mem (snSaved c S) [(S,48)] := by unfold snSaved; kept_chain scratch
  have fetch (a : Nat) (fit : a+8≤232) : Readable (snSaved c S) (word c.args 7+BitVec.ofNat 64 a) 8 ∧
      memLoad (snSaved c S) (word c.args 7+BitVec.ofNat 64 a) 64=field c.mem (word c.args 7) a 64 := by
    have rd := file.readAt a 8 fit (by decide)
    refine ⟨kept.readable rd,kept.load rd.1 ?_⟩
    intro q h; obtain rfl := List.mem_singleton.mp h
    exact (file.apartFrame apart a 8 fit (by decide)).symm
  obtain ⟨rc,lc⟩ := fetch 152 (by decide)
  obtain ⟨rb,lb⟩ := fetch 56 (by decide)
  have g4 : c.args[4].get 64=S+48#64 := sp
  have orig : memLoad c.mem (S+48#64) 64=c.ret := by unfold Call.ret; rw [sp]
  have slots : SnSlots c S (snSaved c S) := by
    unfold snSaved; constructor <;> scan_simp [room.skipL,room.hitL,orig]
  refine ⟨?_,?step,?post⟩
  case step =>
    rw [Thread.blockStep_enter lookupSnWrite,Fn.sn_write.b0_eval]
    unfold snSaved word at rc rb lc lb ⊢
    scan_simp [g4,room.wrL,rc,rb,lc,lb,Thread.enter_of_func lookupSnWrite,Fn.sn_write.ir]; rfl
  case post => exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,slots,kept⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

import ProvableZdr.Llama2c.Musl.Fmt.Print.VsnprintfZero

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

abbrev vsnprintfPC := 0x4102ac#64
abbrev vsnprintfChildFrame : Frame KernelData := .call "vsnprintf" 5 (some ⟨64,vsnprintfPC⟩)

private theorem afterVfprintf : place_vsnprintf.pc Fn.vsnprintf.code 26=vsnprintfPC := by decide +kernel
private theorem callbackInsn : place_vsnprintf.pc Fn.vsnprintf.code 16=0x410270#64 := by decide +kernel
private theorem tableInsn : place_vsnprintf.pc Fn.vsnprintf.code 21=0x41028b#64 := by decide +kernel
private theorem callbackDisp : place_vsnprintf.rel32 Fn.vsnprintf.code 0=0xffffff1b#32 := by decide +kernel
private theorem tableDisp : place_vsnprintf.rel32 Fn.vsnprintf.code 1=0x35f6#32 := by decide +kernel

abbrev snFileHeader (m : KernelData) (B dst : BitVec 64) :=
  memStore (memStore (memStore (memStore m (B+840#64) 2147483646#64)
    (B+832#64) dst) (B+920#64) 0x410192#64) (B+936#64) (B+830#64)
abbrev snFileLink (m : KernelData) (B dst : BitVec 64) :=
  memStore (memStore (memStore (snFileHeader m B dst) (B+988#64) (-1#64)) (B+1000#64) (B+832#64))
    (B+808#64) vsnprintfPC

structure SnFileChild (d : Call) (B : BitVec 64) (m : KernelData) (inner : Call) : Prop where
  memory : inner.mem=snFileLink m B (word d.args 7)
  sp : inner.rsp=B+808#64
  file : word inner.args 7=stringFile B
  fmt : word inner.args 6=word d.args 2
  va : word inner.args 2=word d.args 1
  saved : CalleeSavedKept d.args inner.args
  df : inner.args[22]=d.args[22]

/-- Set FILE.write to sn_write, link its cookie, load lock and lbf from
the frozen image, and call vfprintf with the initialized transient FILE. -/
theorem stringFileCall {d B m v} (live : SnInitRegs d B v) (fr : Region m B 1328)
    (table : TableAt m lockAndLbf [(B,1320)]) (s : List (Frame KernelData)) :
    ∃ inner, SnFileChild d B m inner ∧ (vsnprintfAt 4 Fn.vsnprintf.b4 v m s).blockStep image=
      .ofOption (Thread.enterFn image "vfprintf" inner.args inner.mem (vsnprintfChildFrame::s)) := by
  have scratch : Region m B 1320 := by simpa using fr.sub 0 1320 (by decide) (by decide)
  let dst := word d.args 7
  have kept : KeptBytes m (snFileHeader m B dst) [(B,1320)] := by unfold snFileHeader; kept_chain scratch
  have rr : Readable (snFileHeader m B dst) lockAndLbf.addr 8 := kept.readable table.readable
  have read : memLoad (snFileHeader m B dst) lockAndLbf.addr 64=(-1#64) := by
    rw [kept.load (n:=64) table.readable.1 table.apart]; exact table.load.trans lockAndLbf_value
  have sp : v[4].get 64=B+816#64 := live.sp
  have count : v[6].get 64=2147483646#64 := live.remaining
  have dest : v[8].get 64=dst := live.dest
  refine ⟨⟨?_,snFileLink m B dst⟩,?child,?edge⟩
  case edge =>
    rw [Thread.blockStep_enter lookupVsnprintf,Fn.vsnprintf.b4_eval]
    unfold snFileHeader at rr read
    change Readable _ 0x413888#64 8 at rr
    change memLoad _ 0x413888#64 64=18446744073709551615#64 at read
    scan_simp [sp,count,dest,fr.wrL,callbackInsn,tableInsn,callbackDisp,tableDisp,BitVec.reduceSignExtend,
      afterVfprintf,rr,read,snFileLink,snFileHeader]
    rfl
  case child => exact ⟨rfl,rfl,rfl,live.fmt,live.va,live.saved,live.df⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

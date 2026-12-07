import ProvableZdr.Llama2c.Musl.Fmt.Print.VsnprintfFile
import ProvableZdr.Llama2c.Musl.Stdio.FileAccess

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio
attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad stringFileZero

structure StringFileReady (m : KernelData) (B dst : BitVec 64) : Prop where
  print : PrintFile m (stringFile B) (B+830#64) (stringCookie B) dst 2147483646
  file : FileAccess m (stringFile B)
  flags : memLoad m (stringFile B) 32=0
  mode : field m (stringFile B) 136 32=0
  wend : field m (stringFile B) 32 64=0
  link : memLoad m (B+808#64) 64=vsnprintfPC

private theorem zeroAbsolute {m B} (h : Region m (stringFile B) 232) (a : BitVec 64) (width : Nat)
    (fit : 848≤a.toNat ∧ a.toNat<1080 ∧ 8*((a.toNat-848)%8)+width≤64 ∧ width%8=0) :
    memLoad (stringFileZero m (stringFile B) 29) (B+a) width=0 := by
  have old := zeroField h (a.toNat-848) width (by omega) fit.2.2.1 fit.2.2.2
  have addr : stringFile B + BitVec.ofNat 64 (a.toNat-848)=B+a := by
    unfold stringFile
    rw [BitVec.add_assoc,←show BitVec.ofNat 64 (848+(a.toNat-848))=848#64+BitVec.ofNat 64 (a.toNat-848) from BitVec.ofNat_add ..,
      show 848+(a.toNat-848)=a.toNat by omega,Scan.ofNat_toNat64]
  rwa [addr] at old

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
/-- All fields of the string FILE, its cookie and the guarded vfprintf
return link after the 29 zero stores and seven initialization stores. -/
theorem stringFileFields {m B} (fr : Region m B 1328) (dst : BitVec 64) :
    StringFileReady (snFileLink (stringFileZero m (stringFile B) 29) B dst) B dst := by
  let cleared := stringFileZero m (stringFile B) 29
  let ready := snFileLink cleared B dst
  have file : Region m (stringFile B) 232 := fr.sub 848 232 (by decide) (by decide)
  have kept := zeroFrame file (show 29≤29 by decide)
  have window : Region cleared B 1328 := fr.ofSpace kept.space
  have same : Memory.space ready=Memory.space m := by
    unfold ready snFileLink snFileHeader
    simpa only [space_memStore] using kept.space
  have final := fr.ofSpace same
  have header := file.ofSpace same
  have pair : memLoad ready (B+988#64) 64=(-1#64) := by
    unfold ready snFileLink snFileHeader
    scan_simp [window.skipL,window.hitL]
  have lower : memLoad ready (B+988#64) 32=(-1#32) := by
    have eq := extractLsb'_memLoad ready (B+988#64) (n:=64) 0 32 (by decide) (by decide) (by decide)
    rw [pair] at eq; simpa using eq.symm
  have upper : memLoad ready (B+992#64) 32=(-1#32) := by
    have eq := extractLsb'_memLoad ready (B+988#64) (n:=64) 32 32 (by decide) (by decide) (by decide)
    rw [pair] at eq
    change (-1#32)=memLoad ready (B+988#64+4#64) 32 at eq
    simpa only [Scan.add_add_lit,BitVec.reduceAdd] using eq.symm
  have was (a : BitVec 64) (w : Nat) (fit : 848≤a.toNat ∧ a.toNat<1080 ∧
      8*((a.toNat-848)%8)+w≤64 ∧ w%8=0) : memLoad cleared (B+a) w=0 := zeroAbsolute file a w fit
  have slot : Readable ready (stringCookie B) 16 ∧ Writable code ready (stringCookie B) 16 :=
    ⟨final.rdL rfl (by decide),final.wrL rfl (by decide)⟩
  change StringFileReady ready B dst
  refine ⟨⟨⟨header.write,header.read,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,slot,?_,?_,?_⟩,
    ⟨header.read,header.write,header.injective⟩,?_,?_,?_,?_⟩
  all_goals try simp only [field,stringFile,stringCookie,BitVec.ofNat_eq_ofNat,Scan.add_add_lit,BitVec.reduceAdd]
  all_goals first | assumption | (unfold ready snFileLink snFileHeader; scan_simp [window.skipL,window.hitL] <;> apply was <;> decide)

end ProvableZdr.Llama2c.Musl.Fmt.Print

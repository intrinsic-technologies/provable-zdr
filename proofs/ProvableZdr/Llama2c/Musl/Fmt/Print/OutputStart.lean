import ProvableZdr.Llama2c.Musl.Fmt.Print.Compare
import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitHead
import ProvableZdr.Llama2c.Img.Evals277

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- When the ordinary conversion fits the remaining room, a zero width
and no alignment or zero-padding flags select the prefix writer. -/
theorem outputStart {v m B f n total} (fr : Region m B 336)
    (bp : v[5].get 64=B+320#64) (width : v[11].get 64=0#64) (flags : v[13].get 64=0#64)
    (count : memLoad m (B+112#64) 32=u32 total) (room : memLoad m (B+128#64) 32=u32 (intMax-n))
    (fits : n+total≤intMax) (file : memLoad m (B+144#64) 64=f) (rd : Readable m f 1)
    (clear : memLoad m f 8 &&& 32#8=0#8) :
    Walk (16+(16+(16+(16+0)))) (block 155 Fn.printf_core.b155 v m) 538 Fn.printf_core.b538
      (fun w m' => LoopRegs v w ∧ m'=m ∧ w[3]=v[3] ∧ w[8]=v[8] ∧ w[9]=v[9] ∧
        w[10]=v[10] ∧ w[11]=v[11] ∧ w[13]=v[13] ∧ w[14]=v[14] ∧ word w 15=u64 total) := by
  have ft : total≤intMax := by omega
  have fr' : intMax-n≤intMax := by omega
  have wide := widenCount ft
  have roomOk : ¬(u32 (intMax-n)).toInt < (u32 total).toInt := by
    rw [signed32 fr',signed32 ft]; change ¬((intMax-n : Nat) : Int) < total; omega
  have choose : (if decide ((u32 total).toInt≤0)=true then 0#32 else u32 total) = u32 total := by
    by_cases z : total=0
    · subst total; decide
    · have positive : ¬(u32 total).toInt ≤ 0 := by
        rw [signed32 ft]; change ¬(total : Int)≤0; omega
      simp [positive]
  have zeroLe : (u32 0 == u32 total || decide ((u32 0).toInt < (u32 total).toInt))=true := by
    have t := countLE (a:=0) (b:=total) (by decide) ft
    simpa using t
  emit_step Fn.printf_core.b155_eval [bp,fr.rdL,width,count,room,choose,roomOk,wide]
  emit_step Fn.printf_core.b156_eval [flags]
  emit_step Fn.printf_core.b157_eval [width,narrowCount,zeroLe]
  emit_step Fn.printf_core.b158_eval [bp,fr.rdL,file,rd,clear]
  exact Walk.here ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print

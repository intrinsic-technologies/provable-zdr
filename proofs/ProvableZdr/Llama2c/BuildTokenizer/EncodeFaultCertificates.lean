import ProvableZdr.Llama2c.BuildTokenizer.EncodeFaultTimers
import ProvableZdr.Llama2c.BuildTokenizer.StoreCertificates

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.encode

theorem faultProcessAfterTimers {m k tid} (h : FaultProcess m tid) (elapsed : TimersExpired m k) :
    FaultProcess k tid := by
  induction elapsed with
  | refl => exact h
  | expire time _ _ _ _ ih =>
    obtain ⟨task,proc,alone,exit,fatal⟩ := h
    exact ih ⟨task,proc,alone.expired _ _ _ time,exit,fatal⟩

private theorem certifyNull {m tid reg} (site : NullStore)
    (operand : ∀ u, FaultAt site.pc reg u → site.form.facts Img.instrs.knows u)
    (process : FaultProcess m tid) (low : VectorNull.LowPages (Memory.space m)) :
    CertifyAfterTimers Img.instrs.knows tid site.pc reg m := by
  intro u elapsed atSite task
  have space : Memory.space u.cursor.store = Memory.space m := congrArg (·.getD {}) elapsed.memory.1
  exact site.thread atSite.pcAt (operand u atSite) atSite.stuck atSite.page task.current
    (faultProcessAfterTimers process elapsed) (space ▸ low)

theorem sortedCertificateWithTimers {m tid} (process : FaultProcess m tid)
    (low : VectorNull.LowPages (Memory.space m)) :
    CertifyAfterTimers Img.instrs.knows tid 0x404a04 2 m :=
  certifyNull .sorted (fun _ h => h.base) process low

theorem bosCertificateWithTimers {m tid} (count : BitVec 64) (process : FaultProcess m tid)
    (low : VectorNull.LowPages (Memory.space m)) :
    CertifyAfterTimers Img.instrs.knows tid 0x404817 5 (memStore m count (1:BitVec 32)) :=
  let kept := KeptBytes.store m count (1:BitVec 32)
  certifyNull .bos (fun _ h => h.base) (process.kept kept) (kept.space ▸ low)

theorem scratchCertificateWithTimers {m tid} (process : FaultProcess m tid)
    (low : VectorNull.LowPages (Memory.space m)) :
    CertifyAfterTimers Img.instrs.knows tid 0x4048fe 2 m :=
  certifyNull .scratch (fun _ h => h.base) process low

end ProvableZdr.Llama2c.BuildTokenizer.Encode

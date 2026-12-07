import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitWrappers
import ProvableZdr.Llama2c.Musl.Fmt.Print.FlushClear

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio Stdio.Vfprintf

/-- Success of the public stderr formatter carries the exact result across
the final 80-byte-buffer flush. B supplies the temporary FILE, tty and
scratch geometry at the real __stdio_write activation. -/
theorem fixedDiagnosticSuccess {w t B} {values : List ArgVal} {s : Session}
    {a : FormatContext (drySpec t) (emitSpec (fileSink s) w t)} {o rs}
    (room : TempRoom B a) (post : TempPost a o rs) (success : word o.values 0≠0xffffffff)
    (fits : (renderTemplate t values).length<2^31) (entry : FileRep a.caller.mem (stream a.caller) .stderr)
    (bind : ∀ d checked actual, TempAt a d checked actual →
      (a.render actual).caller=actual ∧ (a.render actual).values=values)
    (geometry : ∀ d checked actual, TempAt a d checked actual → ∀ mid before,
      (emitSpec (fileSink s) w t).post (a.render actual) mid before → ∀ (act : WriteRequest.Activation) after_ tail,
      FlushAt a.caller mid act.caller → act.fd=2 → WriteRequest.Ready act → WriteRequest.Post act after_ tail →
      rs=before++tail → (∃ tty, mid.store.tty? s.pty=some tty) ∧ act.tty=s.pty ∧
        (scratchBuffer a.caller).toNat+80≤Memory.userLimit ∧
        Apart mid.store (coreSlot a.caller) 8 (scratchBuffer a.caller) 80) :
    FileFormatResult (fileSink s) t values (stream a.caller) a.caller o := by
  obtain ⟨abi,_,_,d,checked,core,mid,before,act,after_,tail,at_,written,sub,fd,sent,log,_,_,store,rv,_,win,_,ready,_,tls⟩ := post
  have ok : memLoad (unbuffer a.caller after_.store) (stream a.caller) 32 &&& 32=0 := by
    by_cases h : memLoad (unbuffer a.caller after_.store) (stream a.caller) 32 &&& 32=0
    · exact h
    · exact (success (by rw [rv,status,ite_eq_right h]; rfl)).elim
  have good : field after_.store (stream a.caller) 40 64≠0 := by
    intro z; apply success; rw [rv,status,ite_eq_left ok,flushValue,ite_eq_left z]; rfl
  have flush := (room.output d checked core at_).2.2 mid before written
  obtain ⟨caller,vs⟩ := bind d checked core at_
  have fmt := (emitted caller at_.2.2.2.2.1.file vs written (clearBeforeFlush sub ready sent flush.file flush.linkApart tls good ok)).1
  obtain ⟨_,bytes,count⟩ := fmt
  obtain ⟨⟨_,seen⟩,target,low,apart⟩ := geometry d checked core at_ mid before written act after_ tail sub fd ready sent log
  have pre := tempPrefix s at_ room entry
  have last := flushSink sub win flush.file flush.linkApart low apart ready sent target seen good
  refine ⟨abi,?_,?_⟩
  · rw [store]; simpa using (fileSink s).append ((fileSink s).append pre bytes) last
  · rw [rv,status,ite_eq_left ok,flushValue,ite_eq_right good,count]; bv_omega

end ProvableZdr.Llama2c.Musl.Fmt.Print

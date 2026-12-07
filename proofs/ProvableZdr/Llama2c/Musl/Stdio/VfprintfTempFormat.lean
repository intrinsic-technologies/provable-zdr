import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempRun
import ProvableZdr.Llama2c.Musl.Stdio.WriteSource

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- Logical stream contents in the release model. Stdout and stderr share
the launch tty. Each stream also owns the bytes still pending in its FILE. -/
def streamContents (s : Session) (p : Ptr) (m : KernelData) : List UInt8 :=
  ((m.tty? s.pty).map (·.output)).getD [] ++
    WriteRequest.chunk m ⟨(field m p 56 64).toNat,pending m p⟩

def fileSink (s : Session) : Fmt.FileSink where
  Emits p bytes before after_ := streamContents s p after_=streamContents s p before++bytes
  nil _ _ := (List.append_nil _).symm
  append first next := by rw [next,first,List.append_assoc]

namespace Vfprintf

/-- The final writer on the same public return and transcript, after a
successful emitting pass. -/
def RenderedAt (c : Call) (o mid : Out) (rs before : List (KernelState × Decision)) : Prop :=
  ∃ (w : WriteRequest.Activation) (after_ : Out) (tail : List (KernelState × Decision)),
    FlushAt c mid w.caller ∧ w.fd=2 ∧ WriteRequest.Post w after_ tail ∧ rs=before++tail ∧
    o.store=restored c (unbuffer c after_.store) ∧ word o.values 0=((word mid.values 0).setWidth 32).setWidth 64 ∧
    (word mid.values 0).setWidth 32≠0xffffffff ∧ field after_.store (stream c) 40 64≠0 ∧
    (memLoad (unbuffer c after_.store) (stream c) 32 &&& 32)=0

/-- When the emitting formatter succeeds and its final flush succeeds, the
stderr diagnostic has the same finite template bytes and count as its core. -/
theorem tempFormat {dry body} {a : FormatContext dry body} {o rs}
    (sink : Fmt.FileSink) (template : Formats.PrintTemplate) (values : List Fmt.ArgVal)
    (post : TempPost a o rs) (success : word o.values 0≠0xffffffff) (fits : (Fmt.renderTemplate template values).length<2^31)
    (prefix_ : ∀ d checked actual, TempAt a d checked actual → sink.Emits (stream a.caller) [] a.caller.mem actual.mem)
    (render : ∀ d checked actual, TempAt a d checked actual → ∀ mid before, body.post (a.render actual) mid before →
      RenderedAt a.caller o mid rs before → Fmt.FileFormatResult sink template values (stream a.caller) actual mid)
    (flush : ∀ d checked actual, TempAt a d checked actual → ∀ mid before, body.post (a.render actual) mid before →
      ∀ (w : WriteRequest.Activation) after_ tail, FlushAt a.caller mid w.caller → w.fd=2 → WriteRequest.Post w after_ tail →
        rs=before++tail → o.store=restored a.caller (unbuffer a.caller after_.store) →
        TemporaryWindow a.caller w.caller.mem → WriteRequest.Ready w → FlushFrame a.caller w mid.store →
        (∀ q∈WriteRequest.errnoRanges w.caller, Apart w.caller.mem (stream a.caller) fileBytes q.1 q.2) →
        field after_.store (stream a.caller) 40 64≠0 → (memLoad (unbuffer a.caller after_.store) (stream a.caller) 32 &&& 32)=0 →
        sink.Emits (stream a.caller) [] mid.store o.store) :
    Fmt.FileFormatResult sink template values (stream a.caller) a.caller o := by
  obtain ⟨ret,_,_,d,checked,actual,mid,before,w,after_,tail,at_,core,called,fd,wrote,log,_,_,store,rv,_,win,_,ready,frame_,tls⟩ := post
  have clear : (memLoad (unbuffer a.caller after_.store) (stream a.caller) 32 &&& 32)=0 := by
    by_cases h : (memLoad (unbuffer a.caller after_.store) (stream a.caller) 32 &&& 32)=0
    · exact h
    · exact (success (by rw [rv,status,ite_eq_right h]; rfl)).elim
  have sent : field after_.store (stream a.caller) 40 64≠0 := by
    intro z; apply success; rw [rv,status,ite_eq_left clear,flushValue,ite_eq_left z]; rfl
  have result := rv
  rw [status,ite_eq_left clear,flushValue,ite_eq_right sent] at result
  have good : (word mid.values 0).setWidth 32≠0xffffffff := by intro neg; apply success; rw [result,neg]; rfl
  have done_ : RenderedAt a.caller o mid rs before := ⟨w,after_,tail,called,fd,wrote,log,store,result,good,sent,clear⟩
  obtain ⟨_,bytes,count⟩ := render d checked actual at_ mid before core done_
  have kept := flush d checked actual at_ mid before core w after_ tail called fd wrote log store win ready frame_ tls sent clear
  refine ⟨ret,?_,?_⟩
  · simpa using sink.append (sink.append (prefix_ d checked actual at_) bytes) kept
  · rw [rv,status,ite_eq_left clear,flushValue,ite_eq_right sent,count]; bv_omega

end Vfprintf
end ProvableZdr.Llama2c.Musl.Stdio

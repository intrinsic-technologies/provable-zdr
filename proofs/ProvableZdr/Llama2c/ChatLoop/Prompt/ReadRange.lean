import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadResult

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio

def outputWrites (c : Call) : List UInt8 → List Range
  | [] => Fgets.blankBytes c
  | _::tail => Fgets.lineWrites c tail.length

/-- Geometry for a byte range kept across the public fgets, its nested __uflow
    and reader, and the final copies to the caller's prompt buffer. -/
structure KeepRange (a : Fgets.Prompt) (body : List UInt8) (p : Musl.Stdio.Ptr) (n : Nat) : Prop where
  stack : ∀ w∈StackWords.ranges a.caller (Fgets.allSpills a.caller), Apart a.caller.mem p n w.1 w.2
  nested : ∀ inner, Fgets.Child a.caller inner → Uflow.Keeps ⟨inner,a.op body⟩ p n
  output : ∀ w∈outputWrites a.caller body, Apart a.caller.mem p n w.1 w.2

theorem keptLoad {a : Fgets.Prompt} {body p o rs bits} (geometry : KeepRange a body p (bits/8))
    (low : p.toNat+bits/8≤Memory.userLimit) (pre : (Fgets.promptSpec body).pre a a.caller.args a.caller.mem)
    (post : (Fgets.promptSpec body).post a o rs) : memLoad o.store p bits=memLoad a.caller.mem p bits := by
  have middle {inner mid} (child : Fgets.Child a.caller inner) (ready : Uflow.Ready ⟨inner,a.op body⟩)
      (returned : Uflow.Post ⟨inner,a.op body⟩ mid rs) (frame : KeptBytes mid.store o.store (outputWrites a.caller body)) :
      memLoad o.store p bits=memLoad a.caller.mem p bits := by
    have view := child.space ready returned
    have top := frame.load (n:=bits) low (fun w hw => Apart.of_space' view (geometry.output w hw))
    have midWord := (returned.boundary ready).2.2 p bits low (geometry.nested inner child)
    have first := (Fgets.called_frame a.caller).load (n:=bits) low geometry.stack
    rw [child.mem] at midWord
    exact top.trans (midWord.trans first)
  cases body with
  | nil =>
    obtain ⟨_,_,_,_,inner,mid,child,returned,frame⟩ := post
    exact middle child (pre.2.2.2.2 inner child).ready returned frame
  | cons h tail =>
    obtain ⟨inner,mid,child,returned,r⟩ := post
    exact middle child ((pre.2.2.2.2.2.2 inner child).1.ready) returned r.frame

theorem KeepRange.byte {a body p n i} (g : KeepRange a body p n)
    (low : p.toNat+n≤Memory.userLimit) (hi : i<n) : KeepRange a body (p+BitVec.ofNat 64 i) 1 := by
  have pos := toNat_add_ofNat low hi
  have sub {m q k} (sep : Apart m p n q k) : Apart m (p+BitVec.ofNat 64 i) 1 q k :=
    (sep.symm.sub low (by omega) (by omega)).symm
  refine ⟨fun r hr => sub (g.stack r hr),fun inner child => ?_,fun r hr => sub (g.output r hr)⟩
  have nested := g.nested inner child
  exact ⟨fun r hr => sub (nested.outer r hr),
    fun v m after_ c reader r hr => sub (nested.inner v m after_ c reader r hr)⟩

/-- A fitting fgets preserves a disjoint C string through its terminating NUL. -/
theorem keptText {a : Fgets.Prompt} {body p text o rs} (src : CString a.caller.mem p text)
    (layout : KeepRange a body p (text.length+1))
    (pre : (Fgets.promptSpec body).pre a a.caller.args a.caller.mem)
    (post : (Fgets.promptSpec body).post a o rs) : CString o.store p text := by
  refine ⟨src.1,⟨src.2.1.1,Accessible.of_space' (promptSpace pre post) src.2.1.2⟩,?_⟩
  intro i hi
  have bound : i≤text.length := by simp at hi; omega
  have pos := toNat_add_ofNat src.2.1.1 (show i<text.length+1 by omega)
  exact (keptLoad (bits:=8) (layout.byte src.2.1.1 (by omega : i<text.length+1)) (by have := src.2.1.1; rw [pos]; omega) pre post).trans (src.2.2 i hi)

end ProvableZdr.Llama2c.ChatLoop.Guide

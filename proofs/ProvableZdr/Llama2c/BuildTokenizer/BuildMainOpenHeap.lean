import ProvableZdr.Llama2c.BuildTokenizer.BuildMainBytes
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainCaller

import ProvableZdr.Llama2c.BuildTokenizer.BuildReadWindow

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout openKeep openStaticKeep)
set_option maxRecDepth 5000

/-- Only the static FILE ranges are needed from the old keep list. The new
    areas requested by fopen are proved inside the original main stack. -/
private theorem openKeptRange {d : Call} {R : Ptr} (sp : d.rsp=R-1056) {x}
    (member : x∈openKeep d 1112) : x∈openStaticKeep ∨ InWindow R 32712 56 (keepRange x) := by
  rcases List.mem_append.mp member with older | inner
  · rcases List.mem_append.mp older with both | words
    · rcases List.mem_append.mp both with fixed | window
      · exact .inl fixed
      · obtain rfl := List.mem_singleton.mp window
        exact .inr ⟨1056,by decide,by change 1112≤1056+56; decide,sp⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp words; have small := List.mem_range.mp hi
      right; refine ⟨1056+8*i,by omega,by dsimp only; omega,?_⟩
      rw [sp,BitVec.ofNat_add]; bv_omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp inner; have small := List.mem_range.mp hi
    right; refine ⟨1056+(48+8*i),by omega,by change 8≤_; omega,?_⟩
    change d.rsp-BitVec.ofNat 64 (48+8*i)=_
    rw [sp,BitVec.ofNat_add 1056]; bv_omega

/-- Rebase either stdio activation at the builder's shared call slot.
    Its retained ranges come from main or are newly covered stack intervals. -/
theorem mainNestedHeap {outer d : Call} {E H tp keep newKeep depth}
    (sp : d.rsp=outer.rsp-1056) (layout : StdioLayout E tp outer.rsp 32712 56)
    (here : HeapHere E H tp keep d.mem outer.rsp 32712 56) (fit : 1056+depth≤32712)
    (ranges : ∀ x∈newKeep, x∈keep ∨ InWindow outer.rsp 32712 56 (keepRange x))
    {live : Range} (owned : live∈H.allocs) :
    StdioLayout E tp d.rsp depth 1112 ∧ HeapHere E H tp newKeep d.mem d.rsp depth 1112 := by
  have win := here.window
  have low := win.low
  have high := win.high
  have at_ : d.rsp.toNat=outer.rsp.toNat-1056 := by rw [sp]; exact win.at_ (by decide : 1056≤32712)
  have base : d.rsp-BitVec.ofNat 64 depth=outer.rsp-BitVec.ofNat 64 (1056+depth) := by rw [sp,BitVec.ofNat_add]; bv_omega
  have within_ : InWindow outer.rsp 32712 56 (windowRange d.rsp depth 1112) :=
    ⟨1056+depth,fit,by change depth+1112≤(1056+depth)+56; omega,base⟩
  obtain ⟨geo,child⟩ := mainNestedWindow sp layout win fit
  have tpOut : Outside d.rsp depth 1112 tp 8 := by
    obtain ⟨lim,left|right⟩ := here.tpOut <;> refine ⟨lim,?_⟩ <;> rw [at_] <;> omega
  refine ⟨geo,child,here.inv,here.sys,here.errno,tpOut,HeapHere.offWindow here.stackOff win within_,
    here.tpOff,here.errnoOff,fun z => (initOfAlloc here.inv owned z).elim,?_,?_⟩
  · intro x hx; rcases ranges x hx with fixed | local_
    · exact here.keepOff _ fixed
    have off := HeapHere.offWindow here.stackOff win local_
    have errno := layout.errnoOut
    have subx := HeapHere.within win local_
    have num : NumDisjoint (errnoAddr tp,4) (windowRange outer.rsp 32712 56) := by
      unfold NumDisjoint; dsimp only; rw [win.base]; rcases errno.2 with left|right <;> omega
    exact ⟨fun r hr => (off.regions r hr).symm,keepRange_apart off.ctx.symm,
      keepRange_apart (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ subx num).symm⟩
  · intro x hx; rcases ranges x hx with fixed | local_
    · exact here.keepMapped _ fixed
    obtain ⟨k,hk,hn,eq⟩ := local_
    change x.1 = _ at eq
    rw [eq]; exact win.readAt hk hn

/-- Rebase on the real fopen RSP, retaining every save made by fopen and
    __fdopen. This also establishes the 1,120-byte window used by their
    allocation and the 1,112-byte caller range up to the original launch RSP. -/
theorem mainOpenHeap {outer : Call} {v m w E H tp keep}
    (r : word v 4=outer.rsp-1048)
    (args : BytePieces.OpenArgs v w) (layout : StdioLayout E tp outer.rsp 32712 56)
    (here : HeapHere E H tp keep (BytePieces.openedMem v m) outer.rsp 32712 56)
    (static : ∀ x∈openStaticKeep, x∈keep) {live : Range} (owned : live∈H.allocs) :
    let d := openCtx v w m
    StdioLayout E tp d.rsp 1120 1112 ∧ HeapHere E H tp (openKeep d 1112) d.mem d.rsp 1120 1112 := by
  let d := openCtx v w m
  have sp : d.rsp=outer.rsp-1056 := by
    change word w 4=_; rw [args.stack]; unfold slot
    rw [r]; bv_omega
  apply mainNestedHeap sp layout here (by decide) _ owned
  intro x hx
  exact (openKeptRange sp hx).imp (static x) id

end ProvableZdr.Llama2c.BuildTokenizer.Build

import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Symbol
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureWalk

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Any closure with unrestricted reachability and no neutral or epilogue blocks
    projects `BlockAllowed` directly to `StartLive`. -/
theorem BlockAllowed.startLive {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {layout : AllocatorLayout G} {t : Thread KernelData}
    (h : BlockAllowed layout t)
    (reach : layout.reach t.fn t.label)
    (noNeut : ¬ layout.isNeutral t.fn t.label)
    (noEp : ∀ fpOff fpDelta, ¬ layout.isEpilogue t.fn t.label fpOff fpDelta) :
    StartLive G t := by
  intro e found
  rcases (h reach e found).2 with live | neut | ⟨fpOff, fpDelta, ep⟩
  · exact live
  · exact (noNeut neut).elim
  · exact (noEp fpOff fpDelta ep).elim

/-- Specialization of `BlockAllowed.startLive` for the default allocator layout,
    whose reachability is `True` and neutral/epilogue predicates are `False`. -/
theorem BlockAllowed.startLive_allocator {t : Thread KernelData}
    (h : BlockAllowed imageLayout t) : StartLive ProvableZdr.Llama2c.Img.instrs t :=
  BlockAllowed.startLive h trivial id fun _ _ => id

end ProvableZdr.Mallocng.ScratchDepth.Interior

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Img

private def Progress (t : Thread KernelData) :=
  ∀ F, image.func t.fn = some F → t.index + 1 < (F.counts t.label).length → t.step image ≠ .stuck

private theorem progress {i : Invocation} {source t s root n acc} (shift : Shifted source t)
    (tail : i.Suffix n acc source) (rel : ThreadAt instrs root t s) (mem : imageLayout.member t.fn) : Progress t := by
  have loc := cursor_local (shift.boundary rel) (shift.member mem)
  intro F fn more
  cases tail with
  | stop term =>
    obtain ⟨o,ret⟩ := i.returned term
    obtain ⟨_,G,found,last,_⟩ := shift.returned loc ret
    rw [fn] at found; cases found
    exact (last more).elim
  | step inst _ =>
    obtain ⟨_,next,_⟩ := shift.next loc inst
    rw [next]; intro h; contradiction
  | call _ _ inst site _ _ _ =>
    rw [shift.syscall (shift.boundary rel) inst site]
    intro h; contradiction

private theorem valid {t s root} (rel : ThreadAt instrs root t s) (cert : Symbol t.fn)
    (live : StartLive instrs t) (progress : Progress t) : (requirement s.RIP).holds s := by
  obtain ⟨fn,label,index,⟨v,body,k⟩,stack⟩ := t
  obtain ⟨e,found,⟨whole,registered⟩,is,_,loc,bodyEq,counts,lock,pc,atRegs,_⟩ := rel
  dsimp only at *
  have guards := ((cert.guards _ found _ _ registered) (live _ found)).drop index
  rw [loc] at guards
  change Guarded is at guards
  rw [pc]
  cases lock with
  | last | kernel => cases guards with | last ordinary => simp only [InstrsOn.address,ordinary]; trivial
  | @cons _ _ map addr bytes ops tail native _ _ =>
    have guarded : GuardedOp map addr ops := by cases guards with | cons h _ => exact h
    simp only [InstrsOn.block] at bodyEq
    subst body
    have len := congrArg List.length counts
    simp only [List.length_drop,InstrsOn.counts,List.length_cons] at len
    have positive := List.length_pos_iff.mpr tail.counts_ne_nil
    have more : index + 1 < (e.func.counts label).length := by omega
    have count : (e.func.counts label)[index] = ops.length := by
      have head := congrArg List.head? counts
      simp only [List.head?_drop,InstrsOn.counts,List.head?_cons] at head
      rw [List.getElem?_eq_getElem (by omega)] at head
      exact Option.some.inj head
    have func := Image.func_of_entry found
    have advances := progress _ func more
    rw [Thread.step_inside (t := ⟨fn,label,index,⟨v,ops.append tail.block,k⟩,stack⟩) func more] at advances
    simp only [Cursor.advance] at advances
    rw [count,Block.advance_append] at advances
    cases ran : ops.eval (dialect image.code) v k with
    | none => rw [ran] at advances; exact (advances rfl).elim
    | some pair => exact guarded s atRegs ran

/-- A physical run at an allocator prefix, including its matching RET, decodes
    at the actual PC. The native success guard supplies any locked operand. -/
theorem observed {i : Invocation} {x y input events} {l : Launch} (state : WalkState i x)
    (symbols : ∀ (t : Thread KernelData), Running x i.tid t → t.fn ∈ allocatorNames → Symbol t.fn)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y events) : Observed l x.machine (.run input) := by
  cases state with
  | user ag run only facts shift tail active callers =>
    obtain ⟨_,_,_,_,_,_,member,_⟩ := active
    have cert := symbols _ run member
    have rel := (running_relation ag run).boundary
    obtain ⟨e,found,pc⟩ := rel.rip
    have check : checkedPC x.machine.RIP = true := pc ▸ cert.pc found _
    have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
    have bytes := fetch ag run bounds.1 bounds.2
    have ok := valid rel cert (BlockAllowed.startLive_allocator (i.usable shift rel tail member)) (progress shift tail rel member)
    refine ⟨by simp [callAt],?_⟩
    intro q hq
    simp only [decodeAt,List.mem_singleton] at hq
    subst q
    exact decoded rfl bytes check ok
  | pending _ _ call _ _ _ _ =>
    have choices := call.pending.any (K := instrs.knows) call.agrees (.run input)
    rcases choices with reject | ⟨bad,_⟩ | ⟨_,bad⟩ | ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩ <;>
      first | contradiction | (rw [go] at reject; contradiction)

def InteriorObserved (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData)) :=
  ∀ {now x y input events}, AllocatorInterior l instrs entry start stack now x →
    (linuxUserVM image instrs.knows).step x (.run input) = .next y events → Observed l x.machine (.run input)

theorem ofWalk {l entry start stack} (symbols : ∀ f ∈ allocatorNames, Symbol f)
    (walk : Walked l entry start stack) : InteriorObserved l entry start stack := by
  obtain ⟨i,_,_,_,states⟩ := walk
  intro now x y input events inside go
  exact observed (states inside).1 (fun t _ mem => symbols t.fn mem) go

theorem ofClosure {C : ClosureCertificate} {l entry start stack} (symbols : ∀ f, C.Member f → Symbol f)
    (walk : Walked l entry start stack) (pc : C.InteriorPC l entry start stack) : InteriorObserved l entry start stack := by
  obtain ⟨i,tid,_,_,states⟩ := walk
  intro now x y input events inside go
  apply observed (states inside).1 _ go
  intro t run _
  rw [tid] at run
  exact symbols _ ((pc inside).1.running run).fn

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe

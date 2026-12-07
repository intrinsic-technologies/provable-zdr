import ProvableZdr.Mallocng.Public.Fresh
import ProvableZdr.Mallocng.AllocSlot.RecursiveSpills

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word AllInjective NumDisjoint)
open AllocSlot hiding blk

/-- Actual recursive entry after block 101 stores the count, class and return address.
The caller's pointer pair, saves and live allocations are part of the same memory witness. -/
structure ColdEntry (x : ParentContext) (parent : Call) (H : HeapState)
    (sc cls count units : Nat) (outer : Call) (held : BitVec 64) : Prop where
  ancestors : Budget.MetaPrefix sc x.c.H H
  metaRoom : DataRoom parent.mem H 2
  childClass : cls = parentClass units
  parentBound : cls < 48
  parentKind : cls=15 ∨ cls=19 ∨ cls=23
  larger : sc<cls
  small : 16*units+12 < mmapThreshold
  chosen : ChosenClass (16*units+12) cls
  code : x.c.E.code = image.code
  decreases : frameBound cls < frameBound sc
  arg : word parent.args 7 = BitVec.ofNat 64 cls
  size : word parent.args 6 = BitVec.ofNat 64 (16*units+12)
  returns : parent.Returnable
  stack : SlotStack parent H
  invariant : HeapInv x.c.E parent.mem H
  injective : AllInjective parent.mem
  users : BytesKept x.m parent.mem H.allocs
  saves : SavedWords outer parent.mem
  heldSlot : H.Issued held
  unlisted : held ∉ H.metaAddrs ++ H.freeAddrs
  pair : memLoad parent.mem (word x.v 4) 128 = pairOf held
  countWord : memLoad parent.mem (word x.v 4+24) 64 = BitVec.ofNat 64 count
  classWord : memLoad parent.mem (word x.v 4+16) 32 = BitVec.ofNat 32 cls

theorem cold_entry_at {x : ParentContext} {sc d v H} (hp : HeapPre x.c x.c.call.args x.c.call.mem)
    (h : Issued x.c sc d v x.m H) (nested : 16*unitsAt x.m sc+16≤2048)
    (regs : RecursiveCallRegs x.v x.args)
    (parent : word x.v 7=BitVec.ofNat 64 (parentClass (unitsAt x.m sc)))
    (req : word x.v 6=BitVec.ofNat 64 (16*unitsAt x.m sc+12))
    (rank : frameBound (parentClass (unitsAt x.m sc))<frameBound sc)
    (sp : word x.v 4=word v 4) (dx : word x.v 2=BitVec.ofNat 64 (groupCount sc (useAt x.m sc))) :
    ColdEntry x ⟨x.args,nestedCallMem x.v x.m⟩ H sc (parentClass (unitsAt x.m sc))
      (groupCount sc (useAt x.m sc)) (unitsAt x.m sc) d (word v 5) := by
  let m := x.m
  let w := x.v
  change 16*unitsAt m sc+16 ≤ 2048 at nested
  let cls := parentClass (unitsAt m sc)
  let count := groupCount sc (useAt m sc)
  have site : RecursiveSite H m (word w 4) := sp ▸ h.site
  have inj := h.memory.inj
  have tag := site.entry inj regs
  have self (r : ProvableZdr.Llama2c.Range) : Within r r := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have pairSub : Within (word w 4,16) (recursiveWindow (word w 4)) := by
    have off : (word w 4 - 96).toNat = (word w 4).toNat - 96 := ProvableZdr.Llama2c.rsp_sub_toNat site.depth
    have floor := site.depth
    constructor <;> dsimp only [recursiveWindow] <;> omega
  obtain ⟨inv,fresh,users,saves,pair⟩ := recursiveCall_frame d w h.memory.inv inj site.window
    (sp.trans h.sp) h.stack.depth h.innerSaves (site.rd.sub pairSub.1 pairSub.2)
    (NumDisjoint.within (self _) site.inside site.ctx)
    (fun r hr => NumDisjoint.within (self _) site.inside (site.regions r hr))
    (fun f hf => NumDisjoint.within (self _) site.inside (site.statics f hf))
  have words := recursiveCall_words w m inj site.window
    (site.access (show (word w 4+24,8) ∈ recursiveWrites w by simp [recursiveWrites])).2
    (site.access (show (word w 4+16,4) ∈ recursiveWrites w by simp [recursiveWrites])).2
    (site.access (show (word w 4-8,8) ∈ recursiveWrites w by simp [recursiveWrites])).2
  have clsBound := (h.input.chosen.fits h.input.small).1
  have ancestors : Budget.MetaPrefix sc x.c.H H := .nested (usage:=useAt m sc) h.pages
    clsBound nested (.here rfl)
  have parentFacts := recursiveParent_class clsBound nested
  have parentBound : cls<48 := by
    rcases parentFacts.1 with e|e|e <;> change parentClass (unitsAt m sc)=_ at e <;> dsimp only [cls] <;> omega
  have small : 16*unitsAt m sc+12<mmapThreshold := by unfold mmapThreshold; omega
  have chosen : ChosenClass (16*unitsAt m sc+12) cls := by
    apply Or.inl
    change parentClass (unitsAt m sc)=parentClass ((16*unitsAt m sc+12+3)/16)
    congr 1; omega
  have ready := hp.room (request x.c) rfl (by
    have small := h.input.small
    unfold mmapThreshold at small
    omega)
  obtain ⟨backing,effect⟩ := (recursiveCall_kept w m).eq
  have process : (nestedCallMem w m).currentProcess?=x.c.call.mem.currentProcess? := by
    rw [effect]
    exact h.memory.frame.kernel.currentProcess
  have room := Budget.metaRoom ancestors h.input.small ready process h.memory.base
  refine ⟨ancestors,room,rfl,parentBound,parentFacts.1,parentFacts.2.1,small,chosen,hp.code,rank,(regs.word 7).trans parent,
    (regs.word 6).trans req,tag.1,tag.2,inv,fresh,users,saves,h.issued,h.unused,?_,words.1.trans dx,?_⟩
  · exact pair.trans (sp ▸ h.pair)
  · rw [words.2.1,parent]
    exact BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64) _

theorem cold_entry {x args m} (pre : parentSpec.pre x args m) :
    ∃ H sc cls count units outer held, ColdEntry x ⟨args,m⟩ H sc cls count units outer held := by
  obtain ⟨start,hp,rfl,rfl,regs⟩ := pre
  cases start with
  | mk before h nested cold path parent req rank sp dx bx _ =>
    rename_i sc d v H
    exact ⟨_,_,_,_,_,_,_,cold_entry_at hp h nested regs parent req rank sp dx⟩

end ProvableZdr.Mallocng.Malloc.Public

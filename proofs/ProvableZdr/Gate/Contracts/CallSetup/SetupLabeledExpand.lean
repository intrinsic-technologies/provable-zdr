import ProvableZdr.Gate.Contracts.CallSetup.ExpandSites
import ProvableZdr.Gate.Contracts.CallSetup.KeyEntryFrame
import ProvableZdr.Gate.Contracts.CallSetup.LoadedMap

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto LinuxUser Prelude X86 Hkdf.Spec.Program
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance expandRegionBounded (x : MemoryRegion) : Decidable x.Bounded :=
  inferInstanceAs (Decidable (x.start + x.size < userAddressLimit))

/-- The suffix is the one consumed by the measured register-path theorem.
Only the descriptor stores and DF precede that register-only suffix. -/
def ExpandCallers : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat ∈ expandOp.sites →
  ∃ (k : ExpandSite) (pre : List Edge) (first : Edge) (post : List Edge), h = pre ++ first :: post ∧ Control.selected first.before ∧
    first.before.RIP = k.start ∧ s.RIP = k.callPC ∧
    (∀ d ∈ first :: post, ∀ i, d.decision = .run i → d.before.RIP ≠ k.callPC) ∧ ExpandDescriptors k s

private theorem apart {a b : MemoryRegion} (ok : a.start+a.size ≤ b.start ∨ b.start+b.size ≤ a.start) :
    a.Disjoint b := by intro x ⟨lo,hi⟩ ⟨bot,top⟩; omega

/-- `ExpandCallers` at one history. -/
def ExpandCallersAt (h : List Edge) : Prop := ∀ {s w}, Invariant installed h s w → Control.selected s →
  s.RIP.toNat ∈ expandOp.sites →
  ∃ (k : ExpandSite) (pre : List Edge) (first : Edge) (post : List Edge), h = pre ++ first :: post ∧ Control.selected first.before ∧
    first.before.RIP = k.start ∧ s.RIP = k.callPC ∧
    (∀ d ∈ first :: post, ∀ i, d.decision = .run i → d.before.RIP ≠ k.callPC) ∧ ExpandDescriptors k s

/-- The labeled-expand setup at one history, from the caller facts at that history's states. -/
theorem callSetup_labeledExpand_at_of_callers {h} (callers : ExpandCallersAt h) : SetupAt expandOp h := by
  intro e ret w _ inv site call entry
  obtain ⟨k,pre,first,post,rfl,sel,start,finish,inside,src⟩ := callers inv (active call) site
  have m := inv.endpoint.refined.machine
  have rip : e.after.RIP.toNat = 0x20001220 := entry
  obtain ⟨di,si,dx,cx,out,num,_⟩ := expand_prefix inv k sel start finish inside call rip
  have normal : e.before.RIP ≠ 0x40659f := by rw [finish]; cases k <;> decide
  have output : CryptoImage.hkdf.output e.after = (k.output,k.outputBytes) := by
    change (if e.after.RIP.toNat = 0x20001420 then (reg e.after .r9,32) else (reg e.after .r8,reg e.after .r9)) = _
    rw [rip,out,num]; rfl
  obtain ⟨r,v,env⟩ := key_entry (im := .hkdf) m call normal src.direction (by rw [output]; cases k <;> decide)
    (by rw [output]; cases k <;> decide)
  refine ⟨trivial,expand_observation src m call finish di si dx cx num,?_⟩
  intro a obs
  obtain ⟨_,prkSize,prkRd,_,seen,length,_⟩ := obs
  have size := length.symm.trans num
  let val (g : Syntax.Reg) := congrArg BitVec.toNat (v.registers g)
  have argI := (val .rdi).trans di
  have argT := (val .rdx).trans dx
  have argO := (val .r8).trans out
  let bs := [Hpke.be 2 a.length,"HPKE-v1".toUTF8,a.suite,a.label.toUTF8,a.info]
  let p := k.cells.map (fun c => BitVec.ofNat 64 c.1)
  let ins := expandInputs p a.suite a.label a.info a.length
  have indices (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    have lim := i.isLt
    have vals : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
    rcases vals with val | val | val | val | val
    all_goals first | exact .inl (Fin.ext val) | exact .inr (.inl (Fin.ext val)) |
      exact .inr (.inr (.inl (Fin.ext val))) | exact .inr (.inr (.inr (.inl (Fin.ext val)))) |
      exact .inr (.inr (.inr (.inr (Fin.ext val))))
  have bytes (i : Fin 5) : (ins[i.val]'(show i.val < ins.size from i.isLt)).bytes = bs[i.val]'(by simpa [bs] using i.isLt) := by
    rcases indices i with rfl | rfl | rfl | rfl | rfl <;> rfl
  have addr (i : Fin 5) : (ins[i.val]'(show i.val < ins.size from i.isLt)).address = BitVec.ofNat 64 k.cells[i].1 := by
    refine Eq.trans (b := p[i.val]'i.isLt) ?_ ?_
    · rcases indices i with rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact Vector.getElem_map _ i.isLt
  have words := src.words m call finish
  have payload (i : Fin 5) : (ins[i.val]'(show i.val < ins.size from i.isLt)).bytes.size = k.cells[i].2 ∧ bytesAt e.after k.cells[i].1 (ins[i.val]'(show i.val < ins.size from i.isLt)).bytes := by
    have small := (k.bounds i).1
    apply hkdf_descriptor v (words i).1 (words i).2 (by omega) (by omega)
    rw [← dx,bytes]
    apply seen
    exact List.getElem?_eq_getElem (by simpa [bs] using i.isLt)
  have region (i : Fin 5) : (ins[i.val]'(show i.val < ins.size from i.isLt)).region = ⟨k.cells[i].1,k.cells[i].2⟩ := by
    have low := (k.bounds i).1
    simp only [Input.region,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k.cells[i].1 < 2^64 by omega),(payload i).1]
  have tb : sliceTable r ins.size = ⟨k.slices,80⟩ := by change (⟨_,16*5⟩ : MemoryRegion) = _; rw [argT]
  have key : inputRegion r a.prk = ⟨k.prk,32⟩ := by simp only [inputRegion,registerRegion,argI,prkSize]
  have wo : expandOutputRegion r a.length = ⟨k.output,k.outputBytes⟩ := by
    simp only [expandOutputRegion,registerRegion,argO,size]
  have stk : Stack.region r hkdfSha256ExpandMinStackBytes = ⟨0x4479c8-2648,2656⟩ := by
    simp only [Stack.region,env.rsp]; rfl
  refine ⟨r,v,env.ready,⟨p,?_⟩,env.footprint⟩
  change ValidExpandCall _ _ r a.prk ins a.length
  refine ⟨⟨v.direction.trans ((call_push m call).df.trans src.direction)⟩,hkdf_loaded env.image,
    BitVec.toNat_inj.mp ((congrArg BitVec.toNat v.rip).trans rip),
    ((val .rsi).trans si).trans prkSize.symm,(val .rcx).trans cx,(val .r9).trans length,?_,?_,?_,
    env.stack (by decide +kernel),?_,?_,?_⟩
  · intro _
    rw [key,← prkSize]
    exact hkdf_input env.footprint (di ▸ prkRd) (by rw [prkSize]; cases k <;> decide)
  · intro _ _ _
    rw [tb]; refine ⟨fun _ => by cases k <;> decide,?_⟩
    intro j
    let i : Fin 5 := ⟨j.val,j.isLt⟩
    let x := ins[i.val]'(show i.val < ins.size from i.isLt)
    change (tableEntry ⟨k.slices,80⟩ (2*i.val)).Word64At r.external x.address ∧
      (tableEntry ⟨k.slices,80⟩ (2*i.val+1)).Word64At r.external (BitVec.ofNat 64 x.bytes.size) ∧
      ValidInput r.external x.region x.bytes
    have ad : x.address = _ := addr i
    have sz' : x.bytes.size = _ := (payload i).1
    have rg : x.region = _ := region i
    have lim := i.isLt
    have range : 0x447b30 ≤ k.slices ∧ k.slices ≤ 0x447bb0 := by cases k <;> decide
    have pslot : k.slices+8*(2*i.val) = k.slices+16*i.val := by omega
    have lslot : k.slices+8*(2*i.val+1) = k.slices+16*i.val+8 := by omega
    rw [ad,sz',rg]
    simp only [tableEntry,pslot,lslot]
    refine ⟨v.word (words i).1 (env.bss (k.slices+16*i.val) 8 (by omega) (by omega)),
      v.word (words i).2 (env.bss (k.slices+16*i.val+8) 8 (by omega) (by omega)),?_⟩
    rw [← sz']
    exact hkdf_input env.footprint (payload i).2 (by rw [sz']; exact (k.bounds i).1)
  · intro _ _ _; rw [wo]
    exact ⟨by unfold MemoryRegion.Bounded; cases k <;> decide, v.allocated (env.bss _ _ (by cases k <;> decide) (by cases k <;> decide))⟩
  · rw [prkSize,key,stk]
    apply hkdf_stack_separation (by decide) (by decide)
    intro rr mem
    simp only [Nat.le_refl,↓reduceIte,List.mem_singleton] at mem
    subst rr; apply apart; right; cases k <;> decide
  · intro _ _ _; rw [wo,stk,tb]
    apply hkdf_write_separation (by decide) (by cases k <;> decide) (by cases k <;> decide)
    intro rr mem
    rcases List.mem_cons.mp mem with rfl | data
    · constructor <;> apply apart <;> cases k <;> decide
    · obtain ⟨x,hx,eq⟩ := Array.mem_map.mp (by simpa using data)
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hx
      subst rr; rw [region ⟨i,hi⟩]
      exact ⟨apart (k.bounds ⟨i,hi⟩).2.2,apart (k.bounds ⟨i,hi⟩).2.1⟩
  · have rb := return_pc call
    have bound : (BitVec.ofNat 64 ret).toNat = ret := Nat.mod_eq_of_lt (by omega)
    exact ⟨BitVec.ofNat 64 ret,env.returnWord call,by rw [bound]; change ret < 2^32; omega,
      hkdf_outside (by rw [bound]; omega)⟩

theorem callSetup_labeledExpand_of_callers (callers : ExpandCallers) : Setup expandOp :=
  fun {_} => callSetup_labeledExpand_at_of_callers (fun inv => callers inv)

end ProvableZdr.Gate.Proof.CallSetup

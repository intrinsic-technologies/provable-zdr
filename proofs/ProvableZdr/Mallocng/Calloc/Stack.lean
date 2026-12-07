import ProvableZdr.Mallocng.Calloc.Entry
import ProvableZdr.Llama2c.Calls.HeapHere

/-! Caller-owned words and the nested malloc stack. -/

namespace ProvableZdr.Mallocng.Calloc

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords
open ProvableZdr.Llama2c.Calls (Window InWindow)

def calleeSP (c : Call) := slot c (4 : SlotId)
def savedRanges (c : Call) : List Range := (List.finRange 5).map fun i => (slot c i,8)
def child (c : HeapCall) (u : Regs) (m : KernelData) : HeapCall :=
  {c with call := ⟨u,m⟩,keep := (c.tp,8) :: savedRanges c.call ++ c.keep}
def entrySaves (c : Call) (pc : BitVec 64) := saveList c ++ [(4,pc)]
abbrev pushed (c : Call) (pc : BitVec 64) := save c (entrySaves c pc) c.mem

theorem slot_nat {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) (i : SlotId) :
    (slot c.call i).toNat = c.call.rsp.toNat - 8*i.val :=
  ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by have := i.isLt; unfold callocScratch stackScratch; omega) hp.stack.1)

theorem slot_sub {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) (i : SlotId) (nz : i ≠ 0) :
    Within (slot c.call i,8) (scratchBase c callocScratch,callocScratch) := by
  have pos : i.val ≠ 0 := fun eq => nz (Fin.ext eq)
  exact inside hp (by have := i.isLt; unfold callocScratch stackScratch; omega) (by omega)

theorem outer_sub {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) (i : SlotId) :
    Within (slot c.call i,8) (scratchBase c callocScratch,callocScratch+8) := by
  have n := slot_nat hp i; have b := ProvableZdr.Llama2c.rsp_sub_toNat hp.stack.1; have hi := i.isLt; have lo := hp.stack.1
  unfold Within scratchBase; dsimp only; rw [n,b]; unfold callocScratch stackScratch at *; omega

theorem auxv_sub {m w w'} (h : AuxvIn w m) (sub : Within w' w) : AuxvIn w' m := by
  have apart k (d : NumDisjoint k w) := NumDisjoint.within (show Within k k from ⟨Nat.le_refl _,Nat.le_refl _⟩) sub d
  obtain ⟨read,p,aux,len,view,a,last⟩ := h
  exact ⟨read,apart _ p,aux,len,view,apart _ a,fun e he ty => ⟨(last e he ty).1,apart _ (last e he ty).2⟩⟩

theorem entry_window {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) :
    Window c.call.mem c.call.rsp callocScratch 0 := by
  exact ⟨hp.stack.1,Nat.le_trans (Nat.le_add_right _ 8) hp.ret.1.1,hp.stack.2.1,by rw [← ProvableZdr.Llama2c.image_code,← hp.code]; exact hp.stack.2.2,hp.inj⟩

theorem entry_saves {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) (pc : BitVec 64) :
    ∃ W, KeptBytes c.call.mem (pushed c.call pc) W ∧ ∀ w ∈ W,
      ∃ i : SlotId, i ≠ 0 ∧ w = (slot c.call i,8) := by
  refine ⟨_,save_kept c.call (entrySaves c.call pc) _,?_⟩
  intro w hw
  obtain ⟨⟨i,val⟩,mem,rfl⟩ := List.mem_map.mp hw
  exact ⟨i,by simp only [entrySaves,saveList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
              rcases mem with ((h | h | h) | h) <;> exact h.1 ▸ (by decide),rfl⟩

theorem pushed_return {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) (pc : BitVec 64) :
    memLoad (pushed c.call pc) (calleeSP c.call) 64 = pc := by
  exact save_load c.call (stack_room hp) 4 (entrySaves c.call pc) _ rfl (by
    intro x hx; simp only [entrySaves,saveList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | rfl) <;> dsimp only <;> decide)

theorem push_inv {c : HeapCall} {m W} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (kb : KeptBytes c.call.mem m W) (slots : ∀ w ∈ W, ∃ i : SlotId, i ≠ 0 ∧ w = (slot c.call i,8)) :
    HeapInv c.E m c.H ∧ ErrnoOk c.E m c.tp := by
  let base := (scratchBase c callocScratch,callocScratch)
  have ap := hp.scratchApart base (by simp [base,scratch])
  have fields := hp.inv.1.layout.apart_fields ap.2.2 ap.1.symm ap.2.1
  have sub w (hw : w ∈ W) : Within w base := by obtain ⟨i,nz,rfl⟩ := slots w hw; exact slot_sub hp i nz
  have low w (hw : w ∈ W) := Nat.le_trans (sub w hw).2 hp.stack.2.1.1
  have refl (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  refine ⟨⟨hp.inv.1,hp.inv.2.1.frame hp.inj kb (fun w hw => ⟨low w hw,
    fun f hf => NumDisjoint.within (refl _) (sub w hw) (fields f hf)⟩),hp.inv.2.2.of_kept kb⟩,?_⟩
  apply hp.errno.of_kept kb hp.inj
  intro w hw
  obtain ⟨i,nz,rfl⟩ := slots w hw
  exact ⟨low _ hw,NumDisjoint.within (refl _) (outer_sub hp i) hp.tlsApart.1⟩

theorem child_pre {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) {u pc}
    (sp : word u 4 = calleeSP c.call) (fs : word u 53 = c.tp) (df : u[22].get 1 = 0)
    (size : (word u 7).toNat = count c.call) (lowPC : pc.toNat < Memory.userLimit) :
    let d := child c u (pushed c.call pc)
    HeapPre d u d.call.mem := by
  dsimp only
  let d := child c u (pushed c.call pc)
  change HeapPre d u d.call.mem
  obtain ⟨W,kb,slots⟩ := entry_saves hp pc
  have both := push_inv hp kb slots
  have esp : d.call.rsp = calleeSP c.call := sp
  have addr : d.call.rsp.toNat = c.call.rsp.toNat - 32 := by rw [esp]; exact slot_nat hp 4
  have bot := calloc_malloc_scratchBase (inner := d) (outer := c) sp
  have start : (scratchBase c callocScratch).toNat = c.call.rsp.toNat - callocScratch := ProvableZdr.Llama2c.rsp_sub_toNat hp.stack.1
  have self (a : Range) : Within a a := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have sub (k : Nat) (le : k ≤ callocScratch) : Within (scratchBase d,k) (scratchBase c callocScratch,callocScratch) := by
    rw [bot]; exact ⟨Nat.le_refl _,Nat.add_le_add_left le _⟩
  have dep := hp.stack.1
  have separate (i : SlotId) : NumDisjoint (slot c.call i,8) (scratchBase d,stackScratch) := by
    right; rw [bot]; change (scratchBase c callocScratch).toNat + stackScratch ≤ (slot c.call i).toNat
    rw [start,slot_nat hp]; have := i.isLt; unfold callocScratch stackScratch at *; omega
  have scratchSub (w) (h : w ∈ scratch d) : ∃ a ∈ scratch c callocScratch, Within w a := by
    rcases List.mem_cons.mp h with rfl | e
    · exact ⟨_,by simp [scratch,d,child],self _⟩
    · obtain rfl := List.mem_singleton.mp e; exact ⟨_,by simp [scratch],sub _ (by decide)⟩
  have carry w (mem : w ∈ (c.tp,8)::(c.call.rsp,8)::scratch c callocScratch) {a} (incl : Within a w) := by
    have ap := hp.scratchApart w mem
    exact And.intro (NumDisjoint.within incl (self _) ap.1) (And.intro
      (fun q hq => NumDisjoint.within (self _) incl (ap.2.1 q hq)) (fun f hf => NumDisjoint.within (self _) incl (ap.2.2 f hf)))
  refine ⟨⟨rfl,rfl⟩,⟨by rw [esp]; exact kb.readable ((stack_room hp).read 4),?ret⟩,hp.inj.of_space kb.space,both.1,both.2,fs,df,
    ⟨?depth,?read,?write⟩,?kept,?mapped,?apart,hp.sys.of_kept kb,?aux,?align,?tls,hp.code,?room⟩
  case room =>
    intro n eq bound
    obtain ⟨b, h⟩ := kb.eq
    change DataRoom (pushed c.call pc) c.H _
    rw [h]
    apply hp.room n _ bound
    simpa only [d,child,size] using eq
  case ret => change (memLoad _ (word u 4) 64).toNat < _; rw [sp]; exact pushed_return hp pc ▸ lowPC
  case depth => rw [addr]; unfold callocScratch stackScratch at *; omega
  case read => exact kb.readable (hp.stack.2.1.sub (sub _ (by decide : stackScratch ≤ callocScratch)).1 (sub _ (by decide : stackScratch ≤ callocScratch)).2)
  case write => exact kb.writable (hp.stack.2.2.sub (sub _ (by decide : stackScratch ≤ callocScratch)).1 (sub _ (by decide : stackScratch ≤ callocScratch)).2)
  case kept =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · have ap := hp.scratchApart (c.tp,8) (by simp)
      refine ⟨fun r hr => (ap.2.1 r hr).symm,ap.1,?_⟩
      intro w hw; rcases List.mem_cons.mp hw with rfl | e
      · exact Free.self_apart hp.errno
      · obtain rfl := List.mem_singleton.mp e
        have incl : Within (scratchBase d,stackScratch) (scratchBase c callocScratch,callocScratch+8) := by
          rw [bot]; exact ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : stackScratch ≤ callocScratch+8) _⟩
        exact NumDisjoint.within (self _) incl hp.tlsApart.1
    rcases List.mem_append.mp ha with own | old
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp own
      have ap : NumDisjoint (slot c.call i,8) (ctxAddr,ctxSize) ∧ ∀ q ∈ c.H.regions, NumDisjoint q.range (slot c.call i,8) := by
        by_cases z : i = 0
        · subst i; have saved := hp.scratchApart (c.call.rsp,8) (by simp)
          simpa [slot] using And.intro saved.1 saved.2.1
        · have saved := carry _ (by simp [scratch]) (slot_sub hp i z); exact ⟨saved.1,saved.2.1⟩
      refine ⟨fun q hq => (ap.2 q hq).symm,ap.1,?_⟩
      intro w hw; rcases List.mem_cons.mp hw with rfl | e
      · exact (NumDisjoint.within (self _) (outer_sub hp i) hp.tlsApart.2).symm
      · obtain rfl := List.mem_singleton.mp e; exact separate i
    · have info := hp.keepApartAtLeastOne a old
      exact ⟨info.1,info.2.1,fun w hw => by obtain ⟨a,ha,sub⟩ := scratchSub w hw; exact NumDisjoint.within (self _) sub (info.2.2 a ha)⟩
  case mapped =>
    intro a ha; apply kb.readable; rcases List.mem_cons.mp ha with rfl | ha
    · exact hp.errno.1
    rcases List.mem_append.mp ha with own | old
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp own; exact (stack_room hp).read i
    · exact hp.keepMappedAtLeastOne a old
  case apart =>
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha
    · exact hp.scratchApart _ (by simp [d,child])
    rcases List.mem_cons.mp ha with rfl | hw
    · rw [esp]; exact carry (scratchBase c callocScratch,callocScratch) (by simp [scratch]) (slot_sub hp 4 (by decide))
    obtain ⟨b,hb,sub⟩ := scratchSub a hw
    exact carry b (by simp [hb]) sub
  case aux =>
    intro none
    have outer := hp.auxv none
    have part w (hw : w ∈ W) : Within w (scratchBase c callocScratch,callocScratch) := by
      obtain ⟨i,nz,rfl⟩ := slots w hw
      exact slot_sub hp i nz
    have saved := outer.kept kb hp.inj (fun w hw => Nat.le_trans (part w hw).2 hp.stack.2.1.1) (by
      intro w hw
      obtain ⟨i,_,rfl⟩ := slots w hw
      exact ⟨_,List.mem_cons_self,outer_sub hp i⟩)
    apply saved.window
    rw [bot]; exact ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : stackScratch+8 ≤ callocScratch+8) _⟩
  case align => rw [addr]; have al := hp.rspAlign; unfold callocScratch stackScratch at dep; omega
  case tls =>
    have s : Within (scratchBase d,stackScratch+8) (scratchBase c callocScratch,callocScratch+8) := by
      rw [bot]; exact ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : stackScratch+8 ≤ callocScratch+8) _⟩
    exact ⟨NumDisjoint.within (self _) s hp.tlsApart.1,NumDisjoint.within (self _) s hp.tlsApart.2⟩

end ProvableZdr.Mallocng.Calloc

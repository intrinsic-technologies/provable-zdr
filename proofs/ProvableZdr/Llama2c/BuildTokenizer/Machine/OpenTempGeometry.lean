import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessageSaved
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempStartInv

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Fmt Musl.Fmt.Scan Vfprintf

set_option maxRecDepth 7000 in
/-- Scratch slots in the formatter and stable stderr fields required to
project its temporary FILE onto the original permanent buffer. -/
theorem openTempGeometry {vf : Call} {m B} (region : Region m B 1328)
    (low : 0x419000≤B.toNat) (inj : AllInjective m)
    (sp : vf.rsp=B+808#64) (file : stream vf=stderr) :
    TempSlots vf m ∧
    (∀ r∈stableWords, ∀ w∈projectWrites vf, Apart m (stream vf+BitVec.ofNat 64 r.1) (r.2/8) w.1 w.2) ∧
    ∀ w∈installWrites vf, Apart m (stream vf) 4 w.1 w.2 := by
  have old : oldBuffer vf=B+424#64 := by unfold oldBuffer base; rw [sp]; bv_omega
  have error : errSlot vf=B+412#64 := by unfold errSlot base; rw [sp]; bv_omega
  have core : coreSlot vf=B+392#64 := by unfold coreSlot base; rw [sp]; bv_omega
  have n392 : (B+392#64).toNat=B.toNat+392 := toNat_add_ofNat region.low (by decide : 392<1328)
  have n412 : (B+412#64).toNat=B.toNat+412 := toNat_add_ofNat region.low (by decide : 412<1328)
  have n424 : (B+424#64).toNat=B.toNat+424 := toNat_add_ofNat region.low (by decide : 424<1328)
  let fixed : List Range := [(stderr,4),(stderr+8,16),(stderr+32,16),(stderr+56,8),
    (stderr+88,8),(stderr+96,8),(stderr+136,4)]
  let stack : List Range := [(B+392#64,8),(B+412#64,4),(B+424#64,8)]
  have classify : ∀ w∈projectWrites vf, w∈fixed ∨ w∈stack := by
    intro w hw
    simp only [projectWrites,installWrites,tempTailWrites,Towrite.writes,Towrite.markedWrites,
      Towrite.windowWrites,file,old,error,core,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [fixed,stack]
  have fbound : ∀ w∈fixed, w.1.toNat+w.2≤0x417108 := by decide
  have stackBound : ∀ w∈stack, B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+432 := by
    intro w hw; simp only [stack,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> dsimp only <;> omega
  have limit := region.low
  have fromSlot (p : Ptr) (n : Nat) (lo : B.toNat≤p.toNat) (hi : p.toNat+n≤B.toNat+432)
      (w : Range) (hw : w∈fixed) : Apart m p n w.1 w.2 := by
    have f := fbound _ hw
    exact inj.apart (by omega) (Nat.le_trans f (by decide)) (.inr (by dsimp only; omega))
  have slotAfter (w : Range) (hw : w∈stack) (a : Ptr) (n : Nat) (end_ : a.toNat+n≤0x417108) : Apart m a n w.1 w.2 := by
    obtain ⟨s,e⟩ := stackBound _ hw
    exact inj.apart (Nat.le_trans end_ (by decide)) (by omega) (.inl (by dsimp only; omega))
  have slotErr : ∀ w∈[(stream vf+96,8),(stream vf+56,8),(oldBuffer vf,8)]++tempTailWrites vf,
      Apart m (errSlot vf) 4 w.1 w.2 := by
    simp only [tempTailWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,old,core,file,error,List.cons_append,List.nil_append]
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first
      | apply fromSlot <;> first | omega | (simp [fixed]; done)
      | apply inj.apart <;> simp only [NumDisjoint,n392,n412,n424] <;> omega
  refine ⟨⟨error ▸ region.readAt 412 4 (by decide) (by decide),old ▸ region.readAt 424 8 (by decide) (by decide),?_,?_,slotErr⟩,?_,?_⟩
  · rw [file,error]
    exact inj.apart (by decide) (by omega) (.inl (by change 0x417078+8≤(B+412#64).toNat; omega))
  · intro w hw
    rw [old]
    simp only [tempTailWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,core,file,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first
      | apply fromSlot <;> first | omega | (simp [fixed]; done)
      | apply inj.apart <;> simp only [NumDisjoint,n392,n424] <;> omega
  · intro r hr w hw
    rw [file]
    have width : ∀ z∈stableWords, (stderr+BitVec.ofNat 64 z.1).toNat+z.2/8≤0x417108 := by decide
    rcases classify w hw with fixed_|stack_
    · have sep : ∀ z∈stableWords, ∀ y∈fixed, (stderr+BitVec.ofNat 64 z.1).toNat+z.2/8≤y.1.toNat ∨
          y.1.toNat+y.2≤(stderr+BitVec.ofNat 64 z.1).toNat := by decide +kernel
      exact inj.apart (Nat.le_trans (width _ hr) (by decide)) (Nat.le_trans (fbound _ fixed_) (by decide)) (sep r hr w fixed_)
    · exact slotAfter w stack_ _ _ (width _ hr)
  · intro w hw
    rw [file]
    have classifyInstall : w∈fixed.tail ∨ w∈stack := by
      simp only [installWrites,tempTailWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,
        file,old,error,core,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      all_goals simp [fixed,stack]
    rcases classifyInstall with h|h
    · have proof : ∀ y∈fixed.tail, stderr.toNat+4≤y.1.toNat ∧ y.1.toNat+y.2≤Memory.userLimit := by decide
      exact inj.apart (by decide) (proof _ h).2 (.inl (proof _ h).1)
    · exact slotAfter w h _ _ (by decide)

end ProvableZdr.Llama2c.BuildTokenizer.Machine

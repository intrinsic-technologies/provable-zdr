import ProvableZdr.Llama2c.Musl.Stdio.FwriteCall
import ProvableZdr.Llama2c.Musl.Stdio.FwritexBuffered
import ProvableZdr.Llama2c.Musl.Stdio.FgetsString

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev publicWrites (c : Call) := ranges c (Fgets.spills c) ++ [(linkSlot c,8)]

theorem Child.frame {c inner} (h : Child c inner) : KeptBytes c.mem inner.mem (publicWrites c) := by
  rw [h.mem]; exact (Fgets.pushed_frame c).trans (KeptBytes.store _ _ _)

theorem Child.exitFrame {c inner} (h : Child c inner) (entry : Entry c) (ret : c.Returnable) : Fgets.ExitFrame c inner.mem := by
  have pushed : Fgets.ExitFrame c (Fgets.pushed c) := by
    refine ⟨fun i _ => (Fgets.pushed_frame c).readable (entry.room.read i),?_,ret.2⟩
    intro i hi
    have nz : ∀ x ∈ Fgets.spills c, x.1 ≠ 0 := by
      intro x hx; simp only [Fgets.spills,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> decide
    have load := save_load c entry.room i _ _ rfl nz
    have ne : i≠10 := by intro eq; subst i; contradiction
    simpa only [Fgets.pushed,Fgets.allSpills,Fgets.spills,List.cons_append,List.nil_append,readSaved,ite_eq_right ne] using load
  have link : KeptBytes (Fgets.pushed c) inner.mem [(linkSlot c,8)] := h.mem ▸ KeptBytes.store _ _ _
  apply pushed.kept link
  intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
  exact Apart.of_space' (Fgets.pushed_frame c).space (entry.room.apart i 8 (by intro eq; subst i; contradiction))

structure BufferedRoom (c : Call) : Prop where
  entry : Entry c
  ret : c.Returnable
  core : ∀ inner, Child c inner → Fwritex.BufferedRoom inner ∧
    ∀ i : Fgets.Slot, i.val≤6 → ∀ w ∈ Fwritex.bufferedWrites inner, Apart inner.mem (slot c i) 8 w.1 w.2
  source : ∀ w ∈ publicWrites c, Apart c.mem w.1 w.2 (src c) (total c).toNat

structure BufferedPost (c : Call) (o : Out) : Prop where
  abi : c.Returns o
  result : word o.values 0=items c
  cursor : field o.store (fp c) 40 64=field c.mem (fp c) 40 64+total c
  bytes : ∀ i < (total c).toNat,
    memByte o.store (field c.mem (fp c) 40 64+BitVec.ofNat 64 i)=memByte c.mem (src c+BitVec.ofNat 64 i)
  inner : ∃ child mid, Child c child ∧ Fwritex.BufferedPost child mid ∧ o.store=mid.store

def bufferedSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ BufferedRoom c
  post := BufferedPost

theorem bufferedWithin : SatisfiesWithin image "fwrite" bufferedSpec (fun c => 10*(total c).toNat+89) := by
  intro c v m hp
  obtain ⟨⟨rfl,rfl⟩,room⟩ := hp
  change Call at c
  obtain ⟨t,inner,start,child,prefixPath⟩ := enter c room.entry []
  obtain ⟨geometry,stack⟩ := room.core inner child
  have ready : Fwritex.bufferedSpec.pre inner inner.args inner.mem := ⟨⟨rfl,rfl⟩,geometry⟩
  obtain ⟨mid,out,u,j,w,ent,cap,path,returned⟩ := Fwritex.bufferedWithin.under ready (frames [])
  have call := prefixPath u ent
  have guard := returned.trans (returnStep child room.entry out.abi [])
  have resume : StepsLe image (10*(Fwritex.count inner).toNat+51) u (block 3 Fn.fwrite.b3 mid.values mid.store) :=
    ⟨j+1,by change j≤10*(Fwritex.count inner).toNat+50 at cap; omega,path.trans (.succ guard (.zero _))⟩
  have amount := out.count.trans child.count
  have frame := (child.exitFrame room.entry room.ret).kept out.frame stack
  obtain ⟨o,finish_,abi,value,store⟩ := finish (child.resume out.abi) frame (amount ▸ Nat.le_refl _)
  have budget := (call.trans resume).exec finish_
  have ptr : Fwritex.fp inner=fp c := child.file
  have orig : Fwritex.initialPos inner=field c.mem (fp c) 40 64 := by
    change field inner.mem (Fwritex.fp inner) 40 64=_; rw [ptr]
    apply child.frame.load (room.entry.file.readAt 40 8 (by decide) (by decide)).1
    intro p hp
    rcases List.mem_append.mp hp with spill|link
    · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp spill
      exact (room.entry.file.apartFrame (room.entry.apart pair.1) 40 8 (by decide) (by decide)).symm
    · obtain rfl := List.mem_singleton.mp link
      exact (room.entry.file.apartFrame (room.entry.apart 8) 40 8 (by decide) (by decide)).symm
  have len : Fwritex.count inner=total c := child.count
  refine ⟨t,o,start,budget.mono ?_,abi,?_,?_,?_,inner,mid,child,out,store⟩
  · rw [len]; dsimp only; omega
  · rw [value,amount,resultItems,ite_eq_left rfl]
  · have exactPos := out.position
    change field mid.store (Fwritex.fp inner) 40 64=Fwritex.initialPos inner+Fwritex.count inner at exactPos
    rw [ptr,orig,len] at exactPos; rw [store]; exact exactPos
  · intro i hi
    have b := out.bytes i (len ▸ hi)
    have low := geometry.copy.source.1
    change (Fwritex.src inner).toNat+(Fwritex.count inner).toNat≤Memory.userLimit at low
    have address : Fwritex.src inner=src c := child.source
    rw [address,len] at low
    have addr := toNat_add_ofNat low hi
    rw [store,←orig]
    rw [address] at b; apply b.trans
    apply child.frame.bytes _ (by omega)
    intro w hw; exact ((room.source w hw).sub low (by omega) (by omega)).symm

end ProvableZdr.Llama2c.Musl.Stdio.Fwrite

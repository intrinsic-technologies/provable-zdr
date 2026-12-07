import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfStack
import ProvableZdr.Llama2c.Musl.Fmt.Print.VsnprintfFile

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

/-- The FILE zeroing and header writes lie below the saved sprintf varargs. -/
theorem snSetupFrame {m B} (fr : Region m B 1328) (dst : BitVec 64) :
    KeptBytes m (snFileLink (stringFileZero m (stringFile B) 29) B dst) [(B,1080)] := by
  have low : Region m B 1080 := by simpa using fr.sub 0 1080 (by decide) (by decide)
  have file : Region m (stringFile B) 232 := fr.sub 848 232 (by decide) (by decide)
  have off : (stringFile B).toNat=B.toNat+848 := toNat_add_ofNat fr.low (show 848<1328 by decide)
  have cleared : KeptBytes m (stringFileZero m (stringFile B) 29) [(B,1080)] :=
    (KeptBytes.refl m _).extend (zeroFrame file (show 29≤29 by decide)) (by simp) (by omega) (by omega) low.low
  unfold snFileLink snFileHeader
  kept_chain low

/-- At each setup store the ELF word remains readable with its original
value. The next header stores all use the scratch range. -/
theorem sprintfKeptTable {c : PrintCall} {m w} (keep : KeptBytes c.mem m [output c,scratch c])
    (t : TableAt c.mem w [scratch c,output c]) : TableAt m w [(stringBase c,1320)] := by
  refine ⟨keep.readable t.readable,?_,?_⟩
  · apply Eq.trans (keep.load (by simpa using t.readable.1) ?_) t.load
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · simpa using t.apart (output c) (by simp)
    · simpa using t.apart (scratch c) (by simp)
  · intro q h; obtain rfl := List.mem_singleton.mp h
    exact Apart.of_space' keep.space (t.apart (scratch c) (by simp))

/-- Footprint of the vararg saves followed by vsnprintf's initial NUL. -/
theorem sprintfInitialized {c : PrintCall} {d} (entry : SprintfEntry c) (child : SprintfChild c.toCall (stringBase c) d) :
    KeptBytes c.mem (stringStartMem d) [output c,scratch c] := by
  obtain ⟨fr,sp⟩ := entry.geometry
  obtain ⟨_,k⟩ := sprintfSlots child fr sp
  have saves : KeptBytes c.mem d.mem [output c,scratch c] :=
    (KeptBytes.refl c.mem _).extend k (a:=stringBase c) (n:=1320) (by simp [stringBase,scratch,sprintfFrame])
      (by omega) (by omega) (by have := fr.low; omega)
  unfold stringStartMem
  rw [child.dest]
  exact saves.extend (KeptBytes.store ..) (a:=(output c).1) (n:=(output c).2) (by simp)
    (Nat.le_refl _) (by change (word c.args 7).toNat+1≤(word c.args 7).toNat+((payload c).length+1); omega) entry.dst.low

theorem sprintfZeroFootprint {c : PrintCall} {d} (entry : SprintfEntry c) (child : SprintfChild c.toCall (stringBase c) d) :
    KeptBytes c.mem (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29) [output c,scratch c] := by
  have init := sprintfInitialized entry child
  have fr := entry.geometry.1
  have file : Region (stringStartMem d) (stringFile (stringBase c)) 232 :=
    (fr.ofSpace init.space).sub 848 232 (by decide) (by decide)
  have off : (stringFile (stringBase c)).toNat=(stringBase c).toNat+848 :=
    toNat_add_ofNat fr.low (show 848<1328 by decide)
  exact init.extend (zeroFrame file (show 29≤29 by decide)) (a:=stringBase c) (n:=1320)
    (by simp [stringBase,scratch,sprintfFrame]) (by omega) (by omega) (by have := fr.low; omega)

/-- The full constructor keeps the destination and frame footprint from
the public sprintf contract. -/
theorem sprintfHeaderFootprint {c : PrintCall} {d} (entry : SprintfEntry c) (child : SprintfChild c.toCall (stringBase c) d) :
    KeptBytes c.mem (snFileLink (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29)
      (stringBase c) (word d.args 7)) [output c,scratch c] := by
  have initial := sprintfInitialized entry child
  have fr := entry.geometry.1
  have writes := snSetupFrame (fr.ofSpace initial.space) (word d.args 7)
  exact initial.extend writes (a:=stringBase c) (n:=1320) (by simp [stringBase,scratch,sprintfFrame])
    (by omega) (by omega) (by have := fr.low; omega)

end ProvableZdr.Llama2c.Musl.Fmt.Print

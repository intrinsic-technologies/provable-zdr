import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfSetup
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFrame

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

abbrev stringChildWrites (c : PrintCall) : List Range := [output c,(stringBase c,1080)]

/-- The sprintf register-save area and its return link lie above all the
vsnprintf and vfprintf scratch writes. -/
theorem SprintfSlots.keep {c : PrintCall} {m k} (h : SprintfSlots c.toCall (stringBase c) m)
    (delta : KeptBytes m k (stringChildWrites c)) (room : Region m (stringBase c) 1328)
    (apart : Apart m (output c).1 (output c).2 (stringBase c) 1328) : SprintfSlots c.toCall (stringBase c) k := by
  let B := stringBase c
  have kept (a : BitVec 64) (w : Nat) (fit : 1080≤a.toNat ∧ a.toNat+w/8≤1328 ∧ 0<w/8) :
      memLoad k (B+a) w=memLoad m (B+a) w := by
    apply delta.load (room.rdL (a:=a) rfl ⟨fit.2.1,fit.2.2⟩).1
    intro q hq
    rcases List.mem_cons.mp hq with rfl|one
    · have sep := room.apartOut apart a.toNat (w/8) fit.2.1 fit.2.2
      simpa only [Scan.ofNat_toNat64] using sep.symm
    · obtain rfl := List.mem_singleton.mp one
      have sep := room.apartAt a.toNat (w/8) 0 1080 fit.2.1 (by decide) fit.2.2 (by decide) (.inr (by omega))
      simpa only [Scan.ofNat_toNat64,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using sep
  exact ⟨(kept 1096 64 (by decide)).trans h.link,(kept 1112 32 (by decide)).trans h.gp,
    (kept 1116 32 (by decide)).trans h.fp,(kept 1120 64 (by decide)).trans h.overflow,
    (kept 1128 64 (by decide)).trans h.base,(kept 1152 64 (by decide)).trans h.first,
    (kept 1160 64 (by decide)).trans h.second,(kept 1320 64 (by decide)).trans h.caller⟩

theorem sprintfSetupUpper {c : PrintCall} {d inner} (h : SprintfEntry c)
    (child : SprintfChild c.toCall (stringBase c) d)
    (vf : SnFileChild d (stringBase c) (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29) inner) :
    KeptBytes d.mem inner.mem (stringChildWrites c) ∧ SprintfSlots c.toCall (stringBase c) inner.mem ∧
      memLoad inner.mem (output c).1 8=0 := by
  obtain ⟨fr,sp⟩ := h.geometry
  obtain ⟨slots,saves⟩ := sprintfSlots child fr sp
  rw [vf.memory]
  let B := stringBase c
  have wr : Writable code d.mem (word d.args 7) 1 := by
    rw [child.dest]; exact saves.writable (h.dst.wr0L rfl (by change 1≤(payload c).length+1 ∧ 0<1; omega))
  have data : KeptBytes d.mem (stringStartMem d) (stringChildWrites c) := by
    unfold stringStartMem; rw [child.dest]
    apply (KeptBytes.refl d.mem _).extend (KeptBytes.store ..) (a:=(output c).1) (n:=(output c).2) (by simp [stringChildWrites])
    · exact Nat.le_refl _
    · change (word c.args 7).toNat+1≤(word c.args 7).toNat+((payload c).length+1); omega
    · exact h.dst.low
  have base := fr.ofSpace (saves.trans data).space
  have lower := snSetupFrame base (word d.args 7)
  have full := data.extend lower (a:=B) (n:=1080) (by simp [B,stringChildWrites]) (Nat.le_refl _) (Nat.le_refl _)
    (by have := fr.low; change (stringBase c).toNat+1080≤_; omega)
  refine ⟨full,slots.keep full (fr.ofSpace saves.space) (Apart.of_space' saves.space h.dstApart),?_⟩
  have byte : memLoad (stringStartMem d) (output c).1 8=0 := by
    have eq : (output c).1=word d.args 7 := child.dest.symm
    rw [eq]; exact memLoad_memStore_kernel code d.mem _ (by decide) (by decide) _ wr
  apply Eq.trans (lower.load (n:=8) (h.dst.rd0L rfl (by change 1≤(payload c).length+1 ∧ 0<1; omega)).1 ?_) byte
  intro q hq; obtain rfl := List.mem_singleton.mp hq
  apply Apart.of_space' (saves.trans data).space
  have destSep : Apart c.mem (output c).1 (output c).2 (stringBase c) 1328 := h.dstApart
  have small : Apart c.mem (output c).1 (output c).2 (stringBase c) 1080 :=
    destSep.sub fr.low (Nat.le_refl _) (by omega)
  apply Apart.symm
  apply small.symm.sub h.dst.low (Nat.le_refl _)
  change _+1≤_+((payload c).length+1); omega

theorem InputString.afterSetup {c p bs m} (h : InputString c p bs) (writes : KeptBytes c.mem m [output c,scratch c]) :
    ProvableZdr.Llama2c.CString m p bs := by
  apply stringAfterWrites h.cstring writes
  intro w hw
  rcases List.mem_cons.mp hw with rfl|one
  · exact h.dstApart
  · obtain rfl := List.mem_singleton.mp one; exact h.frameApart

end ProvableZdr.Llama2c.Musl.Fmt.Print

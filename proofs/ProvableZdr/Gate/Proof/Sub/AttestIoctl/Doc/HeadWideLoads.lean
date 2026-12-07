import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.HeadValues

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers WriteCensus
open AttestEnc (AttestWord row_step_quiet)

/-- The little-endian machine load reads the specified input bytes starting just after the head. -/
private theorem payload_bytes {E : Env} {h x} (ok : E.Ok) (m : Control.MachineControl h x)
    (sel : Control.selected x) (mem : Mem E x) {a : BitVec 64} {n : Nat}
    (addr : a.toNat = E.b + E.pos + 1) (room : E.pos + 1 + n / 8 ≤ E.raw.size) :
    ∀ j, j < n / 8 → (storedByte (memLoad x.external a n) j).toNat = E.at (E.pos + 1 + j) := by
  intro j hj
  have := ok.stk
  have := ok.rb
  have := ok.bEnd
  have machine := Receive.weights_bss_word_byte m sel a (memLoad x.external a n) rfl j hj
    (by rw [addr]; omega) (by rw [addr]; omega)
  have source := ok.byte mem (j := E.pos + 1 + j) (by omega)
  rw [addr, show E.b + E.pos + 1 + j = E.b + (E.pos + 1 + j) by omega] at machine
  have byte := Option.some.inj (machine.symm.trans source)
  rw [byte, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (E.at_lt _)]

variable {E : Env} (ok : E.Ok) {h : List Edge} {x y : KernelState} {w : Cursor} {i : StepInputs}
  {es : List Event} (inv : Invariant installed h x w) (sel : Control.selected x)
  (step : Engine.step P x (.run i) = .next y es)

include inv sel step

include ok in
theorem s_fc1 (src : HPos.fc1.holds E x) : Next E .fc4 x y i es := by
  obtain ⟨pc, com, ⟨after_, pos, room, ptr⟩, di⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405fc1 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405fc1 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405fc1 inv.endpoint.refined.machine sel pc step rfl
  let a := x.regValue .rax + (0 : BitVec 64)
  let word := memLoad x.external a 16
  have addr : a.toNat = E.b + E.pos + 1 := by
    unfold a
    rw [show x.regValue .rax + 0 = x.regValue .rax from BitVec.add_zero _, ptr]
    exact toNat_ofNat_lt (by have := ok.bEnd; change E.pos + 1 + 2 ≤ E.raw.size at room; omega)
  have bytes := payload_bytes (n := 16) ok inv.endpoint.refined.machine sel com.mem addr room
  have ax : y.regValue .rax = (word.setWidth 32).setWidth 64 := eff.writes
  have joined : (word.setWidth 32).setWidth 64 = word.setWidth 64 := by simp
  refine ⟨keep, selected_of_row row sel, rip, ?_, ?_, PosAt.same ms pos, room, ?_, word,
    ax.trans joined, ?_, ?_⟩
  · fin
  · exact After.of ks (by decide) ms after_
  · exact (ks _ (by decide)).trans di
  · simpa using bytes 0 (by decide)
  · simpa only [Nat.add_assoc] using bytes 1 (by decide)

include ok in
theorem s_f56 (src : HPos.f56.holds E x) : Next E .f58 x y i es := by
  obtain ⟨pc, com, ⟨after_, pos, room, ptr⟩, di⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f56 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f56 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405f56 inv.endpoint.refined.machine sel pc step rfl
  let a := x.regValue .rax + (0 : BitVec 64)
  let word := memLoad x.external a 32
  have addr : a.toNat = E.b + E.pos + 1 := by
    unfold a
    rw [show x.regValue .rax + 0 = x.regValue .rax from BitVec.add_zero _, ptr]
    exact toNat_ofNat_lt (by have := ok.bEnd; change E.pos + 1 + 4 ≤ E.raw.size at room; omega)
  have bytes := payload_bytes (n := 32) ok inv.endpoint.refined.machine sel com.mem addr room
  have ax : y.regValue .rax = word.setWidth 64 := eff.writes
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    After.of ks (by decide) ms after_, PosAt.same ms pos, room, (ks _ (by decide)).trans di,
    word, ax, bytes⟩

include ok in
theorem s_f88 (src : HPos.f88.holds E x) : Next E .f8b x y i es := by
  obtain ⟨pc, com, ⟨after_, pos, room, ptr⟩, di⟩ := src
  obtain ⟨row, ⟨_, keep⟩, ⟨rip, _⟩⟩ := F405e70.step405f88 inv sel pc step
  have ks := Sub.Kept.RegRows.R405e70.reg405f88 inv sel (by rw [pc]; rfl) step
  obtain ⟨_, eff, ms⟩ := row_step_quiet F405e70.row405f88 inv.endpoint.refined.machine sel pc step rfl
  let a := x.regValue .rax + (0 : BitVec 64)
  let word := memLoad x.external a 64
  have addr : a.toNat = E.b + E.pos + 1 := by
    unfold a
    rw [show x.regValue .rax + 0 = x.regValue .rax from BitVec.add_zero _, ptr]
    exact toNat_ofNat_lt (by have := ok.bEnd; change E.pos + 1 + 8 ≤ E.raw.size at room; omega)
  have bytes := payload_bytes (n := 64) ok inv.endpoint.refined.machine sel com.mem addr room
  have ax : y.regValue .rax = word := eff.writes
  exact ⟨keep, selected_of_row row sel, rip, Com.of ks (by decide) com (Mem.same ms com.mem),
    After.of ks (by decide) ms after_, PosAt.same ms pos, room, (ks _ (by decide)).trans di,
    ax ▸ bytes⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head

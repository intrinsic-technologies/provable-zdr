import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.KeyFinal
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Nonce.Calls

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase Sub.AttestIoctl

/-- A valid drawn scalar together with its concrete bytes at one program point. -/
def DrawnScalarAt (h : List Edge) (s : KernelState) (a : Nat) : Prop :=
  ∃ seed pk, seed.size = 32 ∧ seed ∈ (rxAt installed h).draws ∧
    Hpke.publicKey seed = some pk ∧ bytesAt s a seed

private def publicSeedRow : Row where
  anchors := [Span.at 0x401913]
  live := [⟨0x40191a, 0x40194a, []⟩]
  bytes := [(0x447a50, 0x447a70)]

set_option maxRecDepth 65536

private theorem publicSeed_closed : publicSeedRow.closed = true := by kept_closed publicSeedRow

private theorem publicSeed_calls : ∀ p ∈ publicSeedRow.live, CallMisses publicSeedRow p := by
  rintro p mem
  obtain rfl := List.mem_singleton.mp mem
  refine {
    pending := fun _ parts c on => ?_
    blocked := fun _ parts task entry wait found phase on => ?_
    crypto := fun {h w im e ret} inv parts call on a q out => ?_ }
  · obtain ⟨_,found,phase⟩ := pendingSyscall_lookup c
    exact (sys_off (by decide +kernel) parts.machine found (Or.inl phase) on).elim
  · exact (sys_off (by decide +kernel) parts.machine found (Or.inr (Or.inl ⟨wait,phase⟩)) on).elim
  · have only : ∀ r ∈ ReleasePC.cryptoCalls, 0x40191a ≤ r.1 → r.1 ≤ 0x40194a →
        r.1 = 0x40191a ∧ r.2.1 = 0x101d10 := by decide +kernel
    obtain ⟨ip,target⟩ := only _ call.call on.1 on.2.1
    have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
    change e.after.RIP.toNat = 0x101d10 at target
    change e.before.RIP.toNat = 0x40191a at ip
    rw [target] at img
    simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf,Option.some.injEq] at img
    subst img
    have pc := BitVec.eq_of_toNat_eq (ip.trans (show 0x40191a = (0x40191a : BitVec 64).toNat from rfl))
    have active := cryptoCall_selected call
    have rc := (Key.public_regs inv active pc).1
    have push := CallSetup.call_push inv.endpoint.refined.machine call
    have o := (push.registers .rcx (by decide)).trans (congrArg BitVec.toNat rc)
    obtain ⟨r,mem,_,hi⟩ := q
    obtain rfl := List.mem_singleton.mp mem
    change (reg _ .rcx) ≤ a ∧ _ at out
    change reg _ .rcx = 0x447bb0 at o
    change a < 0x447a70 at hi
    omega

private theorem publicSeed_holds {h s w} (inv : Invariant installed h s w) : publicSeedRow.Holds h s :=
  Row.holds publicSeedRow publicSeed_closed (fun _ mem => by simp [publicSeedRow] at mem)
    publicSeed_calls (fun _ mem => by simp [publicSeedRow] at mem) inv

/-- The public-key call writes above the scalar input. The scalar is still present
at its status checks and at the save memcpy call. -/
theorem drawn_at_save (drawn : Key.SeedDrawn) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (lo : 0x40191a ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x40194a) :
    DrawnScalarAt h s 0x447a50 := by
  obtain ⟨pre,e,v,tail,i,split,src,dec,active,anch,_,kept,_⟩ :=
    publicSeed_holds inv (ctxOf s) (here_of sel) ⟨_,List.mem_singleton_self _,lo,hi,List.nil_prefix⟩
  have pc : e.before.RIP = 0x401913 := Key.at_anchor (r := publicSeedRow) rfl rfl anch
  obtain ⟨eff,_,_⟩ := Census.F4011a0P01.row401913.step src.endpoint.refined.machine active pc
    (anchor_step inv split dec)
  have selected := Receive.selected_of_tables active (CryptoBridge.kernelTables_of_effect eff)
  obtain ⟨_,after⟩ := Key.inv_after inv split
  have ip : e.after.RIP = 0x40191a := by
    rw [eff.rip]
    rfl
  obtain ⟨seed,pk,size,seen,valid,data⟩ := drawn after selected ip
  refine ⟨seed,pk,size,?_,valid,?_⟩
  · rw [split]
    exact List.append_assoc pre [e] tail ▸ Key.draws_prefix (post := tail) seen
  · apply Receive.bytesAt_of_gateBytes inv.endpoint.refined.machine sel
    intro j
    rw [kept (0x447a50+j.val) ⟨_,List.mem_singleton_self _,by omega,by have := j.isLt; change _ < 0x447a70; omega⟩]
    exact Receive.gateByte_of_bytesAt data j.val j.isLt

end ProvableZdr.Gate.Proof.Sub.CryptoLate

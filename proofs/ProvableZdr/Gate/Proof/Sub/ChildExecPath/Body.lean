import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Bytes
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Pending
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPostBody

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Helpers X86Proofs Census Extra Extra.ChildTrack

private def storeOffsets : List Nat := (List.range 13).map fun j => 0x1e0 + 8*j

/-- These are the three instructions that consume the CONFIG value loaded
into RAX on the preceding instruction. -/
def configUses : List Nat := [0x4044c3,0x4044e3,0x4046a2]

/-- At these PCs RDI is already the literal pathname pointer. -/
def pathUses : List Nat := [0x4046a6,0x4046ae,0x400240,0x400247,0x40024a,0x40024d,0x400250,0x400255]

private def StoreClass (s u : KernelState) : PostAccess → Prop
  | .store off => off.toNat ∈ storeOffsets ∧ ∃ v : BitVec 64, u.external = memStore s.external (s.regValue .rsp + off) v
  | _ => u.external = s.external

private def AccessClass (pc : Nat) : PostAccess → Prop
  | .reg => True
  | .store off => off.toNat ∈ storeOffsets
  | .load .rsp off => off = 0xc8
  | .load .rax off => pc ∈ configUses ∧ off.toNat ∈ ([0x10,0x18,0x20] : List Nat)
  | _ => False

private theorem body_access_class {addr site} (found : postBody? addr = some site) : AccessClass addr site.access := by
  unfold postBody? at found
  split at found <;> cases found <;> unfold AccessClass <;> decide +kernel

set_option maxRecDepth 4096 in
theorem body_access {s : KernelState} {addr site} (found : postBody? addr = some site)
    (rsp : s.regValue .rsp = 0x4479d0) (rax : addr ∈ configUses → s.regValue .rax = 0x44e008)
    (bss : ∀ (a : BitVec 64), (∀ j < 8, Pid1BssAddress (a.toNat+j)) →
      Readable s.external a 8 ∧ Accessible .Memory_Write s.external a 8) : site.access.valid s := by
  have kind := body_access_class found
  cases mode : site.access with
  | reg => trivial
  | store o =>
    rw [mode] at kind
    change (s.regValue .rsp + o).toNat + 8 ≤ _ ∧ Accessible .Memory_Write s.external _ 8
    rw [rsp]
    have inside : ∀ n ∈ storeOffsets, ∀ j : Fin 8,
        Pid1BssAddress (((0x4479d0 : BitVec 64) + BitVec.ofNat 64 n).toNat+j.val) := by decide +kernel
    have read := bss _ (fun j hj => inside o.toNat kind ⟨j,hj⟩)
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using And.intro read.1.1 read.2
  | load base o =>
    rw [mode] at kind
    cases base <;> try exact (show False from kind).elim
    case rsp =>
      change o = 0xc8 at kind
      change Readable s.external (s.regValue .rsp + o) 8
      rw [rsp,kind]
      have inside : ∀ j : Fin 8, Pid1BssAddress (0x447a98+j.val) := by decide +kernel
      exact (bss (0x447a98 : BitVec 64) (fun j hj => inside ⟨j,hj⟩)).1
    case rax =>
      obtain ⟨use,mem⟩ := kind
      change Readable s.external (s.regValue .rax + _) 8
      rw [rax use]
      have inside : ∀ n ∈ ([0x10,0x18,0x20] : List Nat), ∀ j : Fin 8,
          Pid1BssAddress (((0x44e008 : BitVec 64) + BitVec.ofNat 64 n).toNat+j.val) := by decide +kernel
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using (bss _ (fun j hj => inside o.toNat mem ⟨j,hj⟩)).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem body_write_class {s u : KernelState} {i : StepInputs} {addr site}
    (found : postBody? addr = some site)
    (write : u.external = (applyWrites s (site.row.effect (attemptState s i.bits)).writes).external) : StoreClass s u site.access := by
  unfold postBody? at found
  split at found <;> cases found
  all_goals first
    | exact write
    | refine And.intro (by decide +kernel) ?_
      dsimp only [F4011a0P13.row4044fb, F4011a0P13.row404507, F4011a0P13.row40452e, F4011a0P13.row40453a, F4011a0P13.row404561,
        F4011a0P13.row40456d, F4011a0P13.row40459e, F4011a0P13.row4045a6, F4011a0P13.row4045d3, F4011a0P13.row4045db,
        F4011a0P13.row4045fe, F4011a0P13.row40460a, F4011a0P13.row404616, F4011a0P13.row404622, F4011a0P13.row40462e,
        F4011a0P13.row40463a, F4011a0P13.row404646, F4011a0P13.row404652, F4011a0P13.row40465e, F4011a0P13.row40466a,
        F4011a0P13.row404676, F4011a0P13.row404682, F4011a0P13.row40468e,
        FastEffectSite.ofPhaseRspStore, movM64Imm32Effect, movM64R64Effect, storeEffect, storeAddrAt,
        applyWrites, List.foldl, Write.apply, Operand.write, AddrMode.addr] at write
      exact ⟨_, write⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath

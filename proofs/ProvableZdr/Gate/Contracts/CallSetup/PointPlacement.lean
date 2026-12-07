import ProvableZdr.Gate.Contracts.CallSetup.Geometry
import ProvableZdr.Gate.Contracts.CallSetup.KeyEntryFrame
import ProvableZdr.Gate.Contracts.CallSetup.Arguments
import ProvableZdr.Gate.Contracts.CallSetup.Loaded
import ProvableZdr.Gate.Proof.Crypto.P256Entry
import P256.Proofs.Program.Code
import X86Proofs.Refine.Lemma.Region

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto LinuxUser LinuxUserProofs Prelude X86 X86Proofs P256.Spec.Program.Routines
set_option maxRecDepth 8192

inductive PointSite where
  | firstPublic | secondPublic | decode | agreement

def PointSite.pc : PointSite → Nat
  | .firstPublic => 0x40191a | .secondPublic => 0x402647 | .decode => 0x401efb | .agreement => 0x402288

def PointSite.fn : PointSite → Routine
  | .firstPublic | .secondPublic => secretKeyPublicKey
  | .decode => publicKeyFromSec1Bytes | .agreement => ecdhDiffieHellman

def PointSite.ptr : PointSite → Nat
  | .firstPublic => 0x447aa0 | .secondPublic => 0x4479f0 | .decode | .agreement => 0x447ac8

def PointSite.lens : PointSite → Nat
  | .firstPublic => 0x447b10 | _ => 0x447b30

def PointSite.inputs : PointSite → List MemoryRegion
  | .firstPublic => [⟨0x447a50,32⟩] | .secondPublic => [⟨0x451040,32⟩]
  | .decode => [⟨0x4510c0,65⟩] | .agreement => [⟨0x451040,32⟩,⟨0x447a50,65⟩]

def PointSite.reads (site : PointSite) : List MemoryRegion :=
  ⟨site.ptr,8*site.inputs.length⟩ :: ⟨site.lens,8*site.inputs.length⟩ :: site.inputs

def PointSite.stack (site : PointSite) : MemoryRegion :=
  ⟨0x4479c8-site.fn.minStackBytes,0x4479c8+16-(0x4479c8-site.fn.minStackBytes)⟩

private def apart (a b : MemoryRegion) : Bool :=
  a.size == 0 || b.size == 0 || a.start + a.size ≤ b.start || b.start + b.size ≤ a.start

private theorem disjoint {a b : MemoryRegion} (ok : apart a b) : a.Disjoint b := by
  intro x ⟨la,ua⟩ ⟨lb,ub⟩
  simp only [apart,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  omega

private theorem separate {n} (ws : Vector MemoryRegion n) (rs : List MemoryRegion)
    (pairs : ∀ i j : Fin n, i < j → apart ws[i] ws[j])
    (high : ∀ w ∈ ws.toList, 0x300000 ≤ w.start)
    (cross : ∀ w ∈ ws.toList, ∀ r ∈ rs, apart r w) : MemorySeparation ws rs := by
  refine ⟨fun i j ij => disjoint (pairs i j ij),?_⟩
  intro w member
  have mem : w ∈ ws.toList := by simpa using member
  refine ⟨fun r rm => disjoint (cross w mem r rm),?_⟩
  intro a hit bad
  have lo := Nat.le_trans (high w mem) hit.1
  rcases bad with im | pt
  · exact p256_outside lo im
  · change 0x1000 ≤ a.toNat ∧ a.toNat < 0x3000 at pt
    omega

/-- The point wrappers use a zero-byte arena, the two immutable-address
allocator globals, and their measured call stack budgets. The ECDH result
has 32 bytes, and the public point results have 65. -/
theorem PointSite.separation (k : PointSite) :
    let heap : MemoryRegion := ⟨0x301000,0⟩
    let out : MemoryRegion := ⟨0x447bb0,if k.pc = 0x402288 then 40 else 73⟩
    MemorySeparation #v[heap,allocatorStateRegion,randomSourceRegion,k.stack] k.reads ∧
    MemorySeparation #v[out,heap,allocatorStateRegion,randomSourceRegion,k.stack] k.reads := by
  constructor <;> apply separate
  all_goals cases k <;> decide +kernel

theorem PointSite.layout {e r ret} {v : EntryView e.after r} (env : KeyEntry (e := e) (im := .p256) v)
    (k : PointSite) (call : CryptoCall .p256 e ret) (inputs : List ByteArray)
    (slices : Array P256.Spec.Program.Routines.Input) (used : readRegions r slices = k.reads)
    (forward : e.after.RFLAGS.DF = 0) (out : reg e.after .rcx = 0x447bb0) (arena : reg e.after .r9 = 0x301000)
    (bound : 8+k.fn.outputBytes inputs.toArray ≤ 73)
    (resultSize : k.fn.accepts inputs.toArray = true →
      8+k.fn.outputBytes inputs.toArray = if k.pc = 0x402288 then 40 else 73) :
    @P256Layout (Platform.Profile.bindings 0) _ _ v k.fn inputs slices := by
  letI : Machine.Bindings := Platform.Profile.bindings 0
  have sp := env.rsp
  have addr := (congrArg BitVec.toNat (v.registers .rcx)).trans out
  have heap := (congrArg BitVec.toNat (v.registers .r9)).trans arena
  have full : callStack k.fn r = k.stack := by simp [callStack,Stack.region,sp,PointSite.stack,Stack.returnAddressBytes]
  have zero : heapRegion k.fn r = ⟨0x301000,0⟩ := by
    cases k <;> simp [heapRegion,registerRegion,PointSite.fn,secretKeyPublicKey,publicKeyFromSec1Bytes,ecdhDiffieHellman,heap]
  have output : outputRegion k.fn r inputs = ⟨0x447bb0,8+k.fn.outputBytes inputs.toArray⟩ := by
    have cx : k.fn.outputPointer = .rcx := by cases k <;> rfl
    simp [outputRegion,registerRegion,cx,addr]
  have word := env.returnWord call
  have good := return_pc call
  refine ⟨⟨v.direction.trans forward⟩,p256_loaded env.image,?_,fun _ => bound,
    env.statics _ _ (by decide) (by decide),env.statics _ _ (by decide) (by decide),?_,
    ⟨env.stack (by cases k <;> decide +kernel),?_⟩,?_,?_,
    (P256.Proofs.Program.readyToStep env.ready.2 env.ready.1).dataReady,env.ready.2.integer.ss,?_,
    env.footprint.returnSlot,?_⟩
  · rw [output]
    exact ⟨by change 0x447bb0 ≠ 0; decide,by change 0x447bb0 + (8+k.fn.outputBytes inputs.toArray) < 2^32; omega,
      env.bss 0x447bb0 (8+k.fn.outputBytes inputs.toArray) (by decide) (by omega)⟩
  · simp only [heapLengthSlot,sp,Stack.returnAddressBytes]; exact env.bss _ _ (by decide) (by decide)
  · rw [full]; cases k <;> unfold MemoryRegion.Bounded <;> decide +kernel
  · rw [full,zero,used]; exact k.separation.1
  · intro ok; rw [full,zero,used,output,resultSize ok]; exact k.separation.2
  · have rd : Refine.Readable r.external (r.regValue .rsp) 8 := by
      simpa [Stack.returnSlot] using Refine.readable_of_word64At word
        (by change (r.regValue .rsp).toNat + 8 < 2^32; rw [sp]; decide)
    exact ⟨rd.low,rd.present⟩
  · intro pc rd small
    have eq := wordAt_unique small (by omega) rd (return_word call)
    subst pc
    exact ⟨by change ret < 2^32; omega,
      p256_outside (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]; omega)⟩

end ProvableZdr.Gate.Proof.CallSetup

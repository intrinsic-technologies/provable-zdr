import Hkdf.Proofs.Common.Pad.Loop
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser
open Hkdf.Proofs.Common.Pad
attribute [local instance] bodyBindings

def padStore (v : Variant) (i : Fin 4) : ScalarStore :=
  ⟨address v i.val,v.xorLength i,v.am i,8,.xorImm (layout v).mask.toBitVec⟩

/-- Each HMAC pad round has four scalar read-modify-write rows, followed by
ADD, CMP and the backward JNE. The row uses the raw proof's indexed address. -/
structure PadRows {text} (table : BodyTable text) (v : Variant) : Prop where
  store : ∀ i : Fin 4, (padStore v i).Registered table
  count : RegisterEffect.Sequence table 2 (address v 4) GuardOp.live (address v 4+8) GuardOp.live
  branch : (GuardOp.branch (.conditional 5) 2 ((layout v).branchDisp.signExtend 64)).Registered table (address v 4+8)

private theorem checkedPadStore (v : Variant) (i : Fin 4)
    (found : HkdfBody.scalarStoreAt? (padStore v i).pc = some (padStore v i)) :
    (padStore v i).Registered HkdfBody.table := (HkdfBody.scalarStoreAt_registered found).2

private theorem checkedPadRows (v : Variant)
    (s0 : (padStore v 0).Registered HkdfBody.table) (s1 : (padStore v 1).Registered HkdfBody.table)
    (s2 : (padStore v 2).Registered HkdfBody.table) (s3 : (padStore v 3).Registered HkdfBody.table)
    (add : RegisterEffect.Registered HkdfBody.table (address v 4) (address v 4+4) (.write (fun _ => True)))
    (cmp : RegisterEffect.Registered HkdfBody.table (address v 4+4) (address v 4+8) (.write (fun _ => True)))
    (branch : (GuardOp.branch (.conditional 5) 2 ((layout v).branchDisp.signExtend 64)).Registered
      HkdfBody.table (address v 4+8)) : PadRows HkdfBody.table v := by
  refine ⟨?_,.cons (after := GuardOp.live) add (fun _ _ => trivial) (.cons cmp (fun _ _ => trivial) (.stop (live := GuardOp.live))),branch⟩
  intro ⟨i,hi⟩
  obtain (rfl | rfl | rfl | rfl) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  all_goals first | exact s0 | exact s1 | exact s2 | exact s3

theorem wrapperPadRows {v : Variant}
    (used : v ∈ [.v101270,.v1012f0,.v1014a0,.v101510]) : PadRows HkdfBody.table v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  all_goals
    apply checkedPadRows
    any_goals exact checkedPadStore _ _ rfl
    any_goals check_register_row
    exact GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl

set_option maxRecDepth 10000 in
theorem rekeyPadRows {v : Variant}
    (used : v ∈ [.v10e0d0,.v10e160]) : PadRows HkdfBody.table v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  all_goals
    apply checkedPadRows
    any_goals exact checkedPadStore _ _ rfl
    any_goals check_register_row
    exact GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl

end ProvableZdr.Gate.Proof.Crypto.HkdfRows

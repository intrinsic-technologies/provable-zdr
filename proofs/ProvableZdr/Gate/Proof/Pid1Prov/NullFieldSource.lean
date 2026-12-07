import ProvableZdr.Gate.Proof.Pid1Prov.NullField
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderField

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup AttestEnc

theorem nullCallReturns_of_source : NullCallReturns := by
  intro h s w j u es v body t q inv src sel pc run post path full last
  have entered := EncodeField.userData.entered inv src sel pc run post
  obtain ⟨front,ret,tail,cut,_,dest,rest,solo,_,_,_,ptr,_,cur,_⟩ :=
    exec_tstr (src := 0x40724f) (count := 9) (len := 14)
      (by decide) (by decide) (.inr (by decide)) (.inl (by decide)) (.inl (by decide)) attest_memcpy_specs.1
      path full entered.solo entered.rip entered.sp entered.di entered.si entered.dx entered.ptr entered.cap
      entered.cur entered.ret (.inl (by rw [last]; decide))
  exact ⟨front,ret,tail,cut,dest,rest,solo_selected solo,ptr,cur⟩

end ProvableZdr.Gate.Proof.Pid1Prov

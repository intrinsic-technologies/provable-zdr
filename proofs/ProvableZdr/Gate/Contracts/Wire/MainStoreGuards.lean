import ProvableZdr.Gate.Contracts.Wire.MainStoreRun

namespace ProvableZdr.Gate.Proof.GateCase
open LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

theorem MainRipStore.guard_at (row : MainRipStore) {t : KernelState}
    (pc : t.RIP = row.pc) (w : Writable Img.code t.external row.address (row.width / 8)) :
    Control.guards row.pc t row.location.body := by
  have g : Guard Img.code row.pre row.effect t t.external := by
    refine ⟨(forAllInputs_dataStorePre (addr := fun _ => row.address) pc).2 ⟨w.1,w.2.1⟩,?_⟩
    apply (writesOk_store_iff (a := row.address) (len := row.width / 8) ?_).2 w.2.2
    cases row <;> kernel_rfl
  cases row with
  | at400adb =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400ae2 =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400ae9 =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400af4 =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400aff =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400b0a =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400b15 =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400b20 =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400b2a =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400b35 =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400b40 =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400b4b =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400b56 =>
    have p84 : Img.place_f_400980.pc Img.Fn.f_400980.code 84 = 0x400ad8 := rfl
    have p85 : Img.place_f_400980.pc Img.Fn.f_400980.code 85 = 0x400adb := rfl
    have p86 : Img.place_f_400980.pc Img.Fn.f_400980.code 86 = 0x400ae2 := rfl
    have p87 : Img.place_f_400980.pc Img.Fn.f_400980.code 87 = 0x400ae9 := rfl
    have p88 : Img.place_f_400980.pc Img.Fn.f_400980.code 88 = 0x400af4 := rfl
    have p89 : Img.place_f_400980.pc Img.Fn.f_400980.code 89 = 0x400aff := rfl
    have p90 : Img.place_f_400980.pc Img.Fn.f_400980.code 90 = 0x400b0a := rfl
    have p91 : Img.place_f_400980.pc Img.Fn.f_400980.code 91 = 0x400b15 := rfl
    have p92 : Img.place_f_400980.pc Img.Fn.f_400980.code 92 = 0x400b20 := rfl
    have p93 : Img.place_f_400980.pc Img.Fn.f_400980.code 93 = 0x400b2a := rfl
    have p94 : Img.place_f_400980.pc Img.Fn.f_400980.code 94 = 0x400b35 := rfl
    have p95 : Img.place_f_400980.pc Img.Fn.f_400980.code 95 = 0x400b40 := rfl
    have p96 : Img.place_f_400980.pc Img.Fn.f_400980.code 96 = 0x400b4b := rfl
    have p97 : Img.place_f_400980.pc Img.Fn.f_400980.code 97 = 0x400b56 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b30,Control.guards,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97]
    exact g
  | at400d56 =>
    have p204 : Img.place_f_400980.pc Img.Fn.f_400980.code 204 = 0x400d56 := rfl
    have p205 : Img.place_f_400980.pc Img.Fn.f_400980.code 205 = 0x400d60 := rfl
    have p206 : Img.place_f_400980.pc Img.Fn.f_400980.code 206 = 0x400d62 := rfl
    have p207 : Img.place_f_400980.pc Img.Fn.f_400980.code 207 = 0x400d64 := rfl
    have p208 : Img.place_f_400980.pc Img.Fn.f_400980.code 208 = 0x400d6a := rfl
    have p209 : Img.place_f_400980.pc Img.Fn.f_400980.code 209 = 0x400d6e := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b76,Control.guards,p204,p205,p206,p207,p208,p209]
    exact g
  | at400d64 =>
    have p204 : Img.place_f_400980.pc Img.Fn.f_400980.code 204 = 0x400d56 := rfl
    have p205 : Img.place_f_400980.pc Img.Fn.f_400980.code 205 = 0x400d60 := rfl
    have p206 : Img.place_f_400980.pc Img.Fn.f_400980.code 206 = 0x400d62 := rfl
    have p207 : Img.place_f_400980.pc Img.Fn.f_400980.code 207 = 0x400d64 := rfl
    have p208 : Img.place_f_400980.pc Img.Fn.f_400980.code 208 = 0x400d6a := rfl
    have p209 : Img.place_f_400980.pc Img.Fn.f_400980.code 209 = 0x400d6e := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b76,Control.guards,p204,p205,p206,p207,p208,p209]
    exact g
  | at400fa2 =>
    have p333 : Img.place_f_400980.pc Img.Fn.f_400980.code 333 = 0x400f9f := rfl
    have p334 : Img.place_f_400980.pc Img.Fn.f_400980.code 334 = 0x400fa2 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b114,Control.guards,p333,p334]
    exact g
  | at400ff3 =>
    have p350 : Img.place_f_400980.pc Img.Fn.f_400980.code 350 = 0x400ff3 := rfl
    have p351 : Img.place_f_400980.pc Img.Fn.f_400980.code 351 = 0x400ff9 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b121,Control.guards,p350,p351]
    exact g
  | at400ff9 =>
    have p350 : Img.place_f_400980.pc Img.Fn.f_400980.code 350 = 0x400ff3 := rfl
    have p351 : Img.place_f_400980.pc Img.Fn.f_400980.code 351 = 0x400ff9 := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b121,Control.guards,p350,p351]
    exact g
  | at401061 =>
    have p377 : Img.place_f_400980.pc Img.Fn.f_400980.code 377 = 0x40105c := rfl
    have p378 : Img.place_f_400980.pc Img.Fn.f_400980.code 378 = 0x401061 := rfl
    have p379 : Img.place_f_400980.pc Img.Fn.f_400980.code 379 = 0x401068 := rfl
    have p380 : Img.place_f_400980.pc Img.Fn.f_400980.code 380 = 0x40106f := rfl
    have p381 : Img.place_f_400980.pc Img.Fn.f_400980.code 381 = 0x401074 := rfl
    have p382 : Img.place_f_400980.pc Img.Fn.f_400980.code 382 = 0x40107b := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b128,Control.guards,p377,p378,p379,p380,p381,p382]
    exact g
  | at401150 =>
    have p434 : Img.place_f_400980.pc Img.Fn.f_400980.code 434 = 0x40114b := rfl
    have p435 : Img.place_f_400980.pc Img.Fn.f_400980.code 435 = 0x401150 := rfl
    have p436 : Img.place_f_400980.pc Img.Fn.f_400980.code 436 = 0x401157 := rfl
    have p437 : Img.place_f_400980.pc Img.Fn.f_400980.code 437 = 0x40115e := rfl
    have p438 : Img.place_f_400980.pc Img.Fn.f_400980.code 438 = 0x401163 := rfl
    have p439 : Img.place_f_400980.pc Img.Fn.f_400980.code 439 = 0x40116a := rfl
    simp [MainRipStore.pc,MainRipStore.location,Img.Fn.f_400980.b139,Control.guards,p434,p435,p436,p437,p438,p439]
    exact g

inductive MainStorePair where
  | at400adb
  | at400ae2
  | at400ae9
  | at400af4
  | at400aff
  | at400b0a
  | at400b15
  | at400b20
  | at400b2a
  | at400b35
  | at400b40
  | at400b4b
  | at400ff3

def MainStorePair.source : MainStorePair → MainRipStore
  | .at400adb => .at400adb
  | .at400ae2 => .at400ae2
  | .at400ae9 => .at400ae9
  | .at400af4 => .at400af4
  | .at400aff => .at400aff
  | .at400b0a => .at400b0a
  | .at400b15 => .at400b15
  | .at400b20 => .at400b20
  | .at400b2a => .at400b2a
  | .at400b35 => .at400b35
  | .at400b40 => .at400b40
  | .at400b4b => .at400b4b
  | .at400ff3 => .at400ff3

def MainStorePair.destination : MainStorePair → MainRipStore
  | .at400adb => .at400ae2
  | .at400ae2 => .at400ae9
  | .at400ae9 => .at400af4
  | .at400af4 => .at400aff
  | .at400aff => .at400b0a
  | .at400b0a => .at400b15
  | .at400b15 => .at400b20
  | .at400b20 => .at400b2a
  | .at400b2a => .at400b35
  | .at400b35 => .at400b40
  | .at400b40 => .at400b4b
  | .at400b4b => .at400b56
  | .at400ff3 => .at400ff9

end ProvableZdr.Gate.Proof.GateCase

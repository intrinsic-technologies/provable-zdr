import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.StoreShapes

/-! # Pointer stores at the successor of an ordinary run

The 312 stores through a pointer or index register. One statement per function of
`Guard.storeResidue`; the module owns nothing else. Every PC is one located `DataStorePre` store
proved by one of the three shapes of `Guard.StoreShapes`, its site checked by `decide +kernel`:

* `bssStore` (296 PCs: 189 at the constant `0x44e040`, 107 in the phase frame);
* `callerStore` (12 PCs: out-parameters in the outstanding caller's frame, `f_405e70`, `f_406010`);
* `sessionStore` (4 PCs: the session block `0x403a81`–`0x403aaa`, RBX at the session object). -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Census CallSetup

private theorem loc_40042e : Control.locate 0x40042e = some
    ⟨⟨Img.Fn.f_400400.fn, Img.place_f_400400⟩, 2, 18,
      Img.Fn.f_400400.b2 Img.place_f_400400⟩ := by
  kernel_rfl

theorem storeGuard_40042e : ResidueGuard 0x40042e :=
  residue_at (p := 0x40042e) rfl loc_40042e fun r rip t frame k => by
    simp only [Img.Fn.f_400400.b2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400487 : Control.locate 0x400487 = some
    ⟨⟨Img.Fn.f_400400.fn, Img.place_f_400400⟩, 8, 42,
      Img.Fn.f_400400.b8 Img.place_f_400400⟩ := by
  kernel_rfl

theorem storeGuard_400487 : ResidueGuard 0x400487 :=
  residue_at (p := 0x400487) rfl loc_400487 fun r rip t frame k => by
    simp only [Img.Fn.f_400400.b8, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400699 : Control.locate 0x400699 = some
    ⟨⟨Img.Fn.f_4005f0.fn, Img.place_f_4005f0⟩, 12, 40,
      Img.Fn.f_4005f0.b12 Img.place_f_4005f0⟩ := by
  kernel_rfl

theorem storeGuard_400699 : ResidueGuard 0x400699 :=
  residue_at (p := 0x400699) rfl loc_400699 fun r rip t frame k => by
    simp only [Img.Fn.f_4005f0.b12, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400dda : Control.locate 0x400dda = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 84, 231,
      Img.Fn.f_400980.b84 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400dda : ResidueGuard 0x400dda :=
  residue_at (p := 0x400dda) rfl loc_400dda fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b84, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400df2 : Control.locate 0x400df2 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 87, 238,
      Img.Fn.f_400980.b87 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400df2 : ResidueGuard 0x400df2 :=
  residue_at (p := 0x400df2) rfl loc_400df2 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b87, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400df5 : Control.locate 0x400df5 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 87, 239,
      Img.Fn.f_400980.b87 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400df5 : ResidueGuard 0x400df5 :=
  residue_at (p := 0x400df5) rfl loc_400df5 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b87, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400df9 : Control.locate 0x400df9 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 87, 240,
      Img.Fn.f_400980.b87 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400df9 : ResidueGuard 0x400df9 :=
  residue_at (p := 0x400df9) rfl loc_400df9 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b87, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400dfd : Control.locate 0x400dfd = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 87, 241,
      Img.Fn.f_400980.b87 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400dfd : ResidueGuard 0x400dfd :=
  residue_at (p := 0x400dfd) rfl loc_400dfd fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b87, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400e01 : Control.locate 0x400e01 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 87, 242,
      Img.Fn.f_400980.b87 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400e01 : ResidueGuard 0x400e01 :=
  residue_at (p := 0x400e01) rfl loc_400e01 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b87, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400e05 : Control.locate 0x400e05 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 87, 243,
      Img.Fn.f_400980.b87 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400e05 : ResidueGuard 0x400e05 :=
  residue_at (p := 0x400e05) rfl loc_400e05 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b87, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400e09 : Control.locate 0x400e09 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 87, 244,
      Img.Fn.f_400980.b87 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400e09 : ResidueGuard 0x400e09 :=
  residue_at (p := 0x400e09) rfl loc_400e09 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b87, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400e0d : Control.locate 0x400e0d = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 87, 245,
      Img.Fn.f_400980.b87 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400e0d : ResidueGuard 0x400e0d :=
  residue_at (p := 0x400e0d) rfl loc_400e0d fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b87, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400eef : Control.locate 0x400eef = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 103, 293,
      Img.Fn.f_400980.b103 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400eef : ResidueGuard 0x400eef :=
  residue_at (p := 0x400eef) rfl loc_400eef fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b103, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400f07 : Control.locate 0x400f07 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 106, 300,
      Img.Fn.f_400980.b106 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400f07 : ResidueGuard 0x400f07 :=
  residue_at (p := 0x400f07) rfl loc_400f07 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b106, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400f0a : Control.locate 0x400f0a = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 106, 301,
      Img.Fn.f_400980.b106 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400f0a : ResidueGuard 0x400f0a :=
  residue_at (p := 0x400f0a) rfl loc_400f0a fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b106, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400f0e : Control.locate 0x400f0e = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 106, 302,
      Img.Fn.f_400980.b106 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400f0e : ResidueGuard 0x400f0e :=
  residue_at (p := 0x400f0e) rfl loc_400f0e fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b106, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400f12 : Control.locate 0x400f12 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 106, 303,
      Img.Fn.f_400980.b106 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400f12 : ResidueGuard 0x400f12 :=
  residue_at (p := 0x400f12) rfl loc_400f12 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b106, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400f16 : Control.locate 0x400f16 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 106, 304,
      Img.Fn.f_400980.b106 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400f16 : ResidueGuard 0x400f16 :=
  residue_at (p := 0x400f16) rfl loc_400f16 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b106, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400f1a : Control.locate 0x400f1a = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 106, 305,
      Img.Fn.f_400980.b106 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400f1a : ResidueGuard 0x400f1a :=
  residue_at (p := 0x400f1a) rfl loc_400f1a fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b106, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400f1e : Control.locate 0x400f1e = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 106, 306,
      Img.Fn.f_400980.b106 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400f1e : ResidueGuard 0x400f1e :=
  residue_at (p := 0x400f1e) rfl loc_400f1e fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b106, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_400f22 : Control.locate 0x400f22 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 106, 307,
      Img.Fn.f_400980.b106 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_400f22 : ResidueGuard 0x400f22 :=
  residue_at (p := 0x400f22) rfl loc_400f22 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b106, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40101c : Control.locate 0x40101c = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 124, 359,
      Img.Fn.f_400980.b124 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_40101c : ResidueGuard 0x40101c :=
  residue_at (p := 0x40101c) rfl loc_40101c fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b124, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401034 : Control.locate 0x401034 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 127, 366,
      Img.Fn.f_400980.b127 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401034 : ResidueGuard 0x401034 :=
  residue_at (p := 0x401034) rfl loc_401034 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b127, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401037 : Control.locate 0x401037 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 127, 367,
      Img.Fn.f_400980.b127 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401037 : ResidueGuard 0x401037 :=
  residue_at (p := 0x401037) rfl loc_401037 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b127, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40103b : Control.locate 0x40103b = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 127, 368,
      Img.Fn.f_400980.b127 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_40103b : ResidueGuard 0x40103b :=
  residue_at (p := 0x40103b) rfl loc_40103b fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b127, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40103f : Control.locate 0x40103f = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 127, 369,
      Img.Fn.f_400980.b127 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_40103f : ResidueGuard 0x40103f :=
  residue_at (p := 0x40103f) rfl loc_40103f fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b127, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401043 : Control.locate 0x401043 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 127, 370,
      Img.Fn.f_400980.b127 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401043 : ResidueGuard 0x401043 :=
  residue_at (p := 0x401043) rfl loc_401043 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b127, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401047 : Control.locate 0x401047 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 127, 371,
      Img.Fn.f_400980.b127 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401047 : ResidueGuard 0x401047 :=
  residue_at (p := 0x401047) rfl loc_401047 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b127, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40104b : Control.locate 0x40104b = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 127, 372,
      Img.Fn.f_400980.b127 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_40104b : ResidueGuard 0x40104b :=
  residue_at (p := 0x40104b) rfl loc_40104b fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b127, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40104f : Control.locate 0x40104f = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 127, 373,
      Img.Fn.f_400980.b127 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_40104f : ResidueGuard 0x40104f :=
  residue_at (p := 0x40104f) rfl loc_40104f fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b127, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401091 : Control.locate 0x401091 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 386,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401091 : ResidueGuard 0x401091 :=
  residue_at (p := 0x401091) rfl loc_401091 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401094 : Control.locate 0x401094 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 387,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401094 : ResidueGuard 0x401094 :=
  residue_at (p := 0x401094) rfl loc_401094 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401098 : Control.locate 0x401098 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 388,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401098 : ResidueGuard 0x401098 :=
  residue_at (p := 0x401098) rfl loc_401098 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40109c : Control.locate 0x40109c = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 389,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_40109c : ResidueGuard 0x40109c :=
  residue_at (p := 0x40109c) rfl loc_40109c fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010a0 : Control.locate 0x4010a0 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 390,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010a0 : ResidueGuard 0x4010a0 :=
  residue_at (p := 0x4010a0) rfl loc_4010a0 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010a4 : Control.locate 0x4010a4 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 391,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010a4 : ResidueGuard 0x4010a4 :=
  residue_at (p := 0x4010a4) rfl loc_4010a4 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010a8 : Control.locate 0x4010a8 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 392,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010a8 : ResidueGuard 0x4010a8 :=
  residue_at (p := 0x4010a8) rfl loc_4010a8 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010ac : Control.locate 0x4010ac = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 393,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010ac : ResidueGuard 0x4010ac :=
  residue_at (p := 0x4010ac) rfl loc_4010ac fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010b0 : Control.locate 0x4010b0 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 394,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010b0 : ResidueGuard 0x4010b0 :=
  residue_at (p := 0x4010b0) rfl loc_4010b0 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010b4 : Control.locate 0x4010b4 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 395,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010b4 : ResidueGuard 0x4010b4 :=
  residue_at (p := 0x4010b4) rfl loc_4010b4 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010b8 : Control.locate 0x4010b8 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 396,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010b8 : ResidueGuard 0x4010b8 :=
  residue_at (p := 0x4010b8) rfl loc_4010b8 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010bc : Control.locate 0x4010bc = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 397,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010bc : ResidueGuard 0x4010bc :=
  residue_at (p := 0x4010bc) rfl loc_4010bc fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010c0 : Control.locate 0x4010c0 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 398,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010c0 : ResidueGuard 0x4010c0 :=
  residue_at (p := 0x4010c0) rfl loc_4010c0 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010c4 : Control.locate 0x4010c4 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 399,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010c4 : ResidueGuard 0x4010c4 :=
  residue_at (p := 0x4010c4) rfl loc_4010c4 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010c8 : Control.locate 0x4010c8 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 400,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010c8 : ResidueGuard 0x4010c8 :=
  residue_at (p := 0x4010c8) rfl loc_4010c8 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010cc : Control.locate 0x4010cc = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 401,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010cc : ResidueGuard 0x4010cc :=
  residue_at (p := 0x4010cc) rfl loc_4010cc fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010d0 : Control.locate 0x4010d0 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 402,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010d0 : ResidueGuard 0x4010d0 :=
  residue_at (p := 0x4010d0) rfl loc_4010d0 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010d4 : Control.locate 0x4010d4 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 403,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010d4 : ResidueGuard 0x4010d4 :=
  residue_at (p := 0x4010d4) rfl loc_4010d4 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010d8 : Control.locate 0x4010d8 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 131, 404,
      Img.Fn.f_400980.b131 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010d8 : ResidueGuard 0x4010d8 :=
  residue_at (p := 0x4010d8) rfl loc_4010d8 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b131, Img.Fn.f_400980.b131_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4010ff : Control.locate 0x4010ff = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 134, 414,
      Img.Fn.f_400980.b134 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_4010ff : ResidueGuard 0x4010ff :=
  residue_at (p := 0x4010ff) rfl loc_4010ff fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b134, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401117 : Control.locate 0x401117 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 137, 421,
      Img.Fn.f_400980.b137 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401117 : ResidueGuard 0x401117 :=
  residue_at (p := 0x401117) rfl loc_401117 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b137, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40111a : Control.locate 0x40111a = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 137, 422,
      Img.Fn.f_400980.b137 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_40111a : ResidueGuard 0x40111a :=
  residue_at (p := 0x40111a) rfl loc_40111a fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b137, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40111e : Control.locate 0x40111e = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 137, 423,
      Img.Fn.f_400980.b137 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_40111e : ResidueGuard 0x40111e :=
  residue_at (p := 0x40111e) rfl loc_40111e fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b137, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401122 : Control.locate 0x401122 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 137, 424,
      Img.Fn.f_400980.b137 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401122 : ResidueGuard 0x401122 :=
  residue_at (p := 0x401122) rfl loc_401122 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b137, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401126 : Control.locate 0x401126 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 137, 425,
      Img.Fn.f_400980.b137 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401126 : ResidueGuard 0x401126 :=
  residue_at (p := 0x401126) rfl loc_401126 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b137, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40112a : Control.locate 0x40112a = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 137, 426,
      Img.Fn.f_400980.b137 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_40112a : ResidueGuard 0x40112a :=
  residue_at (p := 0x40112a) rfl loc_40112a fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b137, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40112e : Control.locate 0x40112e = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 137, 427,
      Img.Fn.f_400980.b137 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_40112e : ResidueGuard 0x40112e :=
  residue_at (p := 0x40112e) rfl loc_40112e fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b137, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401132 : Control.locate 0x401132 = some
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 137, 428,
      Img.Fn.f_400980.b137 Img.place_f_400980⟩ := by
  kernel_rfl

theorem storeGuard_401132 : ResidueGuard 0x401132 :=
  residue_at (p := 0x401132) rfl loc_401132 fun r rip t frame k => by
    simp only [Img.Fn.f_400980.b137, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401270 : Control.locate 0x401270 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 9, 49,
      Img.Fn.f_4011a0.b9 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_401270 : ResidueGuard 0x401270 :=
  residue_at (p := 0x401270) rfl loc_401270 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b9, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401280 : Control.locate 0x401280 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 11, 55,
      Img.Fn.f_4011a0.b11 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_401280 : ResidueGuard 0x401280 :=
  residue_at (p := 0x401280) rfl loc_401280 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b11, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401283 : Control.locate 0x401283 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 11, 56,
      Img.Fn.f_4011a0.b11 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_401283 : ResidueGuard 0x401283 :=
  residue_at (p := 0x401283) rfl loc_401283 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b11, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401287 : Control.locate 0x401287 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 11, 57,
      Img.Fn.f_4011a0.b11 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_401287 : ResidueGuard 0x401287 :=
  residue_at (p := 0x401287) rfl loc_401287 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b11, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40128b : Control.locate 0x40128b = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 11, 58,
      Img.Fn.f_4011a0.b11 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40128b : ResidueGuard 0x40128b :=
  residue_at (p := 0x40128b) rfl loc_40128b fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b11, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40128f : Control.locate 0x40128f = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 11, 59,
      Img.Fn.f_4011a0.b11 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40128f : ResidueGuard 0x40128f :=
  residue_at (p := 0x40128f) rfl loc_40128f fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b11, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401293 : Control.locate 0x401293 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 11, 60,
      Img.Fn.f_4011a0.b11 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_401293 : ResidueGuard 0x401293 :=
  residue_at (p := 0x401293) rfl loc_401293 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b11, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_401297 : Control.locate 0x401297 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 11, 61,
      Img.Fn.f_4011a0.b11 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_401297 : ResidueGuard 0x401297 :=
  residue_at (p := 0x401297) rfl loc_401297 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b11, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40129b : Control.locate 0x40129b = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 11, 62,
      Img.Fn.f_4011a0.b11 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40129b : ResidueGuard 0x40129b :=
  residue_at (p := 0x40129b) rfl loc_40129b fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b11, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4012c5 : Control.locate 0x4012c5 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 15, 71,
      Img.Fn.f_4011a0.b15 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4012c5 : ResidueGuard 0x4012c5 :=
  residue_at (p := 0x4012c5) rfl loc_4012c5 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b15, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4012d9 : Control.locate 0x4012d9 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 15, 73,
      Img.Fn.f_4011a0.b15 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4012d9 : ResidueGuard 0x4012d9 :=
  residue_at (p := 0x4012d9) rfl loc_4012d9 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b15, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4012e7 : Control.locate 0x4012e7 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 15, 75,
      Img.Fn.f_4011a0.b15 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4012e7 : ResidueGuard 0x4012e7 :=
  residue_at (p := 0x4012e7) rfl loc_4012e7 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b15, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4013c0 : Control.locate 0x4013c0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 24, 115,
      Img.Fn.f_4011a0.b24 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4013c0 : ResidueGuard 0x4013c0 :=
  residue_at (p := 0x4013c0) rfl loc_4013c0 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b24, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4013d0 : Control.locate 0x4013d0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 26, 121,
      Img.Fn.f_4011a0.b26 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4013d0 : ResidueGuard 0x4013d0 :=
  residue_at (p := 0x4013d0) rfl loc_4013d0 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b26, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4013d3 : Control.locate 0x4013d3 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 26, 122,
      Img.Fn.f_4011a0.b26 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4013d3 : ResidueGuard 0x4013d3 :=
  residue_at (p := 0x4013d3) rfl loc_4013d3 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b26, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4013d7 : Control.locate 0x4013d7 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 26, 123,
      Img.Fn.f_4011a0.b26 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4013d7 : ResidueGuard 0x4013d7 :=
  residue_at (p := 0x4013d7) rfl loc_4013d7 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b26, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4013db : Control.locate 0x4013db = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 26, 124,
      Img.Fn.f_4011a0.b26 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4013db : ResidueGuard 0x4013db :=
  residue_at (p := 0x4013db) rfl loc_4013db fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b26, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4013df : Control.locate 0x4013df = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 26, 125,
      Img.Fn.f_4011a0.b26 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4013df : ResidueGuard 0x4013df :=
  residue_at (p := 0x4013df) rfl loc_4013df fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b26, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4013e3 : Control.locate 0x4013e3 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 26, 126,
      Img.Fn.f_4011a0.b26 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4013e3 : ResidueGuard 0x4013e3 :=
  residue_at (p := 0x4013e3) rfl loc_4013e3 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b26, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4013e7 : Control.locate 0x4013e7 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 26, 127,
      Img.Fn.f_4011a0.b26 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4013e7 : ResidueGuard 0x4013e7 :=
  residue_at (p := 0x4013e7) rfl loc_4013e7 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b26, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4013eb : Control.locate 0x4013eb = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 26, 128,
      Img.Fn.f_4011a0.b26 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4013eb : ResidueGuard 0x4013eb :=
  residue_at (p := 0x4013eb) rfl loc_4013eb fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b26, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402976 : Control.locate 0x402976 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 849,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402976 : ResidueGuard 0x402976 :=
  residue_at (p := 0x402976) rfl loc_402976 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40297d : Control.locate 0x40297d = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 850,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40297d : ResidueGuard 0x40297d :=
  residue_at (p := 0x40297d) rfl loc_40297d fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402984 : Control.locate 0x402984 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 851,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402984 : ResidueGuard 0x402984 :=
  residue_at (p := 0x402984) rfl loc_402984 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40298b : Control.locate 0x40298b = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 852,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40298b : ResidueGuard 0x40298b :=
  residue_at (p := 0x40298b) rfl loc_40298b fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402992 : Control.locate 0x402992 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 853,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402992 : ResidueGuard 0x402992 :=
  residue_at (p := 0x402992) rfl loc_402992 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402999 : Control.locate 0x402999 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 854,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402999 : ResidueGuard 0x402999 :=
  residue_at (p := 0x402999) rfl loc_402999 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029a0 : Control.locate 0x4029a0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 855,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029a0 : ResidueGuard 0x4029a0 :=
  residue_at (p := 0x4029a0) rfl loc_4029a0 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029a7 : Control.locate 0x4029a7 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 856,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029a7 : ResidueGuard 0x4029a7 :=
  residue_at (p := 0x4029a7) rfl loc_4029a7 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029ae : Control.locate 0x4029ae = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 857,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029ae : ResidueGuard 0x4029ae :=
  residue_at (p := 0x4029ae) rfl loc_4029ae fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029b5 : Control.locate 0x4029b5 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 858,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029b5 : ResidueGuard 0x4029b5 :=
  residue_at (p := 0x4029b5) rfl loc_4029b5 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029bc : Control.locate 0x4029bc = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 859,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029bc : ResidueGuard 0x4029bc :=
  residue_at (p := 0x4029bc) rfl loc_4029bc fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029c3 : Control.locate 0x4029c3 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 860,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029c3 : ResidueGuard 0x4029c3 :=
  residue_at (p := 0x4029c3) rfl loc_4029c3 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029ca : Control.locate 0x4029ca = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 861,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029ca : ResidueGuard 0x4029ca :=
  residue_at (p := 0x4029ca) rfl loc_4029ca fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029d1 : Control.locate 0x4029d1 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 862,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029d1 : ResidueGuard 0x4029d1 :=
  residue_at (p := 0x4029d1) rfl loc_4029d1 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029d8 : Control.locate 0x4029d8 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 863,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029d8 : ResidueGuard 0x4029d8 :=
  residue_at (p := 0x4029d8) rfl loc_4029d8 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029df : Control.locate 0x4029df = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 864,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029df : ResidueGuard 0x4029df :=
  residue_at (p := 0x4029df) rfl loc_4029df fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029e6 : Control.locate 0x4029e6 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 865,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029e6 : ResidueGuard 0x4029e6 :=
  residue_at (p := 0x4029e6) rfl loc_4029e6 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029ed : Control.locate 0x4029ed = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 866,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029ed : ResidueGuard 0x4029ed :=
  residue_at (p := 0x4029ed) rfl loc_4029ed fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029f4 : Control.locate 0x4029f4 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 867,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029f4 : ResidueGuard 0x4029f4 :=
  residue_at (p := 0x4029f4) rfl loc_4029f4 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4029fb : Control.locate 0x4029fb = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 868,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4029fb : ResidueGuard 0x4029fb :=
  residue_at (p := 0x4029fb) rfl loc_4029fb fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a02 : Control.locate 0x402a02 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 869,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a02 : ResidueGuard 0x402a02 :=
  residue_at (p := 0x402a02) rfl loc_402a02 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a09 : Control.locate 0x402a09 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 870,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a09 : ResidueGuard 0x402a09 :=
  residue_at (p := 0x402a09) rfl loc_402a09 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a10 : Control.locate 0x402a10 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 871,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a10 : ResidueGuard 0x402a10 :=
  residue_at (p := 0x402a10) rfl loc_402a10 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a17 : Control.locate 0x402a17 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 872,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a17 : ResidueGuard 0x402a17 :=
  residue_at (p := 0x402a17) rfl loc_402a17 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a1e : Control.locate 0x402a1e = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 873,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a1e : ResidueGuard 0x402a1e :=
  residue_at (p := 0x402a1e) rfl loc_402a1e fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a25 : Control.locate 0x402a25 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 874,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a25 : ResidueGuard 0x402a25 :=
  residue_at (p := 0x402a25) rfl loc_402a25 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a2c : Control.locate 0x402a2c = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 875,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a2c : ResidueGuard 0x402a2c :=
  residue_at (p := 0x402a2c) rfl loc_402a2c fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a33 : Control.locate 0x402a33 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 876,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a33 : ResidueGuard 0x402a33 :=
  residue_at (p := 0x402a33) rfl loc_402a33 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a3a : Control.locate 0x402a3a = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 877,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a3a : ResidueGuard 0x402a3a :=
  residue_at (p := 0x402a3a) rfl loc_402a3a fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a41 : Control.locate 0x402a41 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 878,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a41 : ResidueGuard 0x402a41 :=
  residue_at (p := 0x402a41) rfl loc_402a41 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a48 : Control.locate 0x402a48 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 879,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a48 : ResidueGuard 0x402a48 :=
  residue_at (p := 0x402a48) rfl loc_402a48 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a4f : Control.locate 0x402a4f = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 60, 880,
      Img.Fn.f_4011a0.b60 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a4f : ResidueGuard 0x402a4f :=
  residue_at (p := 0x402a4f) rfl loc_402a4f fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b60, Img.Fn.f_4011a0.b60_1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a6f : Control.locate 0x402a6f = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 885,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a6f : ResidueGuard 0x402a6f :=
  residue_at (p := 0x402a6f) rfl loc_402a6f fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a76 : Control.locate 0x402a76 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 886,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a76 : ResidueGuard 0x402a76 :=
  residue_at (p := 0x402a76) rfl loc_402a76 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a7d : Control.locate 0x402a7d = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 887,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a7d : ResidueGuard 0x402a7d :=
  residue_at (p := 0x402a7d) rfl loc_402a7d fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a84 : Control.locate 0x402a84 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 888,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a84 : ResidueGuard 0x402a84 :=
  residue_at (p := 0x402a84) rfl loc_402a84 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a90 : Control.locate 0x402a90 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 890,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a90 : ResidueGuard 0x402a90 :=
  residue_at (p := 0x402a90) rfl loc_402a90 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402a9c : Control.locate 0x402a9c = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 892,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402a9c : ResidueGuard 0x402a9c :=
  residue_at (p := 0x402a9c) rfl loc_402a9c fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402aa8 : Control.locate 0x402aa8 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 894,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402aa8 : ResidueGuard 0x402aa8 :=
  residue_at (p := 0x402aa8) rfl loc_402aa8 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402ab5 : Control.locate 0x402ab5 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 896,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402ab5 : ResidueGuard 0x402ab5 :=
  residue_at (p := 0x402ab5) rfl loc_402ab5 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402ac2 : Control.locate 0x402ac2 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 898,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402ac2 : ResidueGuard 0x402ac2 :=
  residue_at (p := 0x402ac2) rfl loc_402ac2 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402acf : Control.locate 0x402acf = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 900,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402acf : ResidueGuard 0x402acf :=
  residue_at (p := 0x402acf) rfl loc_402acf fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402adc : Control.locate 0x402adc = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 902,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402adc : ResidueGuard 0x402adc :=
  residue_at (p := 0x402adc) rfl loc_402adc fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402ae9 : Control.locate 0x402ae9 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 904,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402ae9 : ResidueGuard 0x402ae9 :=
  residue_at (p := 0x402ae9) rfl loc_402ae9 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402af6 : Control.locate 0x402af6 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 906,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402af6 : ResidueGuard 0x402af6 :=
  residue_at (p := 0x402af6) rfl loc_402af6 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b06 : Control.locate 0x402b06 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 908,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b06 : ResidueGuard 0x402b06 :=
  residue_at (p := 0x402b06) rfl loc_402b06 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b16 : Control.locate 0x402b16 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 910,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b16 : ResidueGuard 0x402b16 :=
  residue_at (p := 0x402b16) rfl loc_402b16 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b25 : Control.locate 0x402b25 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 912,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b25 : ResidueGuard 0x402b25 :=
  residue_at (p := 0x402b25) rfl loc_402b25 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b34 : Control.locate 0x402b34 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 914,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b34 : ResidueGuard 0x402b34 :=
  residue_at (p := 0x402b34) rfl loc_402b34 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b43 : Control.locate 0x402b43 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 916,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b43 : ResidueGuard 0x402b43 :=
  residue_at (p := 0x402b43) rfl loc_402b43 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b52 : Control.locate 0x402b52 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 918,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b52 : ResidueGuard 0x402b52 :=
  residue_at (p := 0x402b52) rfl loc_402b52 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b5e : Control.locate 0x402b5e = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 920,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b5e : ResidueGuard 0x402b5e :=
  residue_at (p := 0x402b5e) rfl loc_402b5e fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b6a : Control.locate 0x402b6a = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 922,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b6a : ResidueGuard 0x402b6a :=
  residue_at (p := 0x402b6a) rfl loc_402b6a fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b76 : Control.locate 0x402b76 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 924,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b76 : ResidueGuard 0x402b76 :=
  residue_at (p := 0x402b76) rfl loc_402b76 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b82 : Control.locate 0x402b82 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 926,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b82 : ResidueGuard 0x402b82 :=
  residue_at (p := 0x402b82) rfl loc_402b82 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b8e : Control.locate 0x402b8e = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 928,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b8e : ResidueGuard 0x402b8e :=
  residue_at (p := 0x402b8e) rfl loc_402b8e fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b95 : Control.locate 0x402b95 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 929,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b95 : ResidueGuard 0x402b95 :=
  residue_at (p := 0x402b95) rfl loc_402b95 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402b9c : Control.locate 0x402b9c = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 930,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402b9c : ResidueGuard 0x402b9c :=
  residue_at (p := 0x402b9c) rfl loc_402b9c fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402ba3 : Control.locate 0x402ba3 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 931,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402ba3 : ResidueGuard 0x402ba3 :=
  residue_at (p := 0x402ba3) rfl loc_402ba3 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402baa : Control.locate 0x402baa = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 932,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402baa : ResidueGuard 0x402baa :=
  residue_at (p := 0x402baa) rfl loc_402baa fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402bb0 : Control.locate 0x402bb0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 933,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402bb0 : ResidueGuard 0x402bb0 :=
  residue_at (p := 0x402bb0) rfl loc_402bb0 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402bb6 : Control.locate 0x402bb6 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 934,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402bb6 : ResidueGuard 0x402bb6 :=
  residue_at (p := 0x402bb6) rfl loc_402bb6 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402bbc : Control.locate 0x402bbc = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 935,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402bbc : ResidueGuard 0x402bbc :=
  residue_at (p := 0x402bbc) rfl loc_402bbc fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402bc3 : Control.locate 0x402bc3 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 936,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402bc3 : ResidueGuard 0x402bc3 :=
  residue_at (p := 0x402bc3) rfl loc_402bc3 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402bca : Control.locate 0x402bca = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 937,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402bca : ResidueGuard 0x402bca :=
  residue_at (p := 0x402bca) rfl loc_402bca fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402bd1 : Control.locate 0x402bd1 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 61, 938,
      Img.Fn.f_4011a0.b61 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402bd1 : ResidueGuard 0x402bd1 :=
  residue_at (p := 0x402bd1) rfl loc_402bd1 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b61, Img.Fn.f_4011a0.b61_1, Img.Fn.f_4011a0.b61_2, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402c02 : Control.locate 0x402c02 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 64, 947,
      Img.Fn.f_4011a0.b64 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402c02 : ResidueGuard 0x402c02 :=
  residue_at (p := 0x402c02) rfl loc_402c02 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b64, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402cd7 : Control.locate 0x402cd7 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 74, 994,
      Img.Fn.f_4011a0.b74 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402cd7 : ResidueGuard 0x402cd7 :=
  residue_at (p := 0x402cd7) rfl loc_402cd7 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b74, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402d01 : Control.locate 0x402d01 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 75, 1004,
      Img.Fn.f_4011a0.b75 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402d01 : ResidueGuard 0x402d01 :=
  residue_at (p := 0x402d01) rfl loc_402d01 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b75, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402d4b : Control.locate 0x402d4b = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 78, 1018,
      Img.Fn.f_4011a0.b78 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402d4b : ResidueGuard 0x402d4b :=
  residue_at (p := 0x402d4b) rfl loc_402d4b fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b78, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402d52 : Control.locate 0x402d52 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 78, 1019,
      Img.Fn.f_4011a0.b78 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402d52 : ResidueGuard 0x402d52 :=
  residue_at (p := 0x402d52) rfl loc_402d52 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b78, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402d61 : Control.locate 0x402d61 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 78, 1021,
      Img.Fn.f_4011a0.b78 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402d61 : ResidueGuard 0x402d61 :=
  residue_at (p := 0x402d61) rfl loc_402d61 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b78, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402d70 : Control.locate 0x402d70 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 78, 1023,
      Img.Fn.f_4011a0.b78 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402d70 : ResidueGuard 0x402d70 :=
  residue_at (p := 0x402d70) rfl loc_402d70 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b78, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402d77 : Control.locate 0x402d77 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 78, 1024,
      Img.Fn.f_4011a0.b78 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402d77 : ResidueGuard 0x402d77 :=
  residue_at (p := 0x402d77) rfl loc_402d77 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b78, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_402e24 : Control.locate 0x402e24 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 82, 1048,
      Img.Fn.f_4011a0.b82 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_402e24 : ResidueGuard 0x402e24 :=
  residue_at (p := 0x402e24) rfl loc_402e24 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b82, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4030a5 : Control.locate 0x4030a5 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 113, 1148,
      Img.Fn.f_4011a0.b113 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4030a5 : ResidueGuard 0x4030a5 :=
  residue_at (p := 0x4030a5) rfl loc_4030a5 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b113, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4030aa : Control.locate 0x4030aa = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 113, 1149,
      Img.Fn.f_4011a0.b113 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4030aa : ResidueGuard 0x4030aa :=
  residue_at (p := 0x4030aa) rfl loc_4030aa fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b113, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4030af : Control.locate 0x4030af = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 113, 1150,
      Img.Fn.f_4011a0.b113 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4030af : ResidueGuard 0x4030af :=
  residue_at (p := 0x4030af) rfl loc_4030af fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b113, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4030b4 : Control.locate 0x4030b4 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 113, 1151,
      Img.Fn.f_4011a0.b113 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4030b4 : ResidueGuard 0x4030b4 :=
  residue_at (p := 0x4030b4) rfl loc_4030b4 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b113, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4030b9 : Control.locate 0x4030b9 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 113, 1152,
      Img.Fn.f_4011a0.b113 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4030b9 : ResidueGuard 0x4030b9 :=
  residue_at (p := 0x4030b9) rfl loc_4030b9 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b113, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4030be : Control.locate 0x4030be = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 113, 1153,
      Img.Fn.f_4011a0.b113 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4030be : ResidueGuard 0x4030be :=
  residue_at (p := 0x4030be) rfl loc_4030be fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b113, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4030c3 : Control.locate 0x4030c3 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 113, 1154,
      Img.Fn.f_4011a0.b113 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4030c3 : ResidueGuard 0x4030c3 :=
  residue_at (p := 0x4030c3) rfl loc_4030c3 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b113, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4030c8 : Control.locate 0x4030c8 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 113, 1155,
      Img.Fn.f_4011a0.b113 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4030c8 : ResidueGuard 0x4030c8 :=
  residue_at (p := 0x4030c8) rfl loc_4030c8 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b113, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403216 : Control.locate 0x403216 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 132, 1219,
      Img.Fn.f_4011a0.b132 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403216 : ResidueGuard 0x403216 :=
  residue_at (p := 0x403216) rfl loc_403216 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b132, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403227 : Control.locate 0x403227 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1222,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403227 : ResidueGuard 0x403227 :=
  residue_at (p := 0x403227) rfl loc_403227 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40322e : Control.locate 0x40322e = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1223,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40322e : ResidueGuard 0x40322e :=
  residue_at (p := 0x40322e) rfl loc_40322e fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403235 : Control.locate 0x403235 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1224,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403235 : ResidueGuard 0x403235 :=
  residue_at (p := 0x403235) rfl loc_403235 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40323c : Control.locate 0x40323c = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1225,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40323c : ResidueGuard 0x40323c :=
  residue_at (p := 0x40323c) rfl loc_40323c fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403243 : Control.locate 0x403243 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1226,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403243 : ResidueGuard 0x403243 :=
  residue_at (p := 0x403243) rfl loc_403243 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40324a : Control.locate 0x40324a = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1227,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40324a : ResidueGuard 0x40324a :=
  residue_at (p := 0x40324a) rfl loc_40324a fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403251 : Control.locate 0x403251 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1228,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403251 : ResidueGuard 0x403251 :=
  residue_at (p := 0x403251) rfl loc_403251 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403258 : Control.locate 0x403258 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1229,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403258 : ResidueGuard 0x403258 :=
  residue_at (p := 0x403258) rfl loc_403258 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40325f : Control.locate 0x40325f = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1230,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40325f : ResidueGuard 0x40325f :=
  residue_at (p := 0x40325f) rfl loc_40325f fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403266 : Control.locate 0x403266 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1231,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403266 : ResidueGuard 0x403266 :=
  residue_at (p := 0x403266) rfl loc_403266 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40326d : Control.locate 0x40326d = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1232,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40326d : ResidueGuard 0x40326d :=
  residue_at (p := 0x40326d) rfl loc_40326d fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403274 : Control.locate 0x403274 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1233,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403274 : ResidueGuard 0x403274 :=
  residue_at (p := 0x403274) rfl loc_403274 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40327b : Control.locate 0x40327b = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1234,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40327b : ResidueGuard 0x40327b :=
  residue_at (p := 0x40327b) rfl loc_40327b fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403282 : Control.locate 0x403282 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1235,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403282 : ResidueGuard 0x403282 :=
  residue_at (p := 0x403282) rfl loc_403282 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403289 : Control.locate 0x403289 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1236,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403289 : ResidueGuard 0x403289 :=
  residue_at (p := 0x403289) rfl loc_403289 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403290 : Control.locate 0x403290 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1237,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403290 : ResidueGuard 0x403290 :=
  residue_at (p := 0x403290) rfl loc_403290 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40329e : Control.locate 0x40329e = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 133, 1239,
      Img.Fn.f_4011a0.b133 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_40329e : ResidueGuard 0x40329e :=
  residue_at (p := 0x40329e) rfl loc_40329e fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b133, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4032bb : Control.locate 0x4032bb = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 136, 1245,
      Img.Fn.f_4011a0.b136 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4032bb : ResidueGuard 0x4032bb :=
  residue_at (p := 0x4032bb) rfl loc_4032bb fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b136, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4032d8 : Control.locate 0x4032d8 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 139, 1250,
      Img.Fn.f_4011a0.b139 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4032d8 : ResidueGuard 0x4032d8 :=
  residue_at (p := 0x4032d8) rfl loc_4032d8 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b139, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403334 : Control.locate 0x403334 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 142, 1272,
      Img.Fn.f_4011a0.b142 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403334 : ResidueGuard 0x403334 :=
  residue_at (p := 0x403334) rfl loc_403334 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b142, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403354 : Control.locate 0x403354 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 144, 1279,
      Img.Fn.f_4011a0.b144 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403354 : ResidueGuard 0x403354 :=
  residue_at (p := 0x403354) rfl loc_403354 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b144, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4033a0 : Control.locate 0x4033a0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 150, 1300,
      Img.Fn.f_4011a0.b150 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4033a0 : ResidueGuard 0x4033a0 :=
  residue_at (p := 0x4033a0) rfl loc_4033a0 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b150, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4033a8 : Control.locate 0x4033a8 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 150, 1301,
      Img.Fn.f_4011a0.b150 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4033a8 : ResidueGuard 0x4033a8 :=
  residue_at (p := 0x4033a8) rfl loc_4033a8 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b150, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4033b0 : Control.locate 0x4033b0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 150, 1302,
      Img.Fn.f_4011a0.b150 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4033b0 : ResidueGuard 0x4033b0 :=
  residue_at (p := 0x4033b0) rfl loc_4033b0 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b150, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4033b8 : Control.locate 0x4033b8 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 150, 1303,
      Img.Fn.f_4011a0.b150 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4033b8 : ResidueGuard 0x4033b8 :=
  residue_at (p := 0x4033b8) rfl loc_4033b8 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b150, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4033c0 : Control.locate 0x4033c0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 150, 1304,
      Img.Fn.f_4011a0.b150 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4033c0 : ResidueGuard 0x4033c0 :=
  residue_at (p := 0x4033c0) rfl loc_4033c0 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b150, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4033c8 : Control.locate 0x4033c8 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 150, 1305,
      Img.Fn.f_4011a0.b150 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4033c8 : ResidueGuard 0x4033c8 :=
  residue_at (p := 0x4033c8) rfl loc_4033c8 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b150, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4033d0 : Control.locate 0x4033d0 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 150, 1306,
      Img.Fn.f_4011a0.b150 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4033d0 : ResidueGuard 0x4033d0 :=
  residue_at (p := 0x4033d0) rfl loc_4033d0 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b150, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4033f6 : Control.locate 0x4033f6 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 152, 1314,
      Img.Fn.f_4011a0.b152 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4033f6 : ResidueGuard 0x4033f6 :=
  residue_at (p := 0x4033f6) rfl loc_4033f6 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b152, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4037bc : Control.locate 0x4037bc = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 176, 1467,
      Img.Fn.f_4011a0.b176 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4037bc : ResidueGuard 0x4037bc :=
  residue_at (p := 0x4037bc) rfl loc_4037bc fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b176, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4037ca : Control.locate 0x4037ca = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 176, 1469,
      Img.Fn.f_4011a0.b176 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4037ca : ResidueGuard 0x4037ca :=
  residue_at (p := 0x4037ca) rfl loc_4037ca fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b176, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4037ee : Control.locate 0x4037ee = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 179, 1476,
      Img.Fn.f_4011a0.b179 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4037ee : ResidueGuard 0x4037ee :=
  residue_at (p := 0x4037ee) rfl loc_4037ee fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b179, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403812 : Control.locate 0x403812 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 182, 1483,
      Img.Fn.f_4011a0.b182 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403812 : ResidueGuard 0x403812 :=
  residue_at (p := 0x403812) rfl loc_403812 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b182, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403874 : Control.locate 0x403874 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 192, 1505,
      Img.Fn.f_4011a0.b192 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403874 : ResidueGuard 0x403874 :=
  residue_at (p := 0x403874) rfl loc_403874 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b192, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4039a1 : Control.locate 0x4039a1 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 208, 1559,
      Img.Fn.f_4011a0.b208 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_4039a1 : ResidueGuard 0x4039a1 :=
  residue_at (p := 0x4039a1) rfl loc_4039a1 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b208, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403a1a : Control.locate 0x403a1a = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 216, 1585,
      Img.Fn.f_4011a0.b216 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403a1a : ResidueGuard 0x403a1a :=
  residue_at (p := 0x403a1a) rfl loc_403a1a fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b216, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403a81 : Control.locate 0x403a81 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 224, 1610,
      Img.Fn.f_4011a0.b224 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403a81 : ResidueGuard 0x403a81 :=
  residue_at (p := 0x403a81) rfl loc_403a81 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b224, Img.Fn.f_4011a0.b224_1, Control.guards]
    store_ops
    exact sessionStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403a88 : Control.locate 0x403a88 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 224, 1611,
      Img.Fn.f_4011a0.b224 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403a88 : ResidueGuard 0x403a88 :=
  residue_at (p := 0x403a88) rfl loc_403a88 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b224, Img.Fn.f_4011a0.b224_1, Control.guards]
    store_ops
    exact sessionStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403a99 : Control.locate 0x403a99 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 224, 1613,
      Img.Fn.f_4011a0.b224 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403a99 : ResidueGuard 0x403a99 :=
  residue_at (p := 0x403a99) rfl loc_403a99 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b224, Img.Fn.f_4011a0.b224_1, Control.guards]
    store_ops
    exact sessionStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_403aaa : Control.locate 0x403aaa = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 224, 1616,
      Img.Fn.f_4011a0.b224 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_403aaa : ResidueGuard 0x403aaa :=
  residue_at (p := 0x403aaa) rfl loc_403aaa fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b224, Img.Fn.f_4011a0.b224_1, Control.guards]
    store_ops
    exact sessionStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405d4a : Control.locate 0x405d4a = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 307, 2959,
      Img.Fn.f_4011a0.b307 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_405d4a : ResidueGuard 0x405d4a :=
  residue_at (p := 0x405d4a) rfl loc_405d4a fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b307, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405d59 : Control.locate 0x405d59 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 307, 2961,
      Img.Fn.f_4011a0.b307 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_405d59 : ResidueGuard 0x405d59 :=
  residue_at (p := 0x405d59) rfl loc_405d59 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b307, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405d60 : Control.locate 0x405d60 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 307, 2962,
      Img.Fn.f_4011a0.b307 Img.place_f_4011a0⟩ := by
  kernel_rfl

theorem storeGuard_405d60 : ResidueGuard 0x405d60 :=
  residue_at (p := 0x405d60) rfl loc_405d60 fun r rip t frame k => by
    simp only [Img.Fn.f_4011a0.b307, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405e96 : Control.locate 0x405e96 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 1, 11,
      Img.Fn.f_405e70.b1 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem storeGuard_405e96 : ResidueGuard 0x405e96 :=
  residue_at (p := 0x405e96) rfl loc_405e96 fun r rip t frame k => by
    simp only [Img.Fn.f_405e70.b1, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405ebc : Control.locate 0x405ebc = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 5, 22,
      Img.Fn.f_405e70.b5 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem storeGuard_405ebc : ResidueGuard 0x405ebc :=
  residue_at (p := 0x405ebc) rfl loc_405ebc fun r rip t frame k => by
    simp only [Img.Fn.f_405e70.b5, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405ebf : Control.locate 0x405ebf = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 5, 23,
      Img.Fn.f_405e70.b5 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem storeGuard_405ebf : ResidueGuard 0x405ebf :=
  residue_at (p := 0x405ebf) rfl loc_405ebf fun r rip t frame k => by
    simp only [Img.Fn.f_405e70.b5, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405ed1 : Control.locate 0x405ed1 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 7, 28,
      Img.Fn.f_405e70.b7 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem storeGuard_405ed1 : ResidueGuard 0x405ed1 :=
  residue_at (p := 0x405ed1) rfl loc_405ed1 fun r rip t frame k => by
    simp only [Img.Fn.f_405e70.b7, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405ed5 : Control.locate 0x405ed5 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 7, 29,
      Img.Fn.f_405e70.b7 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem storeGuard_405ed5 : ResidueGuard 0x405ed5 :=
  residue_at (p := 0x405ed5) rfl loc_405ed5 fun r rip t frame k => by
    simp only [Img.Fn.f_405e70.b7, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405f08 : Control.locate 0x405f08 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 12, 41,
      Img.Fn.f_405e70.b12 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem storeGuard_405f08 : ResidueGuard 0x405f08 :=
  residue_at (p := 0x405f08) rfl loc_405f08 fun r rip t frame k => by
    simp only [Img.Fn.f_405e70.b12, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405f1e : Control.locate 0x405f1e = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 15, 47,
      Img.Fn.f_405e70.b15 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem storeGuard_405f1e : ResidueGuard 0x405f1e :=
  residue_at (p := 0x405f1e) rfl loc_405f1e fun r rip t frame k => by
    simp only [Img.Fn.f_405e70.b15, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405fdd : Control.locate 0x405fdd = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 30, 99,
      Img.Fn.f_405e70.b30 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem storeGuard_405fdd : ResidueGuard 0x405fdd :=
  residue_at (p := 0x405fdd) rfl loc_405fdd fun r rip t frame k => by
    simp only [Img.Fn.f_405e70.b30, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405fe3 : Control.locate 0x405fe3 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 32, 101,
      Img.Fn.f_405e70.b32 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem storeGuard_405fe3 : ResidueGuard 0x405fe3 :=
  residue_at (p := 0x405fe3) rfl loc_405fe3 fun r rip t frame k => by
    simp only [Img.Fn.f_405e70.b32, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_405ff7 : Control.locate 0x405ff7 = some
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 33, 109,
      Img.Fn.f_405e70.b33 Img.place_f_405e70⟩ := by
  kernel_rfl

theorem storeGuard_405ff7 : ResidueGuard 0x405ff7 :=
  residue_at (p := 0x405ff7) rfl loc_405ff7 fun r rip t frame k => by
    simp only [Img.Fn.f_405e70.b33, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406023 : Control.locate 0x406023 = some
    ⟨⟨Img.Fn.f_406010.fn, Img.place_f_406010⟩, 1, 6,
      Img.Fn.f_406010.b1 Img.place_f_406010⟩ := by
  kernel_rfl

theorem storeGuard_406023 : ResidueGuard 0x406023 :=
  residue_at (p := 0x406023) rfl loc_406023 fun r rip t frame k => by
    simp only [Img.Fn.f_406010.b1, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406027 : Control.locate 0x406027 = some
    ⟨⟨Img.Fn.f_406010.fn, Img.place_f_406010⟩, 1, 7,
      Img.Fn.f_406010.b1 Img.place_f_406010⟩ := by
  kernel_rfl

theorem storeGuard_406027 : ResidueGuard 0x406027 :=
  residue_at (p := 0x406027) rfl loc_406027 fun r rip t frame k => by
    simp only [Img.Fn.f_406010.b1, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40603f : Control.locate 0x40603f = some
    ⟨⟨Img.Fn.f_406010.fn, Img.place_f_406010⟩, 4, 15,
      Img.Fn.f_406010.b4 Img.place_f_406010⟩ := by
  kernel_rfl

theorem storeGuard_40603f : ResidueGuard 0x40603f :=
  residue_at (p := 0x40603f) rfl loc_40603f fun r rip t frame k => by
    simp only [Img.Fn.f_406010.b4, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406043 : Control.locate 0x406043 = some
    ⟨⟨Img.Fn.f_406010.fn, Img.place_f_406010⟩, 4, 16,
      Img.Fn.f_406010.b4 Img.place_f_406010⟩ := by
  kernel_rfl

theorem storeGuard_406043 : ResidueGuard 0x406043 :=
  residue_at (p := 0x406043) rfl loc_406043 fun r rip t frame k => by
    simp only [Img.Fn.f_406010.b4, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406046 : Control.locate 0x406046 = some
    ⟨⟨Img.Fn.f_406010.fn, Img.place_f_406010⟩, 4, 17,
      Img.Fn.f_406010.b4 Img.place_f_406010⟩ := by
  kernel_rfl

theorem storeGuard_406046 : ResidueGuard 0x406046 :=
  residue_at (p := 0x406046) rfl loc_406046 fun r rip t frame k => by
    simp only [Img.Fn.f_406010.b4, Control.guards]
    store_ops
    exact callerStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4060a7 : Control.locate 0x4060a7 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 5, 22,
      Img.Fn.f_406060.b5 Img.place_f_406060⟩ := by
  kernel_rfl

theorem storeGuard_4060a7 : ResidueGuard 0x4060a7 :=
  residue_at (p := 0x4060a7) rfl loc_4060a7 fun r rip t frame k => by
    simp only [Img.Fn.f_406060.b5, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4060ad : Control.locate 0x4060ad = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 6, 24,
      Img.Fn.f_406060.b6 Img.place_f_406060⟩ := by
  kernel_rfl

theorem storeGuard_4060ad : ResidueGuard 0x4060ad :=
  residue_at (p := 0x4060ad) rfl loc_4060ad fun r rip t frame k => by
    simp only [Img.Fn.f_406060.b6, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4060b2 : Control.locate 0x4060b2 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 8, 26,
      Img.Fn.f_406060.b8 Img.place_f_406060⟩ := by
  kernel_rfl

theorem storeGuard_4060b2 : ResidueGuard 0x4060b2 :=
  residue_at (p := 0x4060b2) rfl loc_4060b2 fun r rip t frame k => by
    simp only [Img.Fn.f_406060.b8, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4060da : Control.locate 0x4060da = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 11, 39,
      Img.Fn.f_406060.b11 Img.place_f_406060⟩ := by
  kernel_rfl

theorem storeGuard_4060da : ResidueGuard 0x4060da :=
  residue_at (p := 0x4060da) rfl loc_4060da fun r rip t frame k => by
    simp only [Img.Fn.f_406060.b11, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40628c : Control.locate 0x40628c = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 57, 150,
      Img.Fn.f_406060.b57 Img.place_f_406060⟩ := by
  kernel_rfl

theorem storeGuard_40628c : ResidueGuard 0x40628c :=
  residue_at (p := 0x40628c) rfl loc_40628c fun r rip t frame k => by
    simp only [Img.Fn.f_406060.b57, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406295 : Control.locate 0x406295 = some
    ⟨⟨Img.Fn.f_406060.fn, Img.place_f_406060⟩, 58, 152,
      Img.Fn.f_406060.b58 Img.place_f_406060⟩ := by
  kernel_rfl

theorem storeGuard_406295 : ResidueGuard 0x406295 :=
  residue_at (p := 0x406295) rfl loc_406295 fun r rip t frame k => by
    simp only [Img.Fn.f_406060.b58, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4062e4 : Control.locate 0x4062e4 = some
    ⟨⟨Img.Fn.f_4062b0.fn, Img.place_f_4062b0⟩, 5, 15,
      Img.Fn.f_4062b0.b5 Img.place_f_4062b0⟩ := by
  kernel_rfl

theorem storeGuard_4062e4 : ResidueGuard 0x4062e4 :=
  residue_at (p := 0x4062e4) rfl loc_4062e4 fun r rip t frame k => by
    simp only [Img.Fn.f_4062b0.b5, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4062ea : Control.locate 0x4062ea = some
    ⟨⟨Img.Fn.f_4062b0.fn, Img.place_f_4062b0⟩, 6, 17,
      Img.Fn.f_4062b0.b6 Img.place_f_4062b0⟩ := by
  kernel_rfl

theorem storeGuard_4062ea : ResidueGuard 0x4062ea :=
  residue_at (p := 0x4062ea) rfl loc_4062ea fun r rip t frame k => by
    simp only [Img.Fn.f_4062b0.b6, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4062ef : Control.locate 0x4062ef = some
    ⟨⟨Img.Fn.f_4062b0.fn, Img.place_f_4062b0⟩, 7, 19,
      Img.Fn.f_4062b0.b7 Img.place_f_4062b0⟩ := by
  kernel_rfl

theorem storeGuard_4062ef : ResidueGuard 0x4062ef :=
  residue_at (p := 0x4062ef) rfl loc_4062ef fun r rip t frame k => by
    simp only [Img.Fn.f_4062b0.b7, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4062f7 : Control.locate 0x4062f7 = some
    ⟨⟨Img.Fn.f_4062b0.fn, Img.place_f_4062b0⟩, 8, 23,
      Img.Fn.f_4062b0.b8 Img.place_f_4062b0⟩ := by
  kernel_rfl

theorem storeGuard_4062f7 : ResidueGuard 0x4062f7 :=
  residue_at (p := 0x4062f7) rfl loc_4062f7 fun r rip t frame k => by
    simp only [Img.Fn.f_4062b0.b8, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4062fd : Control.locate 0x4062fd = some
    ⟨⟨Img.Fn.f_4062b0.fn, Img.place_f_4062b0⟩, 8, 25,
      Img.Fn.f_4062b0.b8 Img.place_f_4062b0⟩ := by
  kernel_rfl

theorem storeGuard_4062fd : ResidueGuard 0x4062fd :=
  residue_at (p := 0x4062fd) rfl loc_4062fd fun r rip t frame k => by
    simp only [Img.Fn.f_4062b0.b8, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406348 : Control.locate 0x406348 = some
    ⟨⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩, 5, 17,
      Img.Fn.f_406310.b5 Img.place_f_406310⟩ := by
  kernel_rfl

theorem storeGuard_406348 : ResidueGuard 0x406348 :=
  residue_at (p := 0x406348) rfl loc_406348 fun r rip t frame k => by
    simp only [Img.Fn.f_406310.b5, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40634e : Control.locate 0x40634e = some
    ⟨⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩, 6, 19,
      Img.Fn.f_406310.b6 Img.place_f_406310⟩ := by
  kernel_rfl

theorem storeGuard_40634e : ResidueGuard 0x40634e :=
  residue_at (p := 0x40634e) rfl loc_40634e fun r rip t frame k => by
    simp only [Img.Fn.f_406310.b6, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406351 : Control.locate 0x406351 = some
    ⟨⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩, 7, 20,
      Img.Fn.f_406310.b7 Img.place_f_406310⟩ := by
  kernel_rfl

theorem storeGuard_406351 : ResidueGuard 0x406351 :=
  residue_at (p := 0x406351) rfl loc_406351 fun r rip t frame k => by
    simp only [Img.Fn.f_406310.b7, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406373 : Control.locate 0x406373 = some
    ⟨⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩, 9, 31,
      Img.Fn.f_406310.b9 Img.place_f_406310⟩ := by
  kernel_rfl

theorem storeGuard_406373 : ResidueGuard 0x406373 :=
  residue_at (p := 0x406373) rfl loc_406373 fun r rip t frame k => by
    simp only [Img.Fn.f_406310.b9, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406389 : Control.locate 0x406389 = some
    ⟨⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩, 12, 39,
      Img.Fn.f_406310.b12 Img.place_f_406310⟩ := by
  kernel_rfl

theorem storeGuard_406389 : ResidueGuard 0x406389 :=
  residue_at (p := 0x406389) rfl loc_406389 fun r rip t frame k => by
    simp only [Img.Fn.f_406310.b12, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40638d : Control.locate 0x40638d = some
    ⟨⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩, 12, 40,
      Img.Fn.f_406310.b12 Img.place_f_406310⟩ := by
  kernel_rfl

theorem storeGuard_40638d : ResidueGuard 0x40638d :=
  residue_at (p := 0x40638d) rfl loc_40638d fun r rip t frame k => by
    simp only [Img.Fn.f_406310.b12, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406390 : Control.locate 0x406390 = some
    ⟨⟨Img.Fn.f_406310.fn, Img.place_f_406310⟩, 12, 41,
      Img.Fn.f_406310.b12 Img.place_f_406310⟩ := by
  kernel_rfl

theorem storeGuard_406390 : ResidueGuard 0x406390 :=
  residue_at (p := 0x406390) rfl loc_406390 fun r rip t frame k => by
    simp only [Img.Fn.f_406310.b12, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4063f6 : Control.locate 0x4063f6 = some
    ⟨⟨Img.Fn.f_4063b0.fn, Img.place_f_4063b0⟩, 6, 25,
      Img.Fn.f_4063b0.b6 Img.place_f_4063b0⟩ := by
  kernel_rfl

theorem storeGuard_4063f6 : ResidueGuard 0x4063f6 :=
  residue_at (p := 0x4063f6) rfl loc_4063f6 fun r rip t frame k => by
    simp only [Img.Fn.f_4063b0.b6, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40644d : Control.locate 0x40644d = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 6, 19,
      Img.Fn.f_406410.b6 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_40644d : ResidueGuard 0x40644d :=
  residue_at (p := 0x40644d) rfl loc_40644d fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b6, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406451 : Control.locate 0x406451 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 6, 20,
      Img.Fn.f_406410.b6 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_406451 : ResidueGuard 0x406451 :=
  residue_at (p := 0x406451) rfl loc_406451 fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b6, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406482 : Control.locate 0x406482 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 10, 34,
      Img.Fn.f_406410.b10 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_406482 : ResidueGuard 0x406482 :=
  residue_at (p := 0x406482) rfl loc_406482 fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b10, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406486 : Control.locate 0x406486 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 10, 35,
      Img.Fn.f_406410.b10 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_406486 : ResidueGuard 0x406486 :=
  residue_at (p := 0x406486) rfl loc_406486 fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b10, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406494 : Control.locate 0x406494 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 11, 39,
      Img.Fn.f_406410.b11 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_406494 : ResidueGuard 0x406494 :=
  residue_at (p := 0x406494) rfl loc_406494 fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b11, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40649b : Control.locate 0x40649b = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 12, 41,
      Img.Fn.f_406410.b12 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_40649b : ResidueGuard 0x40649b :=
  residue_at (p := 0x40649b) rfl loc_40649b fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b12, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4064ca : Control.locate 0x4064ca = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 17, 57,
      Img.Fn.f_406410.b17 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_4064ca : ResidueGuard 0x4064ca :=
  residue_at (p := 0x4064ca) rfl loc_4064ca fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b17, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4064ce : Control.locate 0x4064ce = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 17, 58,
      Img.Fn.f_406410.b17 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_4064ce : ResidueGuard 0x4064ce :=
  residue_at (p := 0x4064ce) rfl loc_4064ce fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b17, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4064f0 : Control.locate 0x4064f0 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 20, 69,
      Img.Fn.f_406410.b20 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_4064f0 : ResidueGuard 0x4064f0 :=
  residue_at (p := 0x4064f0) rfl loc_4064f0 fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b20, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4064f4 : Control.locate 0x4064f4 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 20, 70,
      Img.Fn.f_406410.b20 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_4064f4 : ResidueGuard 0x4064f4 :=
  residue_at (p := 0x4064f4) rfl loc_4064f4 fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b20, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406512 : Control.locate 0x406512 = some
    ⟨⟨Img.Fn.f_406410.fn, Img.place_f_406410⟩, 22, 80,
      Img.Fn.f_406410.b22 Img.place_f_406410⟩ := by
  kernel_rfl

theorem storeGuard_406512 : ResidueGuard 0x406512 :=
  residue_at (p := 0x406512) rfl loc_406512 fun r rip t frame k => by
    simp only [Img.Fn.f_406410.b22, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406566 : Control.locate 0x406566 = some
    ⟨⟨Img.Fn.f_406520.fn, Img.place_f_406520⟩, 6, 25,
      Img.Fn.f_406520.b6 Img.place_f_406520⟩ := by
  kernel_rfl

theorem storeGuard_406566 : ResidueGuard 0x406566 :=
  residue_at (p := 0x406566) rfl loc_406566 fun r rip t frame k => by
    simp only [Img.Fn.f_406520.b6, Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065d6 : Control.locate 0x4065d6 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 3,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065d6 : ResidueGuard 0x4065d6 :=
  residue_at (p := 0x4065d6) rfl loc_4065d6 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065da : Control.locate 0x4065da = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 4,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065da : ResidueGuard 0x4065da :=
  residue_at (p := 0x4065da) rfl loc_4065da fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065de : Control.locate 0x4065de = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 5,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065de : ResidueGuard 0x4065de :=
  residue_at (p := 0x4065de) rfl loc_4065de fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065e2 : Control.locate 0x4065e2 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 6,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065e2 : ResidueGuard 0x4065e2 :=
  residue_at (p := 0x4065e2) rfl loc_4065e2 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065e6 : Control.locate 0x4065e6 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 7,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065e6 : ResidueGuard 0x4065e6 :=
  residue_at (p := 0x4065e6) rfl loc_4065e6 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065ea : Control.locate 0x4065ea = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 8,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065ea : ResidueGuard 0x4065ea :=
  residue_at (p := 0x4065ea) rfl loc_4065ea fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065ee : Control.locate 0x4065ee = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 9,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065ee : ResidueGuard 0x4065ee :=
  residue_at (p := 0x4065ee) rfl loc_4065ee fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065f2 : Control.locate 0x4065f2 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 10,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065f2 : ResidueGuard 0x4065f2 :=
  residue_at (p := 0x4065f2) rfl loc_4065f2 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065f6 : Control.locate 0x4065f6 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 11,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065f6 : ResidueGuard 0x4065f6 :=
  residue_at (p := 0x4065f6) rfl loc_4065f6 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065fa : Control.locate 0x4065fa = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 12,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065fa : ResidueGuard 0x4065fa :=
  residue_at (p := 0x4065fa) rfl loc_4065fa fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4065fe : Control.locate 0x4065fe = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 13,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4065fe : ResidueGuard 0x4065fe :=
  residue_at (p := 0x4065fe) rfl loc_4065fe fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406602 : Control.locate 0x406602 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 14,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406602 : ResidueGuard 0x406602 :=
  residue_at (p := 0x406602) rfl loc_406602 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406606 : Control.locate 0x406606 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 15,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406606 : ResidueGuard 0x406606 :=
  residue_at (p := 0x406606) rfl loc_406606 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40660a : Control.locate 0x40660a = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 16,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40660a : ResidueGuard 0x40660a :=
  residue_at (p := 0x40660a) rfl loc_40660a fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40660e : Control.locate 0x40660e = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 17,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40660e : ResidueGuard 0x40660e :=
  residue_at (p := 0x40660e) rfl loc_40660e fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406612 : Control.locate 0x406612 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 18,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406612 : ResidueGuard 0x406612 :=
  residue_at (p := 0x406612) rfl loc_406612 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406616 : Control.locate 0x406616 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 19,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406616 : ResidueGuard 0x406616 :=
  residue_at (p := 0x406616) rfl loc_406616 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40661a : Control.locate 0x40661a = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 20,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40661a : ResidueGuard 0x40661a :=
  residue_at (p := 0x40661a) rfl loc_40661a fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40661e : Control.locate 0x40661e = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 21,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40661e : ResidueGuard 0x40661e :=
  residue_at (p := 0x40661e) rfl loc_40661e fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406622 : Control.locate 0x406622 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 22,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406622 : ResidueGuard 0x406622 :=
  residue_at (p := 0x406622) rfl loc_406622 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406626 : Control.locate 0x406626 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 23,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406626 : ResidueGuard 0x406626 :=
  residue_at (p := 0x406626) rfl loc_406626 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40662a : Control.locate 0x40662a = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 24,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40662a : ResidueGuard 0x40662a :=
  residue_at (p := 0x40662a) rfl loc_40662a fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40662e : Control.locate 0x40662e = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 25,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40662e : ResidueGuard 0x40662e :=
  residue_at (p := 0x40662e) rfl loc_40662e fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406632 : Control.locate 0x406632 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 26,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406632 : ResidueGuard 0x406632 :=
  residue_at (p := 0x406632) rfl loc_406632 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406636 : Control.locate 0x406636 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 27,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406636 : ResidueGuard 0x406636 :=
  residue_at (p := 0x406636) rfl loc_406636 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40663a : Control.locate 0x40663a = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 28,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40663a : ResidueGuard 0x40663a :=
  residue_at (p := 0x40663a) rfl loc_40663a fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40663e : Control.locate 0x40663e = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 29,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40663e : ResidueGuard 0x40663e :=
  residue_at (p := 0x40663e) rfl loc_40663e fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406642 : Control.locate 0x406642 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 30,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406642 : ResidueGuard 0x406642 :=
  residue_at (p := 0x406642) rfl loc_406642 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406646 : Control.locate 0x406646 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 31,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406646 : ResidueGuard 0x406646 :=
  residue_at (p := 0x406646) rfl loc_406646 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40664a : Control.locate 0x40664a = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 32,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40664a : ResidueGuard 0x40664a :=
  residue_at (p := 0x40664a) rfl loc_40664a fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40664e : Control.locate 0x40664e = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 33,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40664e : ResidueGuard 0x40664e :=
  residue_at (p := 0x40664e) rfl loc_40664e fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406652 : Control.locate 0x406652 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 34,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406652 : ResidueGuard 0x406652 :=
  residue_at (p := 0x406652) rfl loc_406652 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406656 : Control.locate 0x406656 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 35,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406656 : ResidueGuard 0x406656 :=
  residue_at (p := 0x406656) rfl loc_406656 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40665a : Control.locate 0x40665a = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 36,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40665a : ResidueGuard 0x40665a :=
  residue_at (p := 0x40665a) rfl loc_40665a fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40665e : Control.locate 0x40665e = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 37,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40665e : ResidueGuard 0x40665e :=
  residue_at (p := 0x40665e) rfl loc_40665e fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406662 : Control.locate 0x406662 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 38,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406662 : ResidueGuard 0x406662 :=
  residue_at (p := 0x406662) rfl loc_406662 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406666 : Control.locate 0x406666 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 39,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406666 : ResidueGuard 0x406666 :=
  residue_at (p := 0x406666) rfl loc_406666 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40666a : Control.locate 0x40666a = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 40,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40666a : ResidueGuard 0x40666a :=
  residue_at (p := 0x40666a) rfl loc_40666a fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40666e : Control.locate 0x40666e = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 41,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40666e : ResidueGuard 0x40666e :=
  residue_at (p := 0x40666e) rfl loc_40666e fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406672 : Control.locate 0x406672 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 42,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406672 : ResidueGuard 0x406672 :=
  residue_at (p := 0x406672) rfl loc_406672 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406676 : Control.locate 0x406676 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 43,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406676 : ResidueGuard 0x406676 :=
  residue_at (p := 0x406676) rfl loc_406676 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40667a : Control.locate 0x40667a = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 44,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40667a : ResidueGuard 0x40667a :=
  residue_at (p := 0x40667a) rfl loc_40667a fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40667e : Control.locate 0x40667e = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 45,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40667e : ResidueGuard 0x40667e :=
  residue_at (p := 0x40667e) rfl loc_40667e fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406682 : Control.locate 0x406682 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 46,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406682 : ResidueGuard 0x406682 :=
  residue_at (p := 0x406682) rfl loc_406682 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406686 : Control.locate 0x406686 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 47,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406686 : ResidueGuard 0x406686 :=
  residue_at (p := 0x406686) rfl loc_406686 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40668a : Control.locate 0x40668a = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 48,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40668a : ResidueGuard 0x40668a :=
  residue_at (p := 0x40668a) rfl loc_40668a fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40668e : Control.locate 0x40668e = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 49,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40668e : ResidueGuard 0x40668e :=
  residue_at (p := 0x40668e) rfl loc_40668e fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406692 : Control.locate 0x406692 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 50,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406692 : ResidueGuard 0x406692 :=
  residue_at (p := 0x406692) rfl loc_406692 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_406696 : Control.locate 0x406696 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 51,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_406696 : ResidueGuard 0x406696 :=
  residue_at (p := 0x406696) rfl loc_406696 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40669a : Control.locate 0x40669a = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 52,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40669a : ResidueGuard 0x40669a :=
  residue_at (p := 0x40669a) rfl loc_40669a fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_40669e : Control.locate 0x40669e = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 53,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_40669e : ResidueGuard 0x40669e :=
  residue_at (p := 0x40669e) rfl loc_40669e fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4066a2 : Control.locate 0x4066a2 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 54,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4066a2 : ResidueGuard 0x4066a2 :=
  residue_at (p := 0x4066a2) rfl loc_4066a2 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4066a6 : Control.locate 0x4066a6 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 55,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4066a6 : ResidueGuard 0x4066a6 :=
  residue_at (p := 0x4066a6) rfl loc_4066a6 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4066aa : Control.locate 0x4066aa = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 56,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4066aa : ResidueGuard 0x4066aa :=
  residue_at (p := 0x4066aa) rfl loc_4066aa fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4066ae : Control.locate 0x4066ae = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 57,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4066ae : ResidueGuard 0x4066ae :=
  residue_at (p := 0x4066ae) rfl loc_4066ae fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4066b2 : Control.locate 0x4066b2 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 58,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4066b2 : ResidueGuard 0x4066b2 :=
  residue_at (p := 0x4066b2) rfl loc_4066b2 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4066b6 : Control.locate 0x4066b6 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 59,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4066b6 : ResidueGuard 0x4066b6 :=
  residue_at (p := 0x4066b6) rfl loc_4066b6 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4066ba : Control.locate 0x4066ba = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 60,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4066ba : ResidueGuard 0x4066ba :=
  residue_at (p := 0x4066ba) rfl loc_4066ba fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4066be : Control.locate 0x4066be = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 61,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4066be : ResidueGuard 0x4066be :=
  residue_at (p := 0x4066be) rfl loc_4066be fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

private theorem loc_4066c2 : Control.locate 0x4066c2 = some
    ⟨⟨Img.Fn.f_4065d0.fn, Img.place_f_4065d0⟩, 2, 62,
      Img.Fn.f_4065d0.b2 Img.place_f_4065d0⟩ := by
  kernel_rfl

theorem storeGuard_4066c2 : ResidueGuard 0x4066c2 :=
  residue_at (p := 0x4066c2) rfl loc_4066c2 fun r rip t frame k => by
    simp only [Img.Fn.f_4065d0.b2, Img.Fn.f_4065d0.b2_1, Img.Fn.f_4065d0.b2_2, Img.Fn.f_4065d0.b2_3,
      Control.guards]
    store_ops
    exact bssStore r rip frame k (by decide +kernel) (fun _ => by store_mem)

theorem storeResidue_400400_guard : ∀ pc ∈ storeResidue_400400, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_400400, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact storeGuard_40042e
  · exact storeGuard_400487

theorem storeResidue_4005f0_guard : ∀ pc ∈ storeResidue_4005f0, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_4005f0, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  exact storeGuard_400699

theorem storeResidue_400980_guard : ∀ pc ∈ storeResidue_400980, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_400980, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeGuard_400dda
  · exact storeGuard_400df2
  · exact storeGuard_400df5
  · exact storeGuard_400df9
  · exact storeGuard_400dfd
  · exact storeGuard_400e01
  · exact storeGuard_400e05
  · exact storeGuard_400e09
  · exact storeGuard_400e0d
  · exact storeGuard_400eef
  · exact storeGuard_400f07
  · exact storeGuard_400f0a
  · exact storeGuard_400f0e
  · exact storeGuard_400f12
  · exact storeGuard_400f16
  · exact storeGuard_400f1a
  · exact storeGuard_400f1e
  · exact storeGuard_400f22
  · exact storeGuard_40101c
  · exact storeGuard_401034
  · exact storeGuard_401037
  · exact storeGuard_40103b
  · exact storeGuard_40103f
  · exact storeGuard_401043
  · exact storeGuard_401047
  · exact storeGuard_40104b
  · exact storeGuard_40104f
  · exact storeGuard_401091
  · exact storeGuard_401094
  · exact storeGuard_401098
  · exact storeGuard_40109c
  · exact storeGuard_4010a0
  · exact storeGuard_4010a4
  · exact storeGuard_4010a8
  · exact storeGuard_4010ac
  · exact storeGuard_4010b0
  · exact storeGuard_4010b4
  · exact storeGuard_4010b8
  · exact storeGuard_4010bc
  · exact storeGuard_4010c0
  · exact storeGuard_4010c4
  · exact storeGuard_4010c8
  · exact storeGuard_4010cc
  · exact storeGuard_4010d0
  · exact storeGuard_4010d4
  · exact storeGuard_4010d8
  · exact storeGuard_4010ff
  · exact storeGuard_401117
  · exact storeGuard_40111a
  · exact storeGuard_40111e
  · exact storeGuard_401122
  · exact storeGuard_401126
  · exact storeGuard_40112a
  · exact storeGuard_40112e
  · exact storeGuard_401132

theorem storeResidue_4011a0_guard : ∀ pc ∈ storeResidue_4011a0, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_4011a0, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeGuard_401270
  · exact storeGuard_401280
  · exact storeGuard_401283
  · exact storeGuard_401287
  · exact storeGuard_40128b
  · exact storeGuard_40128f
  · exact storeGuard_401293
  · exact storeGuard_401297
  · exact storeGuard_40129b
  · exact storeGuard_4012c5
  · exact storeGuard_4012d9
  · exact storeGuard_4012e7
  · exact storeGuard_4013c0
  · exact storeGuard_4013d0
  · exact storeGuard_4013d3
  · exact storeGuard_4013d7
  · exact storeGuard_4013db
  · exact storeGuard_4013df
  · exact storeGuard_4013e3
  · exact storeGuard_4013e7
  · exact storeGuard_4013eb
  · exact storeGuard_402976
  · exact storeGuard_40297d
  · exact storeGuard_402984
  · exact storeGuard_40298b
  · exact storeGuard_402992
  · exact storeGuard_402999
  · exact storeGuard_4029a0
  · exact storeGuard_4029a7
  · exact storeGuard_4029ae
  · exact storeGuard_4029b5
  · exact storeGuard_4029bc
  · exact storeGuard_4029c3
  · exact storeGuard_4029ca
  · exact storeGuard_4029d1
  · exact storeGuard_4029d8
  · exact storeGuard_4029df
  · exact storeGuard_4029e6
  · exact storeGuard_4029ed
  · exact storeGuard_4029f4
  · exact storeGuard_4029fb
  · exact storeGuard_402a02
  · exact storeGuard_402a09
  · exact storeGuard_402a10
  · exact storeGuard_402a17
  · exact storeGuard_402a1e
  · exact storeGuard_402a25
  · exact storeGuard_402a2c
  · exact storeGuard_402a33
  · exact storeGuard_402a3a
  · exact storeGuard_402a41
  · exact storeGuard_402a48
  · exact storeGuard_402a4f
  · exact storeGuard_402a6f
  · exact storeGuard_402a76
  · exact storeGuard_402a7d
  · exact storeGuard_402a84
  · exact storeGuard_402a90
  · exact storeGuard_402a9c
  · exact storeGuard_402aa8
  · exact storeGuard_402ab5
  · exact storeGuard_402ac2
  · exact storeGuard_402acf
  · exact storeGuard_402adc
  · exact storeGuard_402ae9
  · exact storeGuard_402af6
  · exact storeGuard_402b06
  · exact storeGuard_402b16
  · exact storeGuard_402b25
  · exact storeGuard_402b34
  · exact storeGuard_402b43
  · exact storeGuard_402b52
  · exact storeGuard_402b5e
  · exact storeGuard_402b6a
  · exact storeGuard_402b76
  · exact storeGuard_402b82
  · exact storeGuard_402b8e
  · exact storeGuard_402b95
  · exact storeGuard_402b9c
  · exact storeGuard_402ba3
  · exact storeGuard_402baa
  · exact storeGuard_402bb0
  · exact storeGuard_402bb6
  · exact storeGuard_402bbc
  · exact storeGuard_402bc3
  · exact storeGuard_402bca
  · exact storeGuard_402bd1
  · exact storeGuard_402c02
  · exact storeGuard_402cd7
  · exact storeGuard_402d01
  · exact storeGuard_402d4b
  · exact storeGuard_402d52
  · exact storeGuard_402d61
  · exact storeGuard_402d70
  · exact storeGuard_402d77
  · exact storeGuard_402e24
  · exact storeGuard_4030a5
  · exact storeGuard_4030aa
  · exact storeGuard_4030af
  · exact storeGuard_4030b4
  · exact storeGuard_4030b9
  · exact storeGuard_4030be
  · exact storeGuard_4030c3
  · exact storeGuard_4030c8
  · exact storeGuard_403216
  · exact storeGuard_403227
  · exact storeGuard_40322e
  · exact storeGuard_403235
  · exact storeGuard_40323c
  · exact storeGuard_403243
  · exact storeGuard_40324a
  · exact storeGuard_403251
  · exact storeGuard_403258
  · exact storeGuard_40325f
  · exact storeGuard_403266
  · exact storeGuard_40326d
  · exact storeGuard_403274
  · exact storeGuard_40327b
  · exact storeGuard_403282
  · exact storeGuard_403289
  · exact storeGuard_403290
  · exact storeGuard_40329e
  · exact storeGuard_4032bb
  · exact storeGuard_4032d8
  · exact storeGuard_403334
  · exact storeGuard_403354
  · exact storeGuard_4033a0
  · exact storeGuard_4033a8
  · exact storeGuard_4033b0
  · exact storeGuard_4033b8
  · exact storeGuard_4033c0
  · exact storeGuard_4033c8
  · exact storeGuard_4033d0
  · exact storeGuard_4033f6
  · exact storeGuard_4037bc
  · exact storeGuard_4037ca
  · exact storeGuard_4037ee
  · exact storeGuard_403812
  · exact storeGuard_403874
  · exact storeGuard_4039a1
  · exact storeGuard_403a1a
  · exact storeGuard_403a81
  · exact storeGuard_403a88
  · exact storeGuard_403a99
  · exact storeGuard_403aaa
  · exact storeGuard_405d4a
  · exact storeGuard_405d59
  · exact storeGuard_405d60

theorem storeResidue_405e70_guard : ∀ pc ∈ storeResidue_405e70, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_405e70, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeGuard_405e96
  · exact storeGuard_405ebc
  · exact storeGuard_405ebf
  · exact storeGuard_405ed1
  · exact storeGuard_405ed5
  · exact storeGuard_405f08
  · exact storeGuard_405f1e
  · exact storeGuard_405fdd
  · exact storeGuard_405fe3
  · exact storeGuard_405ff7

theorem storeResidue_406010_guard : ∀ pc ∈ storeResidue_406010, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_406010, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact storeGuard_406023
  · exact storeGuard_406027
  · exact storeGuard_40603f
  · exact storeGuard_406043
  · exact storeGuard_406046

theorem storeResidue_406060_guard : ∀ pc ∈ storeResidue_406060, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_406060, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeGuard_4060a7
  · exact storeGuard_4060ad
  · exact storeGuard_4060b2
  · exact storeGuard_4060da
  · exact storeGuard_40628c
  · exact storeGuard_406295

theorem storeResidue_4062b0_guard : ∀ pc ∈ storeResidue_4062b0, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_4062b0, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact storeGuard_4062e4
  · exact storeGuard_4062ea
  · exact storeGuard_4062ef
  · exact storeGuard_4062f7
  · exact storeGuard_4062fd

theorem storeResidue_406310_guard : ∀ pc ∈ storeResidue_406310, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_406310, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeGuard_406348
  · exact storeGuard_40634e
  · exact storeGuard_406351
  · exact storeGuard_406373
  · exact storeGuard_406389
  · exact storeGuard_40638d
  · exact storeGuard_406390

theorem storeResidue_4063b0_guard : ∀ pc ∈ storeResidue_4063b0, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_4063b0, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  exact storeGuard_4063f6

theorem storeResidue_406410_guard : ∀ pc ∈ storeResidue_406410, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_406410, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeGuard_40644d
  · exact storeGuard_406451
  · exact storeGuard_406482
  · exact storeGuard_406486
  · exact storeGuard_406494
  · exact storeGuard_40649b
  · exact storeGuard_4064ca
  · exact storeGuard_4064ce
  · exact storeGuard_4064f0
  · exact storeGuard_4064f4
  · exact storeGuard_406512

theorem storeResidue_406520_guard : ∀ pc ∈ storeResidue_406520, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_406520, List.mem_cons, List.not_mem_nil, or_false] at mem
  subst mem
  exact storeGuard_406566

theorem storeResidue_4065d0_guard : ∀ pc ∈ storeResidue_4065d0, ResidueGuard pc := by
  intro pc mem
  simp only [storeResidue_4065d0, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeGuard_4065d6
  · exact storeGuard_4065da
  · exact storeGuard_4065de
  · exact storeGuard_4065e2
  · exact storeGuard_4065e6
  · exact storeGuard_4065ea
  · exact storeGuard_4065ee
  · exact storeGuard_4065f2
  · exact storeGuard_4065f6
  · exact storeGuard_4065fa
  · exact storeGuard_4065fe
  · exact storeGuard_406602
  · exact storeGuard_406606
  · exact storeGuard_40660a
  · exact storeGuard_40660e
  · exact storeGuard_406612
  · exact storeGuard_406616
  · exact storeGuard_40661a
  · exact storeGuard_40661e
  · exact storeGuard_406622
  · exact storeGuard_406626
  · exact storeGuard_40662a
  · exact storeGuard_40662e
  · exact storeGuard_406632
  · exact storeGuard_406636
  · exact storeGuard_40663a
  · exact storeGuard_40663e
  · exact storeGuard_406642
  · exact storeGuard_406646
  · exact storeGuard_40664a
  · exact storeGuard_40664e
  · exact storeGuard_406652
  · exact storeGuard_406656
  · exact storeGuard_40665a
  · exact storeGuard_40665e
  · exact storeGuard_406662
  · exact storeGuard_406666
  · exact storeGuard_40666a
  · exact storeGuard_40666e
  · exact storeGuard_406672
  · exact storeGuard_406676
  · exact storeGuard_40667a
  · exact storeGuard_40667e
  · exact storeGuard_406682
  · exact storeGuard_406686
  · exact storeGuard_40668a
  · exact storeGuard_40668e
  · exact storeGuard_406692
  · exact storeGuard_406696
  · exact storeGuard_40669a
  · exact storeGuard_40669e
  · exact storeGuard_4066a2
  · exact storeGuard_4066a6
  · exact storeGuard_4066aa
  · exact storeGuard_4066ae
  · exact storeGuard_4066b2
  · exact storeGuard_4066b6
  · exact storeGuard_4066ba
  · exact storeGuard_4066be
  · exact storeGuard_4066c2

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard

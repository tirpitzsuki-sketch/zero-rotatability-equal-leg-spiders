import Spider.Certificates

/-! Fixed integer witnesses; every proof below is kernel checked.
Source SHA-256: 1b519a6a1536f35e263ad51a3a7e98a9eb55b84d01b7de156276d485440b41c1
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Spider.CertificateData

def witness_007_001 : CheckedCertificate :=
  ⟨⟨7, 1, 7, [8, 0, 14, 1, 13, 2, 12, 3, 7, 9, 6, 10, 5, 11, 4]⟩, by decide +kernel⟩

def witness_007_002 : CheckedCertificate :=
  ⟨⟨7, 2, 6, [6, 11, 0, 14, 1, 13, 3, 12, 7, 5, 8, 4, 10, 2, 9]⟩, by decide +kernel⟩

def witness_007_003 : CheckedCertificate :=
  ⟨⟨7, 3, 7, [8, 2, 11, 0, 14, 1, 13, 3, 7, 9, 6, 10, 5, 12, 4]⟩, by decide +kernel⟩

def witness_007_004 : CheckedCertificate :=
  ⟨⟨7, 4, 6, [6, 7, 1, 13, 0, 14, 3, 10, 8, 5, 9, 4, 12, 2, 11]⟩, by decide +kernel⟩

def witness_007_005 : CheckedCertificate :=
  ⟨⟨7, 5, 7, [8, 2, 11, 1, 13, 0, 14, 3, 7, 9, 6, 10, 5, 12, 4]⟩, by decide +kernel⟩

def data007 : List CheckedCertificate :=
  [witness_007_001,
   witness_007_002,
   witness_007_003,
   witness_007_004,
   witness_007_005]

theorem data007_keys :
    (data007.map (fun c => c.val.key)) =
      (List.range 5).map (fun i => (7, i + 1)) := by decide +kernel

end Spider.CertificateData

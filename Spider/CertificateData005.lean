import Spider.Certificates

/-! Fixed integer witnesses; every proof below is kernel checked.
Source SHA-256: 1b519a6a1536f35e263ad51a3a7e98a9eb55b84d01b7de156276d485440b41c1
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Spider.CertificateData

def witness_005_001 : CheckedCertificate :=
  ⟨⟨5, 1, 5, [6, 0, 10, 1, 9, 2, 5, 7, 4, 8, 3]⟩, by decide +kernel⟩

def witness_005_002 : CheckedCertificate :=
  ⟨⟨5, 2, 4, [4, 7, 0, 10, 1, 9, 5, 3, 8, 2, 6]⟩, by decide +kernel⟩

def witness_005_003 : CheckedCertificate :=
  ⟨⟨5, 3, 5, [6, 1, 9, 0, 10, 3, 5, 7, 4, 8, 2]⟩, by decide +kernel⟩

def data005 : List CheckedCertificate :=
  [witness_005_001,
   witness_005_002,
   witness_005_003]

theorem data005_keys :
    (data005.map (fun c => c.val.key)) =
      (List.range 3).map (fun i => (5, i + 1)) := by decide +kernel

end Spider.CertificateData

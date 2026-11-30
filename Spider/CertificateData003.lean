import Spider.Certificates

/-! Fixed integer witnesses; every proof below is kernel checked.
Source SHA-256: 1b519a6a1536f35e263ad51a3a7e98a9eb55b84d01b7de156276d485440b41c1
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Spider.CertificateData

def witness_003_001 : CheckedCertificate :=
  ⟨⟨3, 1, 3, [4, 0, 6, 1, 3, 5, 2]⟩, by decide +kernel⟩

def data003 : List CheckedCertificate :=
  [witness_003_001]

theorem data003_keys :
    (data003.map (fun c => c.val.key)) =
      (List.range 1).map (fun i => (3, i + 1)) := by decide +kernel

end Spider.CertificateData

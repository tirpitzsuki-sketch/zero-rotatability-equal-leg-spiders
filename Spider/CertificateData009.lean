import Spider.Certificates

/-! Fixed integer witnesses; every proof below is kernel checked.
Source SHA-256: 1b519a6a1536f35e263ad51a3a7e98a9eb55b84d01b7de156276d485440b41c1
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Spider.CertificateData

def witness_009_001 : CheckedCertificate :=
  ⟨⟨9, 1, 9, [10, 0, 18, 1, 17, 2, 16, 3, 15, 4, 9, 11, 8, 12, 7, 13, 6, 14, 5]⟩, by decide +kernel⟩

def witness_009_002 : CheckedCertificate :=
  ⟨⟨9, 2, 8, [8, 11, 0, 18, 1, 17, 2, 16, 3, 15, 9, 7, 14, 4, 13, 5, 10, 6, 12]⟩, by decide +kernel⟩

def witness_009_003 : CheckedCertificate :=
  ⟨⟨9, 3, 9, [10, 1, 17, 0, 18, 3, 15, 2, 16, 5, 9, 11, 8, 12, 7, 13, 6, 14, 4]⟩, by decide +kernel⟩

def witness_009_004 : CheckedCertificate :=
  ⟨⟨9, 4, 8, [8, 9, 1, 17, 0, 18, 3, 16, 2, 14, 10, 7, 11, 6, 12, 5, 15, 4, 13]⟩, by decide +kernel⟩

def witness_009_005 : CheckedCertificate :=
  ⟨⟨9, 5, 9, [10, 2, 15, 1, 17, 0, 18, 3, 14, 5, 9, 11, 8, 12, 7, 13, 6, 16, 4]⟩, by decide +kernel⟩

def witness_009_006 : CheckedCertificate :=
  ⟨⟨9, 6, 8, [8, 9, 1, 16, 3, 17, 0, 18, 2, 14, 10, 7, 11, 6, 12, 5, 15, 4, 13]⟩, by decide +kernel⟩

def witness_009_007 : CheckedCertificate :=
  ⟨⟨9, 7, 9, [10, 2, 14, 3, 16, 1, 17, 0, 18, 4, 9, 11, 8, 12, 7, 13, 6, 15, 5]⟩, by decide +kernel⟩

def data009 : List CheckedCertificate :=
  [witness_009_001,
   witness_009_002,
   witness_009_003,
   witness_009_004,
   witness_009_005,
   witness_009_006,
   witness_009_007]

theorem data009_keys :
    (data009.map (fun c => c.val.key)) =
      (List.range 7).map (fun i => (9, i + 1)) := by decide +kernel

end Spider.CertificateData

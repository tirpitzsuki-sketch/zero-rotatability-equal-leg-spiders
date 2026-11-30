import Spider.Certificates

/-! Fixed integer witnesses; every proof below is kernel checked.
Source SHA-256: 1b519a6a1536f35e263ad51a3a7e98a9eb55b84d01b7de156276d485440b41c1
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Spider.CertificateData

def witness_011_001 : CheckedCertificate :=
  ⟨⟨11, 1, 11, [12, 0, 22, 1, 21, 2, 20, 3, 19, 4, 18, 5, 11, 13, 10, 14, 9, 15, 8, 16, 7, 17, 6]⟩, by decide +kernel⟩

def witness_011_002 : CheckedCertificate :=
  ⟨⟨11, 2, 10, [10, 13, 0, 22, 1, 21, 2, 20, 3, 19, 4, 18, 11, 9, 16, 5, 17, 7, 12, 8, 14, 6, 15]⟩, by decide +kernel⟩

def witness_011_003 : CheckedCertificate :=
  ⟨⟨11, 3, 11, [12, 1, 21, 0, 22, 3, 20, 2, 18, 4, 19, 6, 11, 13, 10, 14, 9, 15, 8, 16, 7, 17, 5]⟩, by decide +kernel⟩

def witness_011_004 : CheckedCertificate :=
  ⟨⟨11, 4, 10, [10, 11, 1, 21, 0, 22, 3, 19, 2, 20, 5, 16, 12, 9, 13, 8, 14, 7, 15, 6, 18, 4, 17]⟩, by decide +kernel⟩

def witness_011_005 : CheckedCertificate :=
  ⟨⟨11, 5, 11, [12, 1, 20, 3, 21, 0, 22, 2, 18, 4, 19, 6, 11, 13, 10, 14, 9, 15, 8, 16, 7, 17, 5]⟩, by decide +kernel⟩

def witness_011_006 : CheckedCertificate :=
  ⟨⟨11, 6, 10, [10, 11, 2, 20, 1, 21, 0, 22, 5, 18, 6, 16, 12, 9, 13, 8, 14, 7, 15, 4, 19, 3, 17]⟩, by decide +kernel⟩

def witness_011_007 : CheckedCertificate :=
  ⟨⟨11, 7, 11, [12, 1, 20, 4, 18, 3, 21, 0, 22, 2, 19, 6, 11, 13, 10, 14, 9, 15, 8, 16, 7, 17, 5]⟩, by decide +kernel⟩

def witness_011_008 : CheckedCertificate :=
  ⟨⟨11, 8, 10, [10, 11, 2, 18, 3, 20, 1, 21, 0, 22, 4, 16, 12, 9, 13, 8, 14, 7, 15, 5, 19, 6, 17]⟩, by decide +kernel⟩

def witness_011_009 : CheckedCertificate :=
  ⟨⟨11, 9, 11, [12, 3, 18, 2, 19, 6, 20, 1, 21, 0, 22, 4, 11, 13, 10, 14, 9, 15, 8, 16, 5, 17, 7]⟩, by decide +kernel⟩

def data011 : List CheckedCertificate :=
  [witness_011_001,
   witness_011_002,
   witness_011_003,
   witness_011_004,
   witness_011_005,
   witness_011_006,
   witness_011_007,
   witness_011_008,
   witness_011_009]

theorem data011_keys :
    (data011.map (fun c => c.val.key)) =
      (List.range 9).map (fun i => (11, i + 1)) := by decide +kernel

end Spider.CertificateData

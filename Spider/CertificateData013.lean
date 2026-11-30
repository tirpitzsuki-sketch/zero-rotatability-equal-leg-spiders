import Spider.Certificates

/-! Fixed integer witnesses; every proof below is kernel checked.
Source SHA-256: 1b519a6a1536f35e263ad51a3a7e98a9eb55b84d01b7de156276d485440b41c1
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Spider.CertificateData

def witness_013_001 : CheckedCertificate :=
  ⟨⟨13, 1, 13, [14, 0, 26, 1, 25, 2, 24, 3, 23, 4, 22, 5, 21, 6, 13, 15, 12, 16, 11, 17, 10, 18, 9, 19, 8, 20, 7]⟩, by decide +kernel⟩

def witness_013_002 : CheckedCertificate :=
  ⟨⟨13, 2, 12, [12, 15, 0, 26, 1, 25, 2, 24, 3, 23, 4, 22, 5, 21, 13, 11, 17, 8, 16, 9, 14, 10, 20, 6, 19, 7, 18]⟩, by decide +kernel⟩

def witness_013_003 : CheckedCertificate :=
  ⟨⟨13, 3, 13, [14, 1, 25, 0, 26, 3, 23, 2, 24, 5, 21, 4, 22, 7, 13, 15, 12, 16, 11, 17, 10, 18, 9, 19, 8, 20, 6]⟩, by decide +kernel⟩

def witness_013_004 : CheckedCertificate :=
  ⟨⟨13, 4, 12, [12, 13, 1, 25, 0, 26, 3, 24, 2, 22, 4, 23, 6, 19, 14, 11, 15, 10, 16, 9, 17, 8, 18, 7, 21, 5, 20]⟩, by decide +kernel⟩

def witness_013_005 : CheckedCertificate :=
  ⟨⟨13, 5, 13, [14, 2, 25, 3, 24, 0, 26, 1, 21, 4, 23, 5, 20, 7, 13, 15, 12, 16, 11, 17, 10, 18, 9, 19, 8, 22, 6]⟩, by decide +kernel⟩

def witness_013_006 : CheckedCertificate :=
  ⟨⟨13, 6, 12, [12, 13, 1, 24, 3, 25, 0, 26, 2, 22, 4, 23, 6, 19, 14, 11, 15, 10, 16, 9, 17, 8, 18, 7, 21, 5, 20]⟩, by decide +kernel⟩

def witness_013_007 : CheckedCertificate :=
  ⟨⟨13, 7, 13, [14, 2, 25, 5, 20, 3, 24, 0, 26, 1, 23, 4, 22, 6, 13, 15, 12, 16, 11, 17, 10, 18, 9, 19, 8, 21, 7]⟩, by decide +kernel⟩

def witness_013_008 : CheckedCertificate :=
  ⟨⟨13, 8, 12, [12, 13, 1, 24, 4, 22, 3, 25, 0, 26, 2, 23, 6, 19, 14, 11, 15, 10, 16, 9, 17, 8, 18, 7, 21, 5, 20]⟩, by decide +kernel⟩

def witness_013_009 : CheckedCertificate :=
  ⟨⟨13, 9, 13, [14, 2, 25, 3, 20, 5, 23, 4, 24, 0, 26, 1, 22, 6, 13, 15, 12, 16, 11, 17, 10, 18, 9, 19, 8, 21, 7]⟩, by decide +kernel⟩

def witness_013_010 : CheckedCertificate :=
  ⟨⟨13, 10, 12, [12, 13, 2, 24, 4, 23, 5, 22, 1, 25, 0, 26, 3, 19, 14, 11, 15, 10, 16, 9, 17, 8, 18, 6, 21, 7, 20]⟩, by decide +kernel⟩

def witness_013_011 : CheckedCertificate :=
  ⟨⟨13, 11, 13, [14, 13, 23, 3, 22, 6, 20, 2, 24, 1, 25, 0, 26, 5, 12, 15, 11, 16, 10, 17, 9, 18, 7, 19, 4, 21, 8]⟩, by decide +kernel⟩

def data013 : List CheckedCertificate :=
  [witness_013_001,
   witness_013_002,
   witness_013_003,
   witness_013_004,
   witness_013_005,
   witness_013_006,
   witness_013_007,
   witness_013_008,
   witness_013_009,
   witness_013_010,
   witness_013_011]

theorem data013_keys :
    (data013.map (fun c => c.val.key)) =
      (List.range 11).map (fun i => (13, i + 1)) := by decide +kernel

end Spider.CertificateData

import Spider.Certificates

/-! Fixed integer witnesses; every proof below is kernel checked.
Source SHA-256: 1b519a6a1536f35e263ad51a3a7e98a9eb55b84d01b7de156276d485440b41c1
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Spider.CertificateData

def witness_015_001 : CheckedCertificate :=
  ⟨⟨15, 1, 15, [16, 0, 30, 1, 29, 2, 28, 3, 27, 4, 26, 5, 25, 6, 24, 7, 15, 17, 14, 18, 13, 19, 12, 20, 11, 21, 10, 22, 9, 23, 8]⟩, by decide +kernel⟩

def witness_015_002 : CheckedCertificate :=
  ⟨⟨15, 2, 14, [14, 17, 0, 30, 1, 29, 2, 28, 3, 27, 4, 26, 5, 25, 6, 24, 15, 13, 20, 9, 19, 10, 18, 12, 16, 11, 23, 7, 22, 8, 21]⟩, by decide +kernel⟩

def witness_015_003 : CheckedCertificate :=
  ⟨⟨15, 3, 15, [16, 1, 29, 0, 30, 3, 28, 2, 26, 4, 27, 6, 24, 5, 25, 8, 15, 17, 14, 18, 13, 19, 12, 20, 11, 21, 10, 22, 9, 23, 7]⟩, by decide +kernel⟩

def witness_015_004 : CheckedCertificate :=
  ⟨⟨15, 4, 14, [14, 15, 1, 29, 0, 30, 3, 28, 2, 26, 4, 27, 6, 25, 5, 23, 16, 13, 17, 12, 18, 11, 19, 10, 20, 9, 21, 8, 24, 7, 22]⟩, by decide +kernel⟩

def witness_015_005 : CheckedCertificate :=
  ⟨⟨15, 5, 15, [16, 1, 28, 3, 29, 0, 30, 2, 26, 4, 27, 6, 24, 5, 25, 8, 15, 17, 14, 18, 13, 19, 12, 20, 11, 21, 10, 22, 9, 23, 7]⟩, by decide +kernel⟩

def witness_015_006 : CheckedCertificate :=
  ⟨⟨15, 6, 14, [14, 15, 1, 28, 3, 29, 0, 30, 2, 26, 4, 27, 6, 25, 5, 23, 16, 13, 17, 12, 18, 11, 19, 10, 20, 9, 21, 8, 24, 7, 22]⟩, by decide +kernel⟩

def witness_015_007 : CheckedCertificate :=
  ⟨⟨15, 7, 15, [16, 1, 28, 4, 26, 3, 29, 0, 30, 2, 27, 6, 24, 5, 25, 8, 15, 17, 14, 18, 13, 19, 12, 20, 11, 21, 10, 22, 9, 23, 7]⟩, by decide +kernel⟩

def witness_015_008 : CheckedCertificate :=
  ⟨⟨15, 8, 14, [14, 15, 1, 28, 4, 26, 3, 29, 0, 30, 2, 27, 6, 25, 5, 23, 16, 13, 17, 12, 18, 11, 19, 10, 20, 9, 21, 8, 24, 7, 22]⟩, by decide +kernel⟩

def witness_015_009 : CheckedCertificate :=
  ⟨⟨15, 9, 15, [16, 2, 29, 3, 27, 4, 23, 6, 28, 0, 30, 1, 26, 5, 25, 7, 15, 17, 14, 18, 13, 19, 12, 20, 11, 21, 10, 22, 9, 24, 8]⟩, by decide +kernel⟩

def witness_015_010 : CheckedCertificate :=
  ⟨⟨15, 10, 14, [14, 15, 1, 28, 4, 25, 6, 26, 3, 29, 0, 30, 2, 27, 5, 23, 16, 13, 17, 12, 18, 11, 19, 10, 20, 9, 21, 8, 24, 7, 22]⟩, by decide +kernel⟩

def witness_015_011 : CheckedCertificate :=
  ⟨⟨15, 11, 15, [16, 15, 28, 1, 27, 3, 26, 6, 25, 4, 29, 0, 30, 2, 24, 8, 14, 17, 13, 18, 12, 19, 11, 20, 10, 21, 9, 23, 5, 22, 7]⟩, by decide +kernel⟩

def witness_015_012 : CheckedCertificate :=
  ⟨⟨15, 12, 14, [14, 15, 13, 16, 12, 17, 11, 18, 10, 19, 8, 28, 0, 30, 1, 25, 24, 3, 29, 2, 27, 4, 26, 7, 23, 5, 22, 9, 21, 6, 20]⟩, by decide +kernel⟩

def witness_015_013 : CheckedCertificate :=
  ⟨⟨15, 13, 15, [16, 15, 17, 14, 18, 13, 19, 12, 20, 10, 28, 1, 29, 0, 30, 4, 7, 23, 6, 27, 2, 26, 3, 25, 5, 24, 9, 21, 8, 22, 11]⟩, by decide +kernel⟩

def data015 : List CheckedCertificate :=
  [witness_015_001,
   witness_015_002,
   witness_015_003,
   witness_015_004,
   witness_015_005,
   witness_015_006,
   witness_015_007,
   witness_015_008,
   witness_015_009,
   witness_015_010,
   witness_015_011,
   witness_015_012,
   witness_015_013]

theorem data015_keys :
    (data015.map (fun c => c.val.key)) =
      (List.range 13).map (fun i => (15, i + 1)) := by decide +kernel

end Spider.CertificateData

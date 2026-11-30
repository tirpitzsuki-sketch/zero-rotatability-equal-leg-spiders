import Spider.BridgeData79
import Spider.BridgeData97
import Spider.BridgeData99
import Spider.BridgeData101
import Spider.BridgeData103
import Spider.BridgeData105
import Spider.Attach
import Spider.Leaf

namespace Spider.BridgeData

def all : List CheckedCertificate := data79 ++ data97 ++ data99 ++ data101 ++ data103 ++ data105

def expectedKeys : List (Nat × Nat) :=
  ((List.range' 72 6).map fun e => (79,e)) ++
  [48,49,50,51,52].flatMap (fun m =>
    (List.range' (12*(m/7)-8) ((2*m-6)-(12*(m/7)-8))).map fun e => (2*m+1,e))

theorem count : all.length=108 := by decide +kernel

theorem exact_keys : all.map (fun c => c.val.key)=expectedKeys := by decide +kernel

theorem no_duplicate_keys : (all.map (fun c => c.val.key)).Nodup := by
  rw [exact_keys]
  decide +kernel

end Spider.BridgeData

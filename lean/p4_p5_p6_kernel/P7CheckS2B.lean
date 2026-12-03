import P7Core
import P7CertData1
import P7CertData2

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

open Meaning P4Kernel P6Kernel P7Kernel P7CertData1 P7CertData2

namespace P7Kernel

theorem chk_s2_4 :
    orbUs.getD 4 [] = expandHist (orbXs.getD 4 []) ∧
    (orbUs.getD 4 []).length = 19 ∧
    checkS2Tree (orbUs.getD 4 []) (List.replicate 19 none) s2Tree_4 = true := by
  decide

theorem chk_s2_5 :
    orbUs.getD 5 [] = expandHist (orbXs.getD 5 []) ∧
    (orbUs.getD 5 []).length = 19 ∧
    checkS2Tree (orbUs.getD 5 []) (List.replicate 19 none) s2Tree_5 = true := by
  decide

theorem chk_s2_6 :
    orbUs.getD 6 [] = expandHist (orbXs.getD 6 []) ∧
    (orbUs.getD 6 []).length = 19 ∧
    checkS2Tree (orbUs.getD 6 []) (List.replicate 19 none) s2Tree_6 = true := by
  decide

theorem chk_s2_7 :
    orbUs.getD 7 [] = expandHist (orbXs.getD 7 []) ∧
    (orbUs.getD 7 []).length = 19 ∧
    checkS2Tree (orbUs.getD 7 []) (List.replicate 19 none) s2Tree_7 = true := by
  decide

end P7Kernel

import P7Core
import P7CertData1
import P7CertData2

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

open Meaning P4Kernel P6Kernel P7Kernel P7CertData1 P7CertData2

namespace P7Kernel

theorem chk_s2_0 :
    orbUs.getD 0 [] = expandHist (orbXs.getD 0 []) ∧
    (orbUs.getD 0 []).length = 19 ∧
    checkS2Tree (orbUs.getD 0 []) (List.replicate 19 none) s2Tree_0 = true := by
  decide

theorem chk_s2_1 :
    orbUs.getD 1 [] = expandHist (orbXs.getD 1 []) ∧
    (orbUs.getD 1 []).length = 19 ∧
    checkS2Tree (orbUs.getD 1 []) (List.replicate 19 none) s2Tree_1 = true := by
  decide

theorem chk_s2_2 :
    orbUs.getD 2 [] = expandHist (orbXs.getD 2 []) ∧
    (orbUs.getD 2 []).length = 19 ∧
    checkS2Tree (orbUs.getD 2 []) (List.replicate 19 none) s2Tree_2 = true := by
  decide

theorem chk_s2_3 :
    orbUs.getD 3 [] = expandHist (orbXs.getD 3 []) ∧
    (orbUs.getD 3 []).length = 19 ∧
    checkS2Tree (orbUs.getD 3 []) (List.replicate 19 none) s2Tree_3 = true := by
  decide

end P7Kernel

import P7Core
import P7CertData1
import P7CertData2

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

open Meaning P4Kernel P6Kernel P7Kernel P7CertData1 P7CertData2

namespace P7Kernel

theorem chk_s2_8 :
    orbUs.getD 8 [] = expandHist (orbXs.getD 8 []) ∧
    (orbUs.getD 8 []).length = 19 ∧
    checkS2Tree (orbUs.getD 8 []) (List.replicate 19 none) s2Tree_8 = true := by
  decide

theorem chk_s2_9 :
    orbUs.getD 9 [] = expandHist (orbXs.getD 9 []) ∧
    (orbUs.getD 9 []).length = 19 ∧
    checkS2Tree (orbUs.getD 9 []) (List.replicate 19 none) s2Tree_9 = true := by
  decide

theorem chk_s2_10 :
    orbUs.getD 10 [] = expandHist (orbXs.getD 10 []) ∧
    (orbUs.getD 10 []).length = 19 ∧
    checkS2Tree (orbUs.getD 10 []) (List.replicate 19 none) s2Tree_10 = true := by
  decide

end P7Kernel

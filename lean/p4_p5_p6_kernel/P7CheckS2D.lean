import P7Core
import P7CertData1
import P7CertData2

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

open Meaning P4Kernel P6Kernel P7Kernel P7CertData1 P7CertData2

namespace P7Kernel

theorem chk_s2_11 :
    orbUs.getD 11 [] = expandHist (orbXs.getD 11 []) ∧
    (orbUs.getD 11 []).length = 19 ∧
    checkS2Tree (orbUs.getD 11 []) (List.replicate 19 none) s2Tree_11 = true := by
  decide

theorem chk_s2_12 :
    orbUs.getD 12 [] = expandHist (orbXs.getD 12 []) ∧
    (orbUs.getD 12 []).length = 19 ∧
    checkS2Tree (orbUs.getD 12 []) (List.replicate 19 none) s2Tree_12 = true := by
  decide

end P7Kernel

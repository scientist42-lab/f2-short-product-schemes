import P7Core
import P7CertData1

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

open Meaning P4Kernel P6Kernel P7Kernel P7CertData1

namespace P7Kernel

def rowColsP7 : List (List (Nat × List Nat)) := buildS1RowCols rowChunks

theorem chk_rows_idx :
    ∀ r : Fin nr, (r.val / 32 < rowChunks.length) ∧ (r.val % 32 < (rowChunks.getD (r.val / 32) []).length) := by
  decide

private theorem chk_rowChunk_0 : rowChunk_0.all checkS1Row = true := by decide
private theorem chk_rowChunk_1 : rowChunk_1.all checkS1Row = true := by decide
private theorem chk_rowChunk_2 : rowChunk_2.all checkS1Row = true := by decide
private theorem chk_rowChunk_3 : rowChunk_3.all checkS1Row = true := by decide
private theorem chk_rowChunk_4 : rowChunk_4.all checkS1Row = true := by decide
private theorem chk_rowChunk_5 : rowChunk_5.all checkS1Row = true := by decide
private theorem chk_rowChunk_6 : rowChunk_6.all checkS1Row = true := by decide
private theorem chk_rowChunk_7 : rowChunk_7.all checkS1Row = true := by decide
private theorem chk_rowChunk_8 : rowChunk_8.all checkS1Row = true := by decide
private theorem chk_rowChunk_9 : rowChunk_9.all checkS1Row = true := by decide
private theorem chk_rowChunk_10 : rowChunk_10.all checkS1Row = true := by decide
private theorem chk_rowChunk_11 : rowChunk_11.all checkS1Row = true := by decide
private theorem chk_rowChunk_12 : rowChunk_12.all checkS1Row = true := by decide

theorem chk_rows_ok : ∀ ch ∈ rowChunks, ∀ row ∈ ch, checkS1Row row = true := by
  intro ch hch row hrow
  simp only [rowChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp chk_rowChunk_0 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_1 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_2 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_3 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_4 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_5 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_6 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_7 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_8 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_9 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_10 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_11 row hrow
  · exact List.all_eq_true.mp chk_rowChunk_12 row hrow

theorem chk_trunk :
    checkS1Tree 19 nr rowColsP7 orbXs subBoxes (List.replicate 31 0) (List.replicate 31 19) trunk = true := by
  decide

private theorem chk_sub_0 :
    let box := subBoxes.getD 0 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_0 = true := by
  decide
private theorem chk_sub_1 :
    let box := subBoxes.getD 1 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_1 = true := by
  decide
private theorem chk_sub_2 :
    let box := subBoxes.getD 2 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_2 = true := by
  decide
private theorem chk_sub_3 :
    let box := subBoxes.getD 3 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_3 = true := by
  decide
private theorem chk_sub_4 :
    let box := subBoxes.getD 4 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_4 = true := by
  decide
private theorem chk_sub_5 :
    let box := subBoxes.getD 5 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_5 = true := by
  decide
private theorem chk_sub_6 :
    let box := subBoxes.getD 6 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_6 = true := by
  decide
private theorem chk_sub_7 :
    let box := subBoxes.getD 7 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_7 = true := by
  decide
private theorem chk_sub_8 :
    let box := subBoxes.getD 8 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_8 = true := by
  decide
private theorem chk_sub_9 :
    let box := subBoxes.getD 9 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_9 = true := by
  decide
private theorem chk_sub_10 :
    let box := subBoxes.getD 10 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_10 = true := by
  decide
private theorem chk_sub_11 :
    let box := subBoxes.getD 11 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_11 = true := by
  decide
private theorem chk_sub_12 :
    let box := subBoxes.getD 12 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_12 = true := by
  decide
private theorem chk_sub_13 :
    let box := subBoxes.getD 13 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_13 = true := by
  decide
private theorem chk_sub_14 :
    let box := subBoxes.getD 14 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_14 = true := by
  decide
private theorem chk_sub_15 :
    let box := subBoxes.getD 15 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_15 = true := by
  decide
private theorem chk_sub_16 :
    let box := subBoxes.getD 16 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_16 = true := by
  decide
private theorem chk_sub_17 :
    let box := subBoxes.getD 17 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_17 = true := by
  decide
private theorem chk_sub_18 :
    let box := subBoxes.getD 18 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_18 = true := by
  decide
private theorem chk_sub_19 :
    let box := subBoxes.getD 19 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_19 = true := by
  decide
private theorem chk_sub_20 :
    let box := subBoxes.getD 20 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_20 = true := by
  decide
private theorem chk_sub_21 :
    let box := subBoxes.getD 21 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_21 = true := by
  decide
private theorem chk_sub_22 :
    let box := subBoxes.getD 22 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_22 = true := by
  decide
private theorem chk_sub_23 :
    let box := subBoxes.getD 23 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_23 = true := by
  decide
private theorem chk_sub_24 :
    let box := subBoxes.getD 24 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_24 = true := by
  decide
private theorem chk_sub_25 :
    let box := subBoxes.getD 25 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_25 = true := by
  decide
private theorem chk_sub_26 :
    let box := subBoxes.getD 26 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_26 = true := by
  decide
private theorem chk_sub_27 :
    let box := subBoxes.getD 27 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_27 = true := by
  decide
private theorem chk_sub_28 :
    let box := subBoxes.getD 28 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_28 = true := by
  decide
private theorem chk_sub_29 :
    let box := subBoxes.getD 29 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_29 = true := by
  decide
private theorem chk_sub_30 :
    let box := subBoxes.getD 30 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_30 = true := by
  decide
private theorem chk_sub_31 :
    let box := subBoxes.getD 31 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_31 = true := by
  decide
private theorem chk_sub_32 :
    let box := subBoxes.getD 32 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_32 = true := by
  decide
private theorem chk_sub_33 :
    let box := subBoxes.getD 33 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_33 = true := by
  decide
private theorem chk_sub_34 :
    let box := subBoxes.getD 34 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_34 = true := by
  decide
private theorem chk_sub_35 :
    let box := subBoxes.getD 35 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_35 = true := by
  decide
private theorem chk_sub_36 :
    let box := subBoxes.getD 36 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_36 = true := by
  decide
private theorem chk_sub_37 :
    let box := subBoxes.getD 37 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_37 = true := by
  decide
private theorem chk_sub_38 :
    let box := subBoxes.getD 38 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_38 = true := by
  decide
private theorem chk_sub_39 :
    let box := subBoxes.getD 39 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_39 = true := by
  decide
private theorem chk_sub_40 :
    let box := subBoxes.getD 40 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_40 = true := by
  decide
private theorem chk_sub_41 :
    let box := subBoxes.getD 41 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_41 = true := by
  decide
private theorem chk_sub_42 :
    let box := subBoxes.getD 42 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_42 = true := by
  decide
private theorem chk_sub_43 :
    let box := subBoxes.getD 43 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_43 = true := by
  decide
private theorem chk_sub_44 :
    let box := subBoxes.getD 44 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_44 = true := by
  decide
private theorem chk_sub_45 :
    let box := subBoxes.getD 45 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_45 = true := by
  decide
private theorem chk_sub_46 :
    let box := subBoxes.getD 46 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_46 = true := by
  decide
private theorem chk_sub_47 :
    let box := subBoxes.getD 47 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_47 = true := by
  decide
private theorem chk_sub_48 :
    let box := subBoxes.getD 48 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_48 = true := by
  decide
private theorem chk_sub_49 :
    let box := subBoxes.getD 49 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_49 = true := by
  decide
private theorem chk_sub_50 :
    let box := subBoxes.getD 50 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_50 = true := by
  decide
private theorem chk_sub_51 :
    let box := subBoxes.getD 51 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_51 = true := by
  decide
private theorem chk_sub_52 :
    let box := subBoxes.getD 52 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_52 = true := by
  decide
private theorem chk_sub_53 :
    let box := subBoxes.getD 53 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_53 = true := by
  decide
private theorem chk_sub_54 :
    let box := subBoxes.getD 54 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_54 = true := by
  decide
private theorem chk_sub_55 :
    let box := subBoxes.getD 55 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_55 = true := by
  decide
private theorem chk_sub_56 :
    let box := subBoxes.getD 56 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_56 = true := by
  decide
private theorem chk_sub_57 :
    let box := subBoxes.getD 57 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_57 = true := by
  decide
private theorem chk_sub_58 :
    let box := subBoxes.getD 58 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_58 = true := by
  decide
private theorem chk_sub_59 :
    let box := subBoxes.getD 59 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_59 = true := by
  decide
private theorem chk_sub_60 :
    let box := subBoxes.getD 60 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_60 = true := by
  decide
private theorem chk_sub_61 :
    let box := subBoxes.getD 61 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_61 = true := by
  decide
private theorem chk_sub_62 :
    let box := subBoxes.getD 62 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_62 = true := by
  decide
private theorem chk_sub_63 :
    let box := subBoxes.getD 63 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_63 = true := by
  decide
private theorem chk_sub_64 :
    let box := subBoxes.getD 64 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_64 = true := by
  decide
private theorem chk_sub_65 :
    let box := subBoxes.getD 65 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_65 = true := by
  decide
private theorem chk_sub_66 :
    let box := subBoxes.getD 66 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_66 = true := by
  decide
private theorem chk_sub_67 :
    let box := subBoxes.getD 67 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_67 = true := by
  decide
private theorem chk_sub_68 :
    let box := subBoxes.getD 68 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_68 = true := by
  decide
private theorem chk_sub_69 :
    let box := subBoxes.getD 69 ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 subTree_69 = true := by
  decide

theorem chk_subs_ok : ∀ idx, idx < subBoxes.length →
    let box := subBoxes.getD idx ([], [])
    box.1.length = 31 ∧ box.2.length = 31 ∧
    checkS1Tree 19 nr rowColsP7 orbXs [] box.1 box.2 (subTrees.getD idx (S1Tree.sub 0)) = true := by
  intro idx hidx
  match idx, hidx with
  | 0, _ => exact chk_sub_0
  | 1, _ => exact chk_sub_1
  | 2, _ => exact chk_sub_2
  | 3, _ => exact chk_sub_3
  | 4, _ => exact chk_sub_4
  | 5, _ => exact chk_sub_5
  | 6, _ => exact chk_sub_6
  | 7, _ => exact chk_sub_7
  | 8, _ => exact chk_sub_8
  | 9, _ => exact chk_sub_9
  | 10, _ => exact chk_sub_10
  | 11, _ => exact chk_sub_11
  | 12, _ => exact chk_sub_12
  | 13, _ => exact chk_sub_13
  | 14, _ => exact chk_sub_14
  | 15, _ => exact chk_sub_15
  | 16, _ => exact chk_sub_16
  | 17, _ => exact chk_sub_17
  | 18, _ => exact chk_sub_18
  | 19, _ => exact chk_sub_19
  | 20, _ => exact chk_sub_20
  | 21, _ => exact chk_sub_21
  | 22, _ => exact chk_sub_22
  | 23, _ => exact chk_sub_23
  | 24, _ => exact chk_sub_24
  | 25, _ => exact chk_sub_25
  | 26, _ => exact chk_sub_26
  | 27, _ => exact chk_sub_27
  | 28, _ => exact chk_sub_28
  | 29, _ => exact chk_sub_29
  | 30, _ => exact chk_sub_30
  | 31, _ => exact chk_sub_31
  | 32, _ => exact chk_sub_32
  | 33, _ => exact chk_sub_33
  | 34, _ => exact chk_sub_34
  | 35, _ => exact chk_sub_35
  | 36, _ => exact chk_sub_36
  | 37, _ => exact chk_sub_37
  | 38, _ => exact chk_sub_38
  | 39, _ => exact chk_sub_39
  | 40, _ => exact chk_sub_40
  | 41, _ => exact chk_sub_41
  | 42, _ => exact chk_sub_42
  | 43, _ => exact chk_sub_43
  | 44, _ => exact chk_sub_44
  | 45, _ => exact chk_sub_45
  | 46, _ => exact chk_sub_46
  | 47, _ => exact chk_sub_47
  | 48, _ => exact chk_sub_48
  | 49, _ => exact chk_sub_49
  | 50, _ => exact chk_sub_50
  | 51, _ => exact chk_sub_51
  | 52, _ => exact chk_sub_52
  | 53, _ => exact chk_sub_53
  | 54, _ => exact chk_sub_54
  | 55, _ => exact chk_sub_55
  | 56, _ => exact chk_sub_56
  | 57, _ => exact chk_sub_57
  | 58, _ => exact chk_sub_58
  | 59, _ => exact chk_sub_59
  | 60, _ => exact chk_sub_60
  | 61, _ => exact chk_sub_61
  | 62, _ => exact chk_sub_62
  | 63, _ => exact chk_sub_63
  | 64, _ => exact chk_sub_64
  | 65, _ => exact chk_sub_65
  | 66, _ => exact chk_sub_66
  | 67, _ => exact chk_sub_67
  | 68, _ => exact chk_sub_68
  | 69, _ => exact chk_sub_69
  | _ + 70, h => exact False.elim (by simp [subBoxes] at h; omega)

end P7Kernel

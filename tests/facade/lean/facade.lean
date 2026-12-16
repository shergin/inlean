/-
The block of `lean::lean_file!` in this crate, checked by `tests/facade.rs`.
-/

/-- The words of a line, longest first. -/
@[export file_words]
def words (line : String) : Array String :=
  ((line.splitOn " ").filter (· ≠ "")).toArray.qsort (fun a b => a.length > b.length)

@[export file_total]
def total (xs : Array UInt32) : UInt64 := xs.foldl (fun s x => s + x.toUInt64) 0

theorem total_empty : total #[] = 0 := by rfl

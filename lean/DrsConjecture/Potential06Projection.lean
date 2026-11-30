import DrsConjecture.PotentialProjection

namespace DrsConjecture

def potential06_startup6_coord : Fin 15 ↪ Fin 20 where
  toFun := fun i => ⟨if i.val < 8 then i.val else if i.val = 8 then 19 else i.val - 1, by split_ifs <;> omega⟩
  inj' := by decide

def potential06_startup6_value : Fin 14 ↪ Fin 19 where
  toFun := fun i => ⟨if i.val < 7 then i.val else i.val + 5, by split_ifs <;> omega⟩
  inj' := by decide

def potential06_startup7_coord : Fin 17 ↪ Fin 23 where
  toFun := fun i => ⟨if i.val < 9 then i.val else if i.val = 9 then 22 else i.val - 1, by split_ifs <;> omega⟩
  inj' := by decide

def potential06_startup7_value : Fin 16 ↪ Fin 22 where
  toFun := fun i => ⟨if i.val < 8 then i.val else i.val + 6, by split_ifs <;> omega⟩
  inj' := by decide

def potential06_startup8_coord : Fin 19 ↪ Fin 26 where
  toFun := fun i => ⟨if i.val < 10 then i.val else if i.val = 10 then 25 else i.val - 1, by split_ifs <;> omega⟩
  inj' := by decide

def potential06_startup8_value : Fin 18 ↪ Fin 25 where
  toFun := fun i => ⟨if i.val < 9 then i.val else i.val + 7, by split_ifs <;> omega⟩
  inj' := by decide

end DrsConjecture

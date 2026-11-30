import DrsConjecture.PotentialProjection

namespace DrsConjecture

def potential04_startup10_coord : Fin 24 ↪ Fin 32 where
  toFun := fun i => ⟨if i.val < 12 then i.val else if i.val < 14 then i.val + 18 else i.val - 2, by split_ifs <;> omega⟩
  inj' := by decide

def potential04_startup10_value : Fin 23 ↪ Fin 31 where
  toFun := fun i => ⟨if i.val < 11 then i.val else i.val + 8, by split_ifs <;> omega⟩
  inj' := by decide

def potential08_startup10_coord : Fin 23 ↪ Fin 32 where
  toFun := fun i => ⟨if i.val < 12 then i.val else if i.val = 12 then 31 else i.val - 1, by split_ifs <;> omega⟩
  inj' := by decide

def potential08_startup10_value : Fin 22 ↪ Fin 31 where
  toFun := fun i => ⟨if i.val < 11 then i.val else i.val + 9, by split_ifs <;> omega⟩
  inj' := by decide

end DrsConjecture


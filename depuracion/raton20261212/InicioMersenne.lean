/- En la rama de 20 basta preguntar por una progresión de la primera posición. -/
import TreintaDos
import RamaVeinte

namespace CorteQ
open Salidas Copa SieteRelojes Fuego Banda RamaVeinte PruebaM

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem reduccion_y (n : Nat) :
    Acierto (inicio (9^n)) ↔ Junta (y (32+n)) (y (32+n+4)) := by
  have he : 4*y (32+n)+1=3^68*9^n := by
    rw [formula,show 2*(32+n)+4=68+2*n by omega,Nat.pow_add,Nat.pow_mul]
  rw [reduccion (Nat.pow_pos (by decide)),←he,CotaRama.reducir,salto]

theorem finitos : ∀ i : Fin 36, iterar 530 (y i.val) ∈ [1,2] := by decide +kernel

theorem subrama : Mersenne ↔ ∀ n, Acierto (inicio (9^n)) := by
  constructor
  · intro h n
    exact (reduccion_y n).mpr (CotaRama.comun (llegada.mp h _) (llegada.mp h _))
  intro h
  apply llegada.mpr
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m<36
    · have hf := finitos ⟨m,hm⟩
      change iterar 530 (y m) ∈ [1,2] at hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      apply (avanza _ 530).mp
      rcases hf with hf|hf
      · exact ⟨0,hf⟩
      rw [hf]
      exact ⟨1,by decide⟩
    have he := (reduccion_y (m-36)).mp (h _)
    rw [show 32+(m-36)+4=m by omega] at he
    exact (mismo_fin he).mp (ih _ (by omega))

#print axioms reduccion_y
#print axioms finitos
#print axioms subrama
end CorteQ

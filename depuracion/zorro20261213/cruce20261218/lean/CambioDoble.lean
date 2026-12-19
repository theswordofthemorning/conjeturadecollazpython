import DosPrecios
import ReduccionEspera

/-!
  Cada salida a paridad distinta permite pagar 124 unidades, pues el
  cuadrado de la diferencia aumenta en una unidad en promedio. La cota
  real de la rama par es dos unidades mejor. No se usa independencia entre
  partículas ni se descartan diferencias congruentes con cero.
-/
namespace TresPistas
open Fuse Fuse.Linear

variable {d : ℤ}

theorem potencia_siguiente (j : ℕ) : (3:ℤ)^(2*(j+1)) = 9*3^(2*j) := by
  rw [mul_add,mul_one,pow_add,mul_comm]
  rfl

theorem baja_impar (j : ℕ) (hd : d%2=1) :
    E (2*j) (baja (2*j) d) + E (2*(j+1)) (crece d) ≤
      2*E (2*j+1) d + 124 := by
  have u := cota_hueco j (baja (2*j) d)
  have v := cota_hueco (j+1) (crece d)
  rw [potencia_siguiente] at v
  rw [E_par,E_par,E_impar,holding.odd (by omega) hd,J_salida (by omega)]
  unfold baja at u ⊢
  unfold crece at v ⊢
  omega

theorem baja_par (ht : ∀ {a d : ℤ}, a%8=1 → d%2=1 → paso a d ≤ 150)
    (j : ℕ) (hd : d%2=1) :
    E (2*j+1) (baja (2*j+1) d) + E (2*(j+1)+1) (crece d) ≤
      2*E (2*(j+1)) d + 122 := by
  have h1 := impuesto j hd
  have h2 := curvatura j
  have h3 := ht (show (3:ℤ)^(2*j)%8=1 by exact_mod_cast nueve j) hd
  unfold paso at h3
  rw [E_impar,E_impar,E_par,holding.odd (by omega) hd,potencia_siguiente]
  rw [show j+1+1=j+2 by omega]
  unfold baja crece at h1 ⊢
  rw [pow_succ' (3:ℤ) (2*j)] at h1 ⊢
  omega

theorem distintas (ht : ∀ {a d : ℤ}, a%8=1 → d%2=1 → paso a d ≤ 150)
    (k : ℕ) (hd : d%2=1) :
    E k (baja k d) + E (k+2) (crece d) ≤ 2*E (k+1) d + 124 ∧
    U k (baja k d) + U (k+2) (crece d) ≤ 2*U (k+1) d - 2 := by
  obtain ⟨j,h|h⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
  · rw [h,show 2*j+2=2*(j+1) by omega]
    exact ⟨baja_impar j hd,alta_impar j hd⟩
  · rw [h,show 2*j+1+2=2*(j+1)+1 by omega, show 2*j+1+1=2*(j+1) by omega]
    exact ⟨le_trans (baja_par ht j hd) (by omega),alta_par j hd⟩

theorem deriva (ht : ∀ {a d : ℤ}, a%8=1 → d%2=1 → paso a d ≤ 150)
    {u v : Lugar} {k : ℕ} (h : Ramas k d u v) :
    lenta u + lenta v + 64 ≤ 2*lenta ⟨k+1,d⟩ ∧
    rapida u + rapida v ≤ 2*rapida ⟨k+1,d⟩ + 4 := by
  unfold Ramas at h
  split at h
  · rename_i hd
    obtain ⟨rfl,rfl⟩ := h
    have ⟨a,b⟩ := ambas_quietas (k:=k+1) (by omega) hd
    unfold mueve at a b
    simp only [lenta,rapida]
    omega
  obtain ⟨rfl,rfl⟩ := h
  have ⟨a,b⟩ := distintas ht k (show d%2=1 by omega)
  simp only [lenta,rapida]
  push_cast
  constructor <;> linarith

#print axioms baja_impar
#print axioms baja_par
#print axioms distintas
#print axioms deriva
end TresPistas

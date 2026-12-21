import BloqueDeCiclos
import CuatrocientasFechas

namespace ConexionCiclos
open Salidas Reinicios Raices Winding Winding.Shift
variable {m x i n : ℕ}

variable {j l y : ℕ}

/-- El recorrido puede ser inyectivo. No se exige ninguna vuelta. -/
theorem horizonte (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : Minimo m) (h : 1 < m) (j : ℕ) :
    4300088629776831*j ≤ 6815479227973696 * peso j m + 19 := by
  rw [← misma_cuenta]
  exact CotaAbierta.cualquier_fecha hs ha (minimo hm h) j

theorem convenio (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : Minimo m) (h : 1 < m) (hy : 0 < y) (he : iterar l y = iterar j m) :
    (1000000000000000000:ℤ) * (4300088629776831 * ((j:ℤ)-l) -
        6815479227973696 * ((peso j m:ℤ)-peso l y)) <
      19330000000000000000 + 637 * (peso l y:ℤ) := by
  have u : shortcut^[l] y = shortcut^[j] m := by simpa only [mismo] using he
  simpa only [misma_cuenta] using CotaAbierta.lineal hs ha (minimo hm h) hy u

theorem largo (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : Minimo m) (h : 1 < m) (hy : 0 < y) (he : iterar l y = iterar j m)
    (hw : peso l y ≤ 10470000000000000)
    (hp : j-l < 600251839738223) (hn : l-j < 83130157078217) (ht : j ≠ l) :
    2^j * 3^peso l y < 2^l * (3:ℕ)^peso j m := by
  have u : shortcut^[l] y = shortcut^[j] m := by simpa only [mismo] using he
  rw [← misma_cuenta] at hw
  simpa only [misma_cuenta] using CotaAbierta.cruce hs ha (minimo hm h) hy u hw hp hn ht

theorem corto (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : Minimo m) (h : 1 < m) (hy : 0 < y) (he : iterar l y = iterar j m)
    (hw : peso l y ≤ 20000000000000000000000000000 ∨
      (l ≤ j ∧ peso l y ≤ 50000000000000000000000000000))
    (hp : j ≤ l+400) (hn : l ≤ j+400) :
    (j = l → peso l y ≤ peso j m) ∧
    (j ≠ l → 2^j * 3^peso l y < 2^l * (3:ℕ)^peso j m) := by
  have u : shortcut^[l] y = shortcut^[j] m := by simpa only [mismo] using he
  rw [← misma_cuenta] at hw
  have a := CotaAbierta.cuatrocientas hs ha (minimo hm h) hy u hw hp hn
  rw [misma_cuenta,misma_cuenta] at a
  exact ⟨by intro e; omega, CotaAbierta.potencias a (by omega)⟩

end ConexionCiclos

#print axioms ConexionCiclos.horizonte
#print axioms ConexionCiclos.convenio
#print axioms ConexionCiclos.largo
#print axioms ConexionCiclos.corto

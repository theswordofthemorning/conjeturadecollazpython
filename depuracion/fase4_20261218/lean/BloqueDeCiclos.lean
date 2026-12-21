import ConexionCiclos

namespace ConexionCiclos
open Salidas Reinicios Raices Winding Winding.Shift
variable {m x i n : ℕ}

open PesosDistintos LeyConjunta IgualdadIdentitaria

theorem distancia (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : Minimo m) (h : 1 < m) : Distancia m 4300088629776831 := by
  intro i n hn e
  have hp : 0 < iterar i m := BasesPadres.positivo i m hm.1
  have hq : 2^64 ≤ iterar i m := (piso hs hm h).trans
    (hm.2 _ hp (QuinceMenos.encuentro (i := i) (j := 0) rfl))
  obtain ⟨a,b⟩ := clasico (iterar i m) n
  have u := (Collatz.cycle_length hs ha hp (by omega) (a.trans e) (by omega)).1
  exact b ▸ u

theorem bloque_largo (hs : SmallDescent 64) (ha : Collatz.ReturnChecks) :
    IgualdadIdentitaria.Collatz ↔ ∀ m, 2^64 ≤ m → m%MF ∈ QuinceMenos.pendientes →
      prueba m (bloque 4300088629776831) :=
  criterio (by decide) (by decide) (fun _ hm h => ⟨piso hs hm h,distancia hs ha hm h⟩)

theorem visitante {y l j : ℕ} (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : Minimo m) (h : 1 < m) (hl : l < j) (hy : 0 < y)
    (he : iterar l y = iterar j m) (hp : peso l y ≤ 519686666000000)
    (ht : j-l < 600251839738223) :
    2^(j-l) * 3^peso l y < (3:ℕ)^peso j m := by
  rw [← misma_cuenta,← misma_cuenta]
  apply PrecioVisitante.encuentro hs ha (minimo hm h) hl hy _ _ ht
  · simpa only [mismo] using he
  · simpa only [misma_cuenta] using hp

end ConexionCiclos

#print axioms ConexionCiclos.distancia
#print axioms ConexionCiclos.bloque_largo
#print axioms ConexionCiclos.visitante

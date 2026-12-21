import DescensosPadres
import EscalonPadres

/- La hipótesis cubre expresa el único barrido que queda fuera de Lean.
   Una caída de la barrera basta. Para el resto se contrasta la tabla. -/
namespace DescensosPadres
open Salidas Cota Reinicios Letras
variable {r t : Nat}

def fila (r t : Nat) : Prop :=
  (∃ j, 16 ≤ j ∧ j ≤ 389 ∧ peso j (inicio r t) < umbral j) ∨
    (∃ j, (r,t,j) ∈ datos)

def cubre : Prop := ∀ r ∈ Raices.padres, ∀ t < 2^21, fila r t

theorem salida (hr : r∈Raices.padres) (ht : fila r t) : ciclo r t 532 = none := by
  rcases ht with ⟨j,hj,ha,hw⟩|⟨j,hj⟩
  · exact ColaCeros.persiste (tumba hr hj hw) (by omega)
  obtain ⟨lo,hi,m,d,_⟩ := primeros hj
  by_cases a : j ≤ 548
  · exact ColaCeros.persiste (tumba hr (by omega) (rebaja hi d)) (by omega)
  have b : r<589824 := (Raices.en_rango hr).2
  have e := m (by omega)
  unfold inicio at e
  obtain ⟨rfl,rfl⟩ : r=415515 ∧ t=1523668 := by omega
  exact extremos.2.1

theorem vacia (h : cubre) : ColaCeros.Vacia (2^21) 532 :=
  fun _ hr _ ht => salida hr (h _ hr _ ht)

theorem reuniones (h : cubre) (hr : r∈Raices.padres) (ht : t<2^21) (q : Nat) :
    Precio.Baja (inicio r (t+2^532*q)) :=
  ColaCeros.familia (vacia h _ hr _ ht) (Raices.en_rango hr).1 q

theorem descenso (hr : r∈Raices.padres) (ht : fila r t) :
    ∃ i≤550, iterar i (inicio r t) < inicio r t := by
  by_cases h : t=0
  · subst t
    rw [Raices.padres,List.mem_toFinset] at hr
    obtain ⟨i,hi,d,_⟩ := BasesPadres.rama hr
    exact ⟨i,by omega,by simpa [inicio] using d⟩
  rcases ht with ⟨j,hj,ha,hw⟩|⟨j,hj⟩
  · have b : 212383 ≤ inicio r t := by unfold inicio; omega
    obtain ⟨i,hi,d⟩ := DescensosPiloto.descenso_base b (j:=j) (by omega) (by omega)
      (Nat.le_of_lt_succ hw)
    exact ⟨i,by omega,d⟩
  obtain ⟨_,hi,_,d,_⟩ := primeros hj
  exact ⟨_,hi,d⟩

theorem plazo (h : cubre) (hr : r∈Raices.padres) (ht : t<2^21) (q : Nat) :
    ∃ i≤550, iterar i (inicio r (t+2^534*q)) < inicio r (t+2^534*q) := by
  obtain ⟨i,hi,d⟩ := descenso hr (h _ hr _ ht)
  exact ⟨_,hi,sube (by omega) d _⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem registro : 415515 ∈ Raices.padres := by
  rw [Raices.padres,List.mem_toFinset]
  decide +kernel

theorem optimo (h : cubre) : ∀ k, ColaCeros.Vacia (2^21) k ↔ 532 ≤ k := by
  intro k
  constructor
  · intro z
    by_contra! hn
    exact extremos.1 (ColaCeros.persiste (z _ registro 1523668 (by decide)) (by omega))
  · intro hk r hr t ht
    exact ColaCeros.persiste (vacia h r hr t ht) hk

theorem maximo (h : cubre) (d : Nat) :
    (∀ r ∈ Raices.padres, ∀ t < 2^21, ∃ i≤d, iterar i (inicio r t) < inicio r t) ↔
      550 ≤ d := by
  constructor
  · intro z
    obtain ⟨i,hi,e⟩ := z _ registro 1523668 (by decide)
    by_contra! hn
    exact (Nat.not_le_of_lt e) (extremos.2.2.2 i (by omega))
  · intro a r hr t ht
    obtain ⟨i,hi,e⟩ := descenso hr (h _ hr _ ht)
    exact ⟨_,hi.trans a,e⟩

end DescensosPadres
#print axioms DescensosPadres.vacia
#print axioms DescensosPadres.reuniones
#print axioms DescensosPadres.plazo
#print axioms DescensosPadres.optimo
#print axioms DescensosPadres.maximo

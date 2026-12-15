/- Gatas y Ratón. La posición de la primera visita de cuatro
   respecto a la de uno queda determinada por el peso y la fecha. -/
import AlturaUmbral
import CotaFisica
import DemoraExacta
namespace Franjas.Reloj
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Cuarta Umbral
set_option maxHeartbeats 6000000

def PrimeraCuatro (n i : Nat) := Visita n i 4 ∧ ∀ j<i, ¬Visita n j 4

theorem adelanto {n h i : Nat} (hn : 0<n)
    (l : Llega n n (n+1) 0 0 h) (a : i≤h) (p : PrimeraCuatro n i)
    (no : ¬Visita n i 1) :
    8192*3^peso i n < 12393*2^i ∧ iterar i n%81=47 ∧ i+41≤h ∧
    (h=i+41 → ¬Visita n (i+17) 1 ∧ Visita n (i+18) 1) := by
  obtain ⟨k,hk,g,f,c,_⟩ := necesaria hn l a no p.1
  have ki : k=i := Nat.le_antisymm hk (Nat.le_of_not_lt fun v =>
    p.2 k v (desdeMarca (Nat.le_refl k) c))
  subst k
  have r := Fisica.hasta hn l a no g f.2.1
  have t : 8192*iterar i n < 12393*n := by omega
  refine ⟨?_, f.2.1, Demora.marca hn l a g, ?_⟩
  · apply (Nat.mul_lt_mul_right hn).mp
    have b := Nat.mul_lt_mul_of_pos_left t (Nat.two_pow_pos i)
    rw [Nat.mul_left_comm _ 8192,Nat.mul_left_comm _ 12393] at b
    rw [Nat.mul_assoc,Nat.mul_assoc 12393]
    have := pendiente n i
    omega
  intro e
  subst h
  exact (Cuarta.exacta hn l no p.1 p.2).2

theorem separar (rh : Separacion) {n h i : Nat} (hn : 0<n)
    (l : Llega n n (n+1) 0 0 h) (a : i≤h) (p : PrimeraCuatro n i)
    (b : 384≤i) (c : 2^i≤n) :
    2^i < 3^peso i n ∧ 8192*3^peso i n < 12393*2^i ∧
    (Visita n i 1 ↔ 2*3^peso i n < 3*2^i) ∧
    (¬Visita n i 1 ↔ 3*2^i < 2*3^peso i n) := by
  by_cases v : Visita n i 1
  · have y : Umbral.Primera n i :=
      ⟨v,fun j u w => p.2 j u (Simultanea.subir (by decide : 1≤4) w)⟩
    obtain ⟨u,t⟩ := fase rh hn l a y b c
    exact ⟨u, by omega, iff_of_true v t, iff_of_false (by simp [v]) (by omega)⟩
  obtain ⟨u,r,_⟩ := adelanto hn l a p v
  have tam : (i^14+1)*i<3*n := by have := Umbral.grande b; omega
  have y := sinVisita rh hn l a (by omega) tam (by omega) v
  exact ⟨by omega, u, iff_of_false v (by omega), iff_of_true v y⟩

#print axioms adelanto
#print axioms separar
end Franjas.Reloj

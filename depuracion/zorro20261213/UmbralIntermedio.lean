/- Decisión puntual por la pendiente y el resto ternario. -/
import VisitaIntermedia
namespace Franjas.Intermedias
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Cuarta Umbral Reloj
set_option maxHeartbeats 5000000

theorem margen {n H k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (hk : k≤H) (a : 72<k) (b : k≤1617915882) (no : ¬Visita n k 1)
    (e : 16*3^peso k n<27*2^k) : 16*iterar k n<27*n := by
  have y : ∀ j<k, ¬Visita n j 1 := by
    rintro j u ⟨i,c,g,m,o⟩
    exact no ⟨i,by omega,g,m,o⟩
  have w := (ventana hn l hk b y (by omega) hk (by omega)).1
  have p : 3≤peso k n := by
    apply Nat.le_of_not_lt
    intro r
    have z := Nat.pow_le_pow_right (by decide : 0<3) (by omega : peso k n≤2)
    have t := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤k)
    omega
  have ej : 2^k=16*2^(k-4) := by
    rw [show 16=2^4 by decide,←Nat.pow_add,show 4+(k-4)=k by omega]
  have ep : 3^peso k n=27*3^(peso k n-3) := by
    rw [show 27=3^3 by decide,←Nat.pow_add,show 3+(peso k n-3)=peso k n by omega]
  have q := intervaloLargo (p:=peso k n-3) (q:=k-4) (by omega) (by omega)
  obtain ⟨_,v⟩ := salto q (by rw [ej,ep] at e; omega)
  have r := base hn l (by omega) (y 72 (by omega))
  have := Nat.mod_le n (2^72)
  apply Nat.lt_of_not_ge
  intro t
  apply compara (G:=10000000000) l hk hn (by decide) t e _ (by omega)
  rw [ep,ej,show 16*(27*3^(peso k n-3))=432*3^(peso k n-3) by omega,
    show 27*(16*2^(k-4))=432*2^(k-4) by omega,Nat.mul_left_comm _ 432,
    Nat.mul_left_comm _ 432]
  exact Nat.mul_le_mul_left _ v

theorem exacta {n H k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 H)
    (hk : k≤H) (a : 72<k) (b : k≤1617915882) (no : ¬Visita n k 1) :
    Puntual n k ↔ (iterar k n%81=20 ∨ iterar k n%81=47) ∧
      BandaCuatro k (peso k n) := by
  constructor
  · intro v
    exact ⟨((caracterizacion hn l hk (by omega) no).mp v).1,
      fase hn l hk (by omega) b no v⟩
  rintro ⟨z,_,y⟩
  have r : iterar k n%27=20 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 27∣81)]
    rcases z with z|z <;> rw [z] <;> decide
  exact ⟨4,by omega,inversa r (margen hn l hk a b no y)⟩

#print axioms margen
#print axioms exacta
end Franjas.Intermedias

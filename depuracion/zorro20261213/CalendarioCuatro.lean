/- Fase 3. Calendario de las primeras visitas de cuatro pasos
   que se adelantan a las de uno, hasta la fecha 1100. -/
import AdelantoCuatro
namespace Franjas.Cuarta
open Salidas Reinicios AlturaVecinas Capas Plazos Escala
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def fechas := [85,169,253,337,570,654,738,822,1055]

def separa (i : Nat) : Bool :=
  let k := (i-1)*630929753/1000000000+1
  i≤21 || fechas.contains i ||
    (1000*3^k≤1499*2^i && 1512821*2^i<1000000*3^(k+1))

set_option maxHeartbeats 400000000 in
theorem criba : (List.range 1101).all separa := by decide +kernel

theorem elegir {i p : Nat} (b : 21<i) (u : i≤1100)
    (inf : 1499*2^i<1000*3^p) (sup : 1000000*3^p≤1512821*2^i) : i∈fechas := by
  have t := List.all_eq_true.mp criba i (List.mem_range.mpr (by omega))
  simp only [separa,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.contains_iff_mem] at t
  rcases t with (h|h)|⟨l,r⟩
  · omega
  · exact h
  let k := (i-1)*630929753/1000000000+1
  by_cases e : p≤k
  · have a := Nat.pow_le_pow_right (by decide : 0<3) e
    unfold k at a
    omega
  have a := Nat.pow_le_pow_right (by decide : 0<3) (by omega : k+1≤p)
  unfold k at a
  omega

#print axioms criba


theorem porDebajo {n i x A B : Nat} (hn : 1989627≤n) (hi : i≤1100)
    (hb : 0<B) (s : 3*n<2*x) (g : (3*n-i)*(B*x)≤3*n*(A*n)) :
    1499*B<1000*A := by
  have e : 1499*(2*n)<1000*(3*n-i) := by omega
  have u := Nat.mul_lt_mul_of_pos_right e (by omega : 0<x)
  have v := Nat.mul_lt_mul_of_pos_left s (by omega : 0<1499*n)
  have w : 1499*(3*n*n)<1000*((3*n-i)*x) := by
    rw [Nat.mul_assoc, Nat.mul_assoc] at v
    rw [show 1499*(2*n)*x=1499*n*(2*x) by ac_rfl, Nat.mul_assoc 1000] at u
    rw [show 1499*(3*n*n)=1499*(n*(3*n)) by ac_rfl]
    exact Nat.lt_trans v (by rw [Nat.mul_assoc] at u; exact u)
  have t := Nat.mul_le_mul_left 1000 g
  have m := Nat.mul_lt_mul_of_pos_right w hb
  suffices o : 1499*B*(3*n*n)<1000*A*(3*n*n) from Nat.lt_of_mul_lt_mul_right o
  rw [show 1499*B*(3*n*n)=1499*(3*n*n)*B by ac_rfl,
      show 1000*A*(3*n*n)=1000*(3*n*(A*n)) by ac_rfl]
  exact Nat.lt_of_lt_of_le m (by rw [show 1000*((3*n-i)*x)*B=1000*((3*n-i)*(B*x)) by ac_rfl]; exact t)

theorem calendario {n h k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : k≤h) (b : k≤1100) (no : ¬Visita n k 1) (hay : Visita n k 4) :
    ∃ i∈fechas, i≤k ∧ En n i Marca ∧ Certificado n i 4 ∧ ∀ j<i, ¬Visita n j 4 := by
  obtain ⟨i,e,g,f,c,m⟩ := necesaria hn l a no hay
  have h0 := g.1
  have r := (residuo hn l).2.1
  have d := (conservar tablas.1 hn l a no i (by omega) e).2
  have v := d 1 (by decide) ((2*iterar i n-1)/3)
    (by have := f.2.1; rw [iterar,iterar]; unfold T; split <;> omega)
  have w := costo (r:=n) (i:=i) fun t u => (l.1 t (by omega)).1
  refine ⟨i,elegir (p:=peso i n) (by omega) (by omega)
    (porDebajo (by omega) (by omega) (Nat.two_pow_pos _) (by omega) w) ?_,e,g.2.1,c,m⟩
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.mul_assoc, Nat.mul_assoc 1512821]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Franjas.pendiente n i))
  rw [Nat.mul_left_comm, Nat.mul_left_comm 1512821]
  exact Nat.mul_le_mul_left _ f.2.2

#print axioms calendario

end Franjas.Cuarta

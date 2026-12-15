/- Las alturas antes y después de una primera visita. Se incluyen
   todos los representantes físicos, aun los menores que 2^i. -/
import RelojCuatro
namespace Franjas.Reloj
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Cuarta Umbral
set_option maxHeartbeats 6000000

-- Con 72 entradas o menos aún no se dispone del resto grande.
theorem breve {p q : Nat} (hq : 0<q) (z : q≤232) : Separa 500 p q := by
  apply region (a:=53) (b:=84) (c:=94) (d:=149)
    (by decide) (by decide +kernel) (by decide +kernel)
  by_cases f : 53*q≤84*p
  · have pos : 94*q<149*p := by
      have t := Nat.mul_le_mul_left 149 f
      apply Nat.lt_of_not_ge
      intro w
      have y := Nat.mul_le_mul_left 84 w
      omega
    exact .inl ⟨149*p-94*q,84*p-53*q,Nat.sub_pos_of_lt pos,by omega,by omega⟩
  have h : 149*p≤94*q := by
    apply Nat.le_of_not_lt
    intro t
    have x := Nat.mul_le_mul_left 149 (show 84*p+1≤53*q from Nat.lt_of_not_ge f)
    have y := Nat.mul_le_mul_left 84 (show 94*q+1≤149*p from t)
    omega
  exact .inr ⟨53*q-84*p,94*q-149*p,Nat.sub_pos_of_lt (Nat.lt_of_not_ge f),
    by omega,by omega⟩

theorem salto {G p q : Nat} (s : Separa G p q) (v : 3^p≤2^q) :
    3^p<2^q ∧ (G+1)*3^p≤G*2^q := by
  have a := Nat.mul_le_mul_left G v
  have b := Nat.two_pow_pos q
  rcases s with r|r
  · rw [Nat.add_mul,Nat.one_mul] at r
    omega
  refine ⟨?_,r⟩
  have d := Nat.pow_pos (by decide : 0<3) (n:=p)
  rw [Nat.add_mul,Nat.one_mul] at r
  exact Nat.lt_of_not_ge fun t => by have := Nat.mul_le_mul_left G t; omega

theorem alturas {n h j G : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : j≤h) (u : 3≤j) (s : ∀ p q, 0<q → q≤j → Separa G p q)
    (tam : (G+1)*j<3*n) :
    2^j<3^peso j n ∧
    (iterar j n%3=2 → ¬Visita n j 1 → 3*2^j<2*3^peso j n) := by
  have w : 2^j<3^peso j n := by
    apply Nat.lt_of_not_ge
    intro y
    obtain ⟨r,t⟩ := salto (s _ j (by omega) (by omega)) y
    apply compara (u:=1) (v:=1) l a hn (by decide) (by simpa using (l.1 j a).1)
      (by simpa using r) _ tam
    simpa using t
  refine ⟨w,?_⟩
  intro t no
  have alto : 3*n≤2*iterar j n := by
    apply Nat.le_of_not_lt
    intro lt
    exact no ⟨j,Nat.le_refl _,1,by omega,2*(iterar j n/3)+1,by omega,by omega,
      by rw [Simultanea.uno]; omega⟩
  have p : 1≤peso j n := by
    by_cases f : peso j n=0
    · rw [f,Nat.pow_zero] at w; have := Nat.two_pow_pos j; omega
    omega
  have ej : 2^j=2*2^(j-1) := by rw [←Nat.pow_succ',show (j-1).succ=j by omega]
  have ep : 3^peso j n=3*3^(peso j n-1) := by
    rw [←Nat.pow_succ',show (peso j n-1).succ=peso j n by omega]
  apply Nat.lt_of_not_ge
  intro y
  rw [ej,ep] at y
  obtain ⟨r,v⟩ := salto (s (peso j n-1) (j-1) (by omega) (by omega)) (by omega)
  apply compara l a hn (by decide) alto (by rw [ej,ep]; omega) _ tam
  rw [ep,ej,show 2*(3*3^(peso j n-1))=6*3^(peso j n-1) by omega,
    show 3*(2*2^(j-1))=6*2^(j-1) by omega,Nat.mul_left_comm _ 6,Nat.mul_left_comm _ 6]
  exact Nat.mul_le_mul_left _ v

theorem ventana {n h i j : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (b : i≤1617915882) (no : ∀ k<i, ¬Visita n k 1)
    (u : 3≤j) (v : j≤h) (d : j≤i+150) :
    2^j<3^peso j n ∧
    (iterar j n%3=2 → ¬Visita n j 1 → 3*2^j<2*3^peso j n) := by
  by_cases e : i≤72
  · have r := (residuo hn l).2.1
    exact alturas (G:=500) hn l v u (fun _ _ p q => breve p (by omega)) (by omega)
  have r := base hn l (by omega) (no 72 (by omega))
  have := Nat.mod_le n (2^72)
  exact alturas (G:=10000000000) hn l v u
    (fun _ _ p q => intervaloLargo p (by omega)) (by omega)

#print axioms breve
#print axioms alturas
#print axioms ventana
end Franjas.Reloj

/- Dos columnas con pocos impares no pueden compartir un tramo par muy largo. -/
import RelojesMarcas

namespace Extensiones
open Salidas TresUnos Copa SieteRelojes PlazoRama PodaM PruebaM

theorem unidades_t (t x : Nat) (hx : x%3≠0) : iterar t x%3≠0 := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih =>
    rw [iterar]
    apply ih
    unfold T
    split <;> omega

theorem unidades_u {i : Nat} (hi : 0<i) (t : Nat) : iterar t (U i)%3≠0 := by
  apply unidades_t
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  have ht := nueve (1+j)
  rw [Nat.pow_add,Nat.pow_one] at ht
  change U (1+j)%3≠0
  omega

theorem sin_impar {k x : Nat} (he : peso k x=0) : 2^k*iterar k x=x := by
  induction k generalizing x with
  | zero => simp [iterar]
  | succ k ih =>
    rw [peso] at he
    rw [iterar,Nat.pow_succ',Nat.mul_assoc,ih (by omega),T,if_pos (by omega)]
    omega

theorem banda_aux {k t x : Nat} (he : peso (t+k) x=peso t x) :
    3^peso t x*x≤2^(t+k)*iterar (t+k) x ∧
      2^(t+k)*iterar (t+k) x < 3^peso t x*(x+2^t) := by
  rw [InicioTernario.peso_suma] at he
  rw [sumar,Nat.pow_add,Nat.mul_assoc,sin_impar (by omega)]
  obtain ⟨hl,hu⟩ := intervalo t x
  have hh := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le t (peso t x))
  exact ⟨hl,Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (Nat.add_le_add_left hh _))⟩

theorem diferencia_u (i l : Nat) : U (i+l)=3^(2*l)*U i+U l := by
  have h := nueve (i+l)
  have hh := congrArg (fun v => 9^l*v) (nueve i)
  have := nueve l
  change 9^l*(8*U i+1)=9^l*9^i at hh
  rw [Nat.pow_add,Nat.mul_comm (9^i)] at h
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (9^l)] at hh
  rw [Nat.pow_mul,show 3^2=9 by decide]
  omega

theorem entre_multiplos {a b p x d : Nat}
    (h1 : x≤p*a) (h2 : p*a<x+p)
    (h3 : x+d≤p*b) (h4 : p*b<x+d+(p-d))
    (hd : d≤p) : a=b := by
  rcases Nat.lt_trichotomy a b with h|h|h
  · have := Nat.mul_le_mul_left p (show a+1≤b by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  · exact h
  have := Nat.mul_le_mul_left p (show b+1≤a by omega)
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

theorem salto_par {i l t : Nat} (hl : 0<l)
    (hx : peso t (U i)<l) (hy : peso t (U (i+l))<l)
    (ha : peso (t+6*l) (U i)=peso t (U i))
    (hb : peso (t+6*l) (U (i+l))=peso t (U (i+l))) : False := by
  let g := 2*l+peso t (U (i+l))-peso t (U i)
  have hg : 0<g := by unfold g; omega
  have he : g+peso t (U i)=peso t (U (i+l))+2*l := by unfold g; omega
  have hu : 3^(peso t (U (i+l)))*3^(2*l)≤2^(6*l) := by
    rw [←Nat.pow_add,show 6*l=2*(3*l) by omega,Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3)
      (by omega : peso t (U (i+l))+2*l≤3*l)) (Nat.pow_le_pow_left (by decide) _)
  let p := 2^(t+6*l)
  let q := 3^peso t (U (i+l))
  have hv : q*3^(2*l)*2^t≤p := by
    unfold p
    rw [Nat.pow_add,Nat.mul_comm (2^t)]
    exact Nat.mul_le_mul_right _ hu
  have hd : q*U l+q*2^t≤p := by
    have hh : U l+2^t≤3^(2*l)*2^t := by
      have ht : U l+1≤3^(2*l) := by rw [Nat.pow_mul,show 3^2=9 by decide]; have := nueve l; omega
      have h1 := Nat.mul_le_mul_right (2^t) ht
      rw [Nat.add_mul,Nat.one_mul] at h1
      have h2 := Nat.le_mul_of_pos_right (U l) (Nat.two_pow_pos t)
      omega
    rw [←Nat.mul_add]
    exact Nat.le_trans (Nat.mul_le_mul_left q hh) (by rw [←Nat.mul_assoc]; exact hv)
  obtain ⟨h1,h2⟩ := banda_aux ha
  obtain ⟨h3,h4⟩ := banda_aux hb
  have h5 := Nat.mul_le_mul_left (3^g) h1
  have h6 := Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos (by decide : 0<3) (n:=g))
  rw [←Nat.mul_assoc,←Nat.pow_add,he,Nat.pow_add 3,Nat.mul_left_comm (3^g)] at h5
  rw [←Nat.mul_assoc (3^g) (3^_),←Nat.pow_add,he,Nat.pow_add 3,Nat.mul_left_comm (3^g),Nat.mul_add] at h6
  have hu1 : q*3^(2*l)*U i+q*U l ≤ p*iterar (t+6*l) (U (i+l)) := by
    unfold q
    rw [Nat.mul_assoc,←Nat.mul_add,←diferencia_u]
    exact h3
  have hu2 : p*iterar (t+6*l) (U (i+l)) < q*3^(2*l)*U i+q*U l+q*2^t := by
    unfold q
    rw [Nat.mul_assoc,←Nat.mul_add,←diferencia_u,←Nat.mul_add]
    exact h4
  have hu3 := entre_multiplos h5 (Nat.lt_of_lt_of_le h6 (Nat.add_le_add_left hv _))
    hu1 (Nat.lt_of_lt_of_le hu2 (Nat.add_le_add_left (by omega) _)) (by omega)
  have hn := unidades_u (by omega : 0<i+l) (t+6*l)
  rw [←hu3,Nat.mul_mod,Nat.pow_mod,show 3%3=0 by decide,Nat.zero_pow (by omega)] at hn
  simp at hn

theorem peso_crece {t m : Nat} (ht : t≤m) (x : Nat) :
    peso t x≤peso m x ∧ peso m x≤peso t x+(m-t) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [InicioTernario.peso_suma]
  have := peso_le d (iterar t x)
  omega

theorem sumar_bloques {l : Nat} (hl : 0<l) (i r : Nat)
    (hx : peso (r*(6*l)) (U i)<l) (hy : peso (r*(6*l)) (U (i+l))<l) :
    r≤peso (r*(6*l)) (U i)+peso (r*(6*l)) (U (i+l)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [Nat.succ_mul] at hx hy ⊢
    have hx1 := (peso_crece (Nat.le_add_right (r*(6*l)) (6*l)) (U i)).1
    have hy1 := (peso_crece (Nat.le_add_right (r*(6*l)) (6*l)) (U (i+l))).1
    have ha : peso (r*(6*l)) (U i)<l := by omega
    have hb : peso (r*(6*l)) (U (i+l))<l := by omega
    have := ih ha hb
    apply Classical.byContradiction
    intro hf
    exact salto_par hl ha hb (by omega) (by omega)

theorem abundantes {l : Nat} (hl : 0<l) (i : Nat) :
    l≤peso (2*l*(6*l)) (U i) ∨ l≤peso (2*l*(6*l)) (U (i+l)) := by
  by_cases hx : l≤peso (2*l*(6*l)) (U i)
  · exact Or.inl hx
  right
  apply Classical.byContradiction
  intro hy
  have := sumar_bloques hl i (2*l) (Nat.lt_of_not_le hx) (Nat.lt_of_not_le hy)
  omega

#print axioms unidades_u
#print axioms banda_aux
#print axioms salto_par
#print axioms peso_crece
#print axioms sumar_bloques
#print axioms abundantes
end Extensiones

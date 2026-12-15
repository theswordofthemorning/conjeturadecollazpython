/- Estabilidad de la visita afín en cualquier racha de impares.
   Se puede elegir el menor K con 2^(K+1)*3^B<3^(K+1). -/
import RetrocesoRacha
import CriterioVecinos
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem escalaRacha {K B : Nat} (z : 2^(K+1)*3^B<3^(K+1)) :
    ∀ t, K<t → 2^t*3^B<3^t := by
  intro t h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show K+1≤t by omega)
  rw [Nat.pow_add 2 _ d,Nat.pow_add 3 _ d,Nat.mul_right_comm]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right z (Nat.two_pow_pos d))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d))

theorem cortaListo {H p B x L n K : Nat} (b : H+2≤p+B) (hp : 2≤p)
    (d : 2^L ∣ x+1) (lim : 2^(K+1)*3^B<3^(K+1)) :
    Listo n (H+L) (p+L) (iterar L x) ↔
    Listo n (H+min L K) (p+min L K) (iterar (min L K) x) := by
  constructor
  · rintro ⟨m,j,a,c,f⟩
    obtain ⟨i,_,g⟩ := retrocesoRacha b hp d (escalaRacha lim) f
    exact ⟨m,i,a,c,g⟩
  · intro v
    let t := min L K
    have l : t≤L := Nat.min_le_left _ _
    have a := sigueListo v (L-t)
    have f : peso (L-t) (iterar t x)=L-t := by
      have u := pesoUnos d
      have w := sumaPesos t (L-t) x
      rw [Nat.add_sub_of_le l] at w
      have z := cantidad t x
      have g := cantidad (L-t) (iterar t x)
      omega
    change Listo n (H+t+(L-t)) (p+t+peso (L-t) (iterar t x))
        (iterar (L-t) (iterar t x)) at a
    rwa [f,←Salidas.sumar,Nat.add_assoc H,Nat.add_assoc p,Nat.add_sub_of_le l] at a

theorem iterarPos {n : Nat} (p : 0<n) (h : Nat) : 0<iterar h n := by
  induction h with
  | zero => rw [iterar]; exact p
  | succ h ih =>
    rw [(ultimo h _).1]
    unfold T
    split <;> omega

theorem directaListo {n : Nat} (p : 0<n) (h : Nat) :
    Directa n h ↔ Listo n h (peso h n+2) (iterar h n) := by
  refine ⟨?_,daDirecta⟩
  intro a
  obtain ⟨m,j,l,v⟩ := directaOrigen a
  refine ⟨m,j,?_,l,v⟩
  by_cases b : m=0
  · have f := v.1
    rw [b,ceroFijo] at f
    have := iterarPos p h
    omega
  · omega

theorem mesetaUniversal {n H L K : Nat} (p : 0<n) (r : 2^L ∣ iterar H n+1)
    (b : 2^(K+1)*3^(H-peso H n)<3^(K+1)) :
    Directa n (H+L) ↔ Directa n (H+min L K) := by
  have u := cantidad H n
  have f := cortaListo (H:=H) (p:=peso H n+2) (n:=n) (by omega) (by omega) r b
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left L K)) r
  rw [directaListo p,directaListo p,sumaPesos,sumaPesos H (min L K),Salidas.sumar,
      Salidas.sumar H (min L K),pesoUnos r,pesoUnos d,
      show peso H n+L+2=peso H n+2+L by omega,
      show peso H n+min L K+2=peso H n+2+min L K by omega]
  exact f

theorem cortaTres {n H L : Nat} (p : 0<n) (r : 2^L ∣ iterar H n+1) :
    Directa n (H+L) ↔ Directa n (H+min L (3*(H-peso H n))) :=
  mesetaUniversal p r (tresPares _ _ (by omega))

#print axioms cortaListo
#print axioms directaListo
#print axioms mesetaUniversal
#print axioms cortaTres
end RamaImpar

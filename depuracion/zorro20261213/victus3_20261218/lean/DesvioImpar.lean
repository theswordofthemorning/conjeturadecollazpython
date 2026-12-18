import OptimaSeis

/-! Si el árbol excluye el prefijo de dos inversiones pares, toda visita admisible
a la salida impar tiene que haber pasado por el sitio inicial de la racha. -/
namespace DesvioImpar
open Salidas Reinicios FechaImpar RachaInversa BandaImpar

variable {d : Datos} {k l m j y : Nat}

-- Si l>0 aún hace falta una inversión impar. No ensayar la base
-- de una desviación mientras sólo se hayan retirado pares.
def espera (a : Datos) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | f+1,r,w =>
    if r=a.R then true else
      espera a f (r+1) (2*w+1) &&
      (if w%3=0 then ramas a 50 r (2*w/3) else true)

theorem detener {f r w : Nat} (ok : limites d=true) (e : espera d f r w=true)
    (c : w<2^r) (rel : Rel d k r w (l+1) (iterar j m))
    (mn : m<N d k) (p : peso j m≤d.e+(l+1)) : False := by
  induction f generalizing j r w with
  | zero => simp [espera] at e
  | succ f ih =>
    by_cases eq : r=d.R
    · subst r
      exact tope ok rel c mn p
    rw [espera,if_neg eq,Bool.and_eq_true] at e
    cases j with
    | zero =>
      have q := menor ok rel c
      rw [iterar] at q
      omega
    | succ j =>
      rw [ultimo] at rel
      rw [peso_ultimo] at p
      rcases Nat.mod_two_eq_zero_or_one (iterar j m) with a|a
      · exact ih e.1 (by rw [Nat.pow_succ]; omega) (par rel a) (by omega)
      have b := impar rel a
      have g := e.2
      rw [if_pos b.1] at g
      exact excluir ok ⟨by omega,50,g⟩ b.2 mn (by omega)

theorem sin_desvio {f : Nat} (ok : limites d=true) (des : espera d f 2 3=true)
    (tr : Todo l (Y d k) y) (mn : m<N d k) (it : iterar j m=y)
    (p : peso j m≤d.e+l) :
    ∃ i, j=i+l ∧ peso j m=peso i m+l ∧ iterar i m=Y d k ∧ peso i m≤d.e := by
  induction l generalizing j y with
  | zero =>
    simp [Todo] at tr
    exact ⟨j,rfl,rfl,by omega,by omega⟩
  | succ l ih =>
    have ini : Rel d k 0 0 (l+1) y := by simpa [Rel,Todo] using tr
    have a : N d k≤y := by
      have t := alto ini (by decide)
      have u := of_decide_eq_true ok
      have t1 : N d k≤Y d k := Nat.add_le_add u.1 (Nat.mul_le_mul_right k u.2.1)
      have b := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (l+1)) t1
      rw [Nat.pow_zero,Nat.one_mul] at t
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt b t))
    have c : y%3=2 := by
      have f : (2^(l+1)*(y+1))%3=0 := by
        rw [tr,Nat.pow_succ,Nat.mul_right_comm]
        omega
      have := RachaInversa.tres f
      omega
    cases j with
    | zero => rw [iterar] at it; omega
    | succ j =>
      rw [ultimo] at it
      rw [peso_ultimo] at p ⊢
      rw [← it] at ini
      rcases Nat.mod_two_eq_zero_or_one (iterar j m) with b|b
      · have eu : iterar j m=2*y := by
          unfold T at it
          rw [if_pos b] at it
          omega
        obtain ⟨i,hi,f,g⟩ := OptimaSeis.mitad eu mn (by omega) (by omega)
        have rel : Rel d k 2 3 (l+1) (iterar i m) := by
          unfold Rel
          unfold Todo at tr
          rw [f,show 2*(2*y)+1+3=4*(y+1) by omega,Nat.mul_left_comm (2^_) 4,tr]
          change 4*(3^(l+1)*(Y d k+1))=3^(l+1)*(4*(Y d k+1))
          ac_rfl
        exact False.elim (detener ok des (by decide) rel mn (by omega))
      have t := (RachaInversa.impar ini b).2
      have tr' : Todo l (Y d k) (iterar j m) := by simpa [Rel,Todo] using t
      obtain ⟨i,f,g,h,u⟩ := ih tr' rfl (by omega)
      exact ⟨i,by omega,by omega,h,u⟩

end DesvioImpar
#print axioms DesvioImpar.sin_desvio

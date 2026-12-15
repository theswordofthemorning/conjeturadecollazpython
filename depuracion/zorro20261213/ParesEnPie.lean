/- Una sola lectura a nivel uno después de tantas divisiones como
   permita la pendiente del prefijo. El plazo sólo depende del peso. -/
import QuinceSesenta
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2800000

theorem pesaFirme {r h : Nat} (e : Firme r h) : 2^h≤3^peso h r := by
  have a := e (iterar h r+1) h (Nat.le_refl _)
  rw [(alzarNueve h r _).1,Nat.pow_add] at a
  by_cases b : 2^h≤3^peso h r
  · exact b
  have v := Nat.mul_le_mul_right (iterar h r+1)
    (show 3^peso h r*3^2+1≤9*2^h by omega)
  rw [Nat.add_mul,Nat.one_mul] at v
  omega

theorem mismoPesoPar {j x : Nat} (a : 2^j ∣ x) : peso j x=0 := by
  obtain ⟨v,e⟩ := a
  have b := (alzar j 0 v).2
  rw [Nat.zero_add,←e] at b
  rw [b]
  clear b e v
  induction j with
  | zero => rfl
  | succ i ih => rw [peso,show T 0=0 by decide,ih]

theorem alzarPares {r h j : Nat} (e : Firme r h) (l : 2^(h+j)≤3^peso h r) :
    ∃ u, u<2^j ∧ Firme (r+9*2^h*u) (h+j) ∧ peso (h+j) (r+9*2^h*u)=peso h r := by
  obtain ⟨u,b,a⟩ := elegirCifra (iterar h r) 0 (3^(peso h r+2)) j (imparTres _)
  have q : 2^j ∣ iterar h (r+9*2^h*u) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [(alzarNueve h r u).1]
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_mod] using a 0
  have w : peso (h+j) (r+9*2^h*u)=peso h r := by
    rw [sumaPesos,mismoPesoPar q,Nat.add_zero,(alzarNueve h r u).2]
  refine ⟨u,b,?_,w⟩
  intro t i v
  by_cases z : i≤h
  · rw [desplazarOrigen (r+_) h j,Nat.add_assoc r,←Nat.mul_add]
    exact e _ _ z
  let n := r+9*2^h*u+9*2^(h+j)*t
  have b0 : peso (h+j) n=peso h r := by unfold n; rw [(alzarNueve _ _ t).2,w]
  have b1 : peso h n=peso h r := by
    unfold n
    rw [desplazarOrigen (r+_) h j,Nat.add_assoc r,←Nat.mul_add,(alzarNueve _ _ _).2]
  have wi : peso i n=peso h r := by
    have m := sumaPesos h (i-h) n
    have f := sumaPesos i (h+j-i) n
    rw [show h+(i-h)=i by omega] at m
    rw [show i+(h+j-i)=h+j by omega] at f
    omega
  have t1 := Vigentes.pendiente i n
  rw [wi] at t1
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans
    (Nat.mul_le_mul_right n (Nat.le_trans (Nat.pow_le_pow_right (by decide) v) l)) t1)
    (Nat.two_pow_pos i)

theorem trasladaFirme {r h : Nat} (e : Firme r h) (u : Nat) :
    Firme (r+9*2^h*u) h := by
  intro t j l
  rw [Nat.add_assoc,←Nat.mul_add]
  exact e _ j l

theorem bajoDoble {r h : Nat} (v : 3^peso h r<2^(h+1)) :
    ∃ t, iterar h (r+9*2^h*t)≤2*(r+9*2^h*t) := by
  refine ⟨iterar h r,?_⟩
  rw [(alzarNueve _ _ _).1,Nat.pow_add,Nat.mul_add,←Nat.mul_assoc 2 (9*2^h)]
  have e : 3^peso h r*3^2+1≤2*(9*2^h) := by rw [Nat.pow_succ] at v; omega
  have f := Nat.mul_le_mul_right (iterar h r) e
  rw [Nat.add_mul,Nat.one_mul] at f
  omega

theorem plazoPorPeso {r h : Nat} (p : 0<r) (e : Firme r h) :
    ∃ t, Adelanto (r+9*2^h*t) ((3^peso h r).log2+6) := by
  have a : h≤(3^peso h r).log2 :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr (pesaFirme e)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le a
  have b : 2^(h+j)≤3^peso h r := by
    rw [←hj]
    exact Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  obtain ⟨u,_,f,w⟩ := alzarPares e b
  let n := r+9*2^h*u
  have d : 3^peso (h+j) n<2^(h+j+1) := by
    unfold n
    rw [w,←hj]
    exact Nat.lt_log2_self
  obtain ⟨z,c⟩ := bajoDoble d
  have l : 3^peso (h+j) (n+9*2^(h+j)*z)≤2^(h+j+1) := by
    rw [(alzarNueve _ _ _).2]
    exact Nat.le_of_lt d
  obtain ⟨i,_,v,_⟩ := claseQuince (by omega) (trasladaFirme f z) c l
  refine ⟨u+2^j*(z+i),?_⟩
  rw [hj]
  rw [Nat.add_assoc (r+_),←Nat.mul_add,desplazarOrigen (r+_) h j,
      Nat.add_assoc r,←Nat.mul_add] at v
  exact v

#print axioms pesaFirme
#print axioms alzarPares
#print axioms plazoPorPeso
end RamaImpar

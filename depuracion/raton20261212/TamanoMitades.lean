/- En los tres niveles, con D fijo, la constante no depende de la escala. -/
import MitadesCamaleonas
namespace Camaleonas
open Salidas TresUnos CadenaDeCortes

def Insumo (D K : Nat) := Estimacion (1+2*D) (120*(1+2*D)) K

theorem potencia_brecha {h x y D K : Nat} (he : Insumo D K)
    (ht : Distintas h x y) (hd : diferencias h x y≤D) :
    2^(29*h) ≤ K*brecha x y^30 := by
  have hs := separacion he (by omega) ht hd
  apply (Nat.pow_le_pow_iff_left (n:=4*(1+2*D)) (by omega)).mp
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_right_comm 29,
    ←Nat.mul_assoc,←Nat.mul_assoc]
  rw [show 120*(1+2*D)-4*(1+2*D)=29*4*(1+2*D) by omega] at hs
  exact Nat.le_trans hs (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right he.1 (by omega)))

set_option exponentiation.threshold 5000 in
theorem tres_pesos {j q : Nat} (hn : NivelDePeso j q) : 3^(6*q)≤2^(7*j) := by
  obtain ⟨k,_,ht⟩ := hn
  rcases ht with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.pow_mul _ _ k,Nat.pow_mul _ _ k] <;>
    exact Nat.pow_le_pow_left (by decide) _

theorem maximo_peso {j x D : Nat} (hn : NivelDePeso j (peso j x))
    (hm : 2*peso (j/2) x≤peso j x+D) :
    (max (2^(j/2)) (3^peso (j/2) x))^6 ≤ 2^(7*(j/2)+6*D+4) := by
  rcases Nat.le_total (3^peso (j/2) x) (2^(j/2)) with h|h
  · rw [Nat.max_eq_left h,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.max_eq_right h]
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
  calc
    _ ≤ 3^(6*peso j x+6*D) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^(7*j)*2^(12*D) := by
      rw [Nat.pow_add,Nat.pow_mul 3 6 D,Nat.pow_mul 2 12 D]
      exact Nat.mul_le_mul (tres_pesos hn) (Nat.pow_le_pow_left (by decide) _)
    _ ≤ _ := by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem maximo_mitad {j x D : Nat} (hn : NivelDePeso j (peso j x))
    (hd : defectos j x≤D) :
    (max (2^(j/2)) (3^peso (j/2) x))^6 ≤ 2^(7*(j/2)+6*D+4) :=
  maximo_peso hn (medio_peso hd).1

theorem comparar_maximo (h x : Nat) :
    2^h*max x (iterar h x) ≤ max (2^h) (3^peso h x)*x+3^h := by
  rcases Nat.le_total (iterar h x) x with h₁|h₁
  · rw [Nat.max_eq_left h₁]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (Nat.le_add_right _ _)
  rw [Nat.max_eq_right h₁]
  exact Nat.le_trans (Dirigir.producto h x).2
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) _)

theorem comparar_brecha (h x : Nat) :
    2^h*brecha x (iterar h x) ≤ max (2^h) (3^peso h x)*x+3^h := by
  have ht : brecha x (iterar h x)≤max x (iterar h x) := by unfold brecha; omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ ht) (comparar_maximo h x)

def constante (D K : Nat) := 2^12*(K*2^(30+5*(6*D+4)))^3

theorem alternativas {h M x D K : Nat}
    (hm : M^6≤2^(7*h+6*D+4)) (ht : 2^(59*h) ≤ K*(M*x+3^h)^30) :
    2^(24*h) ≤ K*2^(30+5*(6*D+4))*x^30 ∨ 2^(11*h)≤K*2^30 := by
  rcases Nat.le_total (3^h) (M*x) with h₁|h₁
  · have ha := Nat.le_trans ht (Nat.mul_le_mul_left K (Nat.pow_le_pow_left
      (show M*x+3^h ≤ 2*(M*x) by omega) 30))
    have hb : M^30 ≤ 2^(35*h+5*(6*D+4)) := by
      have := Nat.pow_le_pow_left hm 5
      rw [←Nat.pow_mul,←Nat.pow_mul,show (7*h+6*D+4)*5=35*h+5*(6*D+4) by omega] at this
      exact this
    rw [Nat.mul_pow,Nat.mul_pow] at ha
    left
    apply Nat.le_of_mul_le_mul_left (c:=2^(35*h)) _ (Nat.pow_pos (by decide))
    rw [←Nat.pow_add,show 35*h+24*h=59*h by omega]
    apply Nat.le_trans ha
    apply Nat.le_trans (Nat.mul_le_mul_left K (Nat.mul_le_mul_left (2^30) (Nat.mul_le_mul_right _ hb)))
    rw [Nat.pow_add,Nat.pow_add 2 30]
    exact Nat.le_of_eq (by ac_rfl)
  · have ha := Nat.le_trans ht (Nat.mul_le_mul_left K (Nat.pow_le_pow_left
      (show M*x+3^h ≤ 2*3^h by omega) 30))
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm h 30,Nat.pow_mul 3 30] at ha
    have hb : (3^30)^h≤2^(48*h) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    right
    apply Nat.le_of_mul_le_mul_right (c:=2^(48*h)) _ (Nat.pow_pos (by decide))
    rw [←Nat.pow_add,show 11*h+48*h=59*h by omega,Nat.mul_assoc K]
    exact Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))

theorem absorber {h M x D K : Nat} (hx : 0<x)
    (hm : M^6≤2^(7*h+6*D+4)) (ht : 2^(59*h) ≤ K*(M*x+3^h)^30) :
    2^(24*h) ≤ (K*2^(30+5*(6*D+4)))^3*x^30 := by
  rcases alternativas hm ht with ha|ha
  · exact Nat.le_trans ha (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 3≠0) _))
  · have hc : 2^(11*h)≤K*2^(30+5*(6*D+4)) := Nat.le_trans ha
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hx))
    apply Nat.le_trans _ (Nat.pow_le_pow_left hc 3)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tamano_mitades {j x D K : Nat} (hx : 0<x) (hn : NivelDePeso j (peso j x))
    (he : Insumo D K) (hd : defectos j x≤D) :
    2^(12*j) ≤ constante D K*x^30 := by
  have hs := potencia_brecha he (mitades_distintas hx hn) hd
  have ha := Nat.mul_le_mul_left (2^((j/2)*30)) hs
  rw [←Nat.pow_add,show j/2*30+29*(j/2)=59*(j/2) by omega,Nat.mul_left_comm,
      Nat.pow_mul 2 (j/2) 30,←Nat.mul_pow] at ha
  have hb := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (comparar_brecha (j/2) x) 30))
  have hc := absorber hx (maximo_mitad hn hd) hb
  unfold constante
  rw [Nat.mul_assoc]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ hc)
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms potencia_brecha
#print axioms tres_pesos
#print axioms tamano_mitades
end Camaleonas

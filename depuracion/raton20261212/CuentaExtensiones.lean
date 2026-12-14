/- Tras un prefijo, contar exactamente las prolongaciones con encuentro equilibrado. -/
import PermutarRama
namespace Extensiones
open Salidas TresUnos PodaM

def acierta (k p q x y t : Nat) : Bool :=
  let a := x+3^p*t
  let b := y+3^q*t
  iterar k a == iterar k b && p+peso k a == q+peso k b

def cuenta (k p q x y : Nat) :=
  (List.range (2^k)).countP (acierta k p q x y)

theorem leer (k p q x y t : Nat) :
    acierta k p q x y t=true ↔ Apto k p q (x+3^p*t) (y+3^q*t) := by
  simp only [acierta,Apto,Bool.and_eq_true,beq_iff_eq]

theorem simetria (k p q x y : Nat) : cuenta k p q x y=cuenta k q p y x := by
  apply List.countP_congr
  intro t _
  rw [leer,leer]
  exact ⟨Apto.inv,Apto.inv⟩

theorem pares (k : Nat) :
    (((List.range (2^k)).map (2*·)) ++
      (List.range (2^k)).map (fun i => 2*i+1)).Perm (List.range (2^(k+1))) := by
  apply PlazoRama.permutar
  · rw [List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {a b} h => by show 2*a≠2*b; omega)
        (show (List.range (2^k)).Pairwise (· ≠ ·) from List.nodup_range)
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {a b} h => by show 2*a+1≠2*b+1; omega)
        (show (List.range (2^k)).Pairwise (· ≠ ·) from List.nodup_range)
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    omega
  · intro a ha
    simp only [List.mem_append,List.mem_map,List.mem_range] at ha
    rw [List.mem_range,Nat.pow_succ]
    rcases ha with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;> omega
  simp only [List.length_append,List.length_map,List.length_range,Nat.pow_succ]
  omega

theorem partir_cuenta (k p q x y : Nat) :
    cuenta (k+1) p q x y =
      cuenta k (p+x%2) (q+y%2) (T x) (T y) +
      cuenta k (p+(x+3^p)%2) (q+(y+3^q)%2) (T (x+3^p)) (T (y+3^q)) := by
  unfold cuenta
  rw [← (pares k).countP_eq,List.countP_append,List.countP_map,List.countP_map]
  congr 1
  · apply List.countP_congr
    intro t _
    simp only [Function.comp_apply,leer,partir]
  apply List.countP_congr
  intro t _
  simp only [Function.comp_apply,leer]
  have hu (a b : Nat) : a+3^b*(2*t+1)=a+3^b+3^b*(2*t) := by
    rw [Nat.mul_add,Nat.mul_one]; omega
  rw [hu,hu,partir]

def izq (k p q : Nat) := 8^p*9^q*72^k
def der (k p q : Nat) := 9^p*8^q*145^k

theorem rama {k p q x y i j : Nat}
    (h : cuenta k (p+i) (q+j) x y * izq k (p+i) (q+j) ≤ der k (p+i) (q+j)) :
    8^i*9^j*(cuenta k (p+i) (q+j) x y * izq k p q) ≤ 9^i*8^j*der k p q := by
  unfold izq der at *
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add] at h
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

theorem exponencial (k p q x y : Nat) : cuenta k p q x y * izq k p q ≤ der k p q := by
  induction k generalizing p q x y with
  | zero =>
    by_cases h : p=q
    · subst q
      have hl : cuenta 0 p p x y ≤ 1 := by
        unfold cuenta
        exact Nat.le_trans List.countP_le_length (by simp)
      apply Nat.le_trans (Nat.mul_le_mul_right _ hl)
      simp [izq,der,Nat.mul_comm]
    have : cuenta 0 p q x y = 0 := by
      simp [cuenta,List.range_succ,acierta,peso,h]
    simp [this]
  | succ k ih =>
    have h1 := rama (i:=x%2) (j:=y%2) (p:=p) (q:=q) (ih _ _ (T x) (T y))
    have h2 := rama (i:=(x+3^p)%2) (j:=(y+3^q)%2) (p:=p) (q:=q)
      (ih _ _ (T (x+3^p)) (T (y+3^q)))
    have hx (a b : Nat) : (a+3^b)%2=1-a%2 := by
      have : 3^b%2=1 := by rw [Nat.pow_mod]; simp
      omega
    rw [partir_cuenta,show izq (k+1) p q=izq k p q*72 by unfold izq; rw [Nat.pow_succ]; ac_rfl,
      show der (k+1) p q=der k p q*145 by unfold der; rw [Nat.pow_succ]; ac_rfl,
      ← Nat.mul_assoc,Nat.add_mul]
    rw [hx,hx] at h2 ⊢
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;>
      rcases (show y%2=0 ∨ y%2=1 by omega) with g|g <;>
      rw [h,g] at h1 h2 ⊢ <;> simp only [Nat.sub_zero,Nat.sub_self,Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.mul_one] at h1 h2 ⊢ <;> omega

theorem recorte {r p q x y : Nat} (hg : p+14*r≤q) :
    cuenta (128*r) p q x y ≤ 2^(127*r) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hg
  have he := exponencial (128*r) p q x y
  apply Nat.le_of_mul_le_mul_right _ (show 0<izq (128*r) p q from
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide)))
  apply Nat.le_trans he
  have hu := Nat.pow_le_pow_left
    (by decide +kernel : 8^14*145^128 ≤ 2^127*9^14*72^128) r
  have hv := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 8≤9) d) hu
  have hw := Nat.mul_le_mul_left (8^p*9^p) hv
  simp only [Nat.mul_pow,← Nat.pow_mul] at hw
  unfold der izq
  rw [hd,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hw (Nat.le_of_eq (by ac_rfl)))

def tras (h k p q x y : Nat) :=
  cuenta k (p+peso h x) (q+peso h y) (iterar h x) (iterar h y)

theorem prefijo (h k p q x y t : Nat) :
    Apto (h+k) p q (x+2^h*(3^p*t)) (y+2^h*(3^q*t)) ↔
    acierta k (p+peso h x) (q+peso h y) (iterar h x) (iterar h y) t=true := by
  rw [leer]
  unfold Apto
  rw [sumar,sumar h k (y+_),InicioTernario.peso_suma,InicioTernario.peso_suma h k (y+_),
    Transporte.peso_correr,Transporte.peso_correr,trasladar,trasladar,
    ←Nat.mul_assoc (3^(peso h x)),←Nat.mul_assoc (3^(peso h y)),
    ←Nat.pow_add,←Nat.pow_add,Nat.add_comm (peso h x) p,Nat.add_comm (peso h y) q]
  simp only [Nat.add_assoc]

theorem contar (h k p q x y : Nat) :
    tras h k p q x y = (List.range (2^k)).countP
      (fun t => acierta (h+k) p q x y (2^h*t)) := by
  apply List.countP_congr
  intro t _
  rw [leer (h+k),Nat.mul_left_comm (3^p) (2^h),Nat.mul_left_comm (3^q) (2^h),prefijo]

theorem mismos_bits {k t w : Nat} (p q x y : Nat) (he : t%2^k=w%2^k) :
    acierta k p q x y t=acierta k p q x y w := by
  apply Bool.eq_iff_iff.mpr
  rw [leer,leer,lista,lista,he]

theorem conservacion {h p q x y : Nat} (he : Apto h p q x y) (k : Nat) :
    Apto (h+k) p q x y := by
  unfold Apto
  rw [sumar,sumar h k y,InicioTernario.peso_suma,InicioTernario.peso_suma h k y,
      he.1,←Nat.add_assoc,←Nat.add_assoc,he.2]
  exact ⟨rfl,rfl⟩

#print axioms partir_cuenta
#print axioms exponencial
#print axioms recorte
#print axioms contar
end Extensiones

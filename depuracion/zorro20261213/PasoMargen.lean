/- Propagación de la barrera afín, incluidas las dos colas ilimitadas. -/
import BarreraMargen
namespace Franjas.Margen
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem finitas {n z c x y p q : Nat} (hz : z≤4) (hc : 0<c) (hn : 500≤n)
    (f : Dibujo z c x y p q) (b : 3888*x+38880 < evalua (umbral z c (x%27)) n)
    (m : Caja n x y) (s : Caja n (T x) (T y)) (ne : T x≠T y)
    (g : marca z c (x%27) = false) :
    Bajo n (T x) (T y) (p+x%2) (q+y%2) := by
  obtain ⟨f',hd,hc',r⟩ := moverDibujo hz hc hn f m (marcha x) (marcha y) s ne
  refine ⟨_,_,f',hd,?_⟩
  by_cases e : 55≤c
  · rw [grandeC _ _ (hc' e)]
    exact debajo s f'
  have a := List.all_eq_true.mp comprobadas z (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp a (c-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hc] at h
  have w := List.all_eq_true.mp h (x%27) (List.mem_range.mpr (by omega))
  have k : prueba z c (x%27) (x%2) := by
    rcases Nat.mod_two_eq_zero_or_one x with u|u
    · rw [u]; exact (Bool.and_eq_true_iff.mp w).1
    · rw [u]; exact (Bool.and_eq_true_iff.mp w).2
  simp only [prueba,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    g,Bool.false_eq_true] at k
  rw [mod27]
  rcases k with ((((l|l)|l)|l)|l)|l
  · have := r l.1
    omega
  · rw [l] at b
    simp only [evalua] at b
    have := m.1
    omega
  · contradiction
  · omega
  · rw [l]
    exact debajo s f'
  · exact comparar hn l b (marcha x)

theorem porArriba {n z x y p q : Nat} (m : Caja n x y)
    (h : 4≤z) (e : p=q+(z-1)) (a : x<3^(z-1)*y) : Bajo n x y p q := by
  have f : Dibujo (z+1) (3^(z-1)*y-x) x y p q := by
    simp [Dibujo,Figura,show z≠0 by omega,e]
    omega
  refine ⟨_,_,f,by omega,?_⟩
  rw [grandeZ _ _ (by omega : 5≤z+1)]
  exact debajo m f

theorem borde {n c u : Nat} (hn : 500≤n) (hc : 5≤c) (h : 54*u<256*n+462) :
    3888*u+38880 < evalua (umbral 4 c (u%27)) n := by
  have g : 19440 ≤ (umbral 4 c (u%27)).1 := by
    by_cases a : 26≤c
    · rw [grandeC _ _ a]
      simp [tope]
    have b : (List.range 21).all (fun j => (List.range 27).all fun t =>
        19440 ≤ (umbral 4 (j+5) t).1) = true := by decide +kernel
    have z := List.all_eq_true.mp b (c-5) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hc] at z
    exact of_decide_eq_true (List.all_eq_true.mp z (u%27) (List.mem_range.mpr (by omega)))
  have := Nat.mul_le_mul_right n g
  unfold evalua
  omega

theorem ilimitadas {n k x y p q u v a b : Nat} (hn : 500≤n) (m : Caja n x y)
    (s : Caja n u v) (i : Paso x u a) (d : Paso y v b)
    (eq : p=q+(3+k)) (e : x<3^(3+k)*y) : Bajo n u v (p+a) (q+b) := by
  have h : 9≤3^(2+k) := by
    rw [Nat.pow_add]
    have := Nat.pow_pos (n:=k) (show 0<3 by decide)
    omega
  rw [show 3+k=2+k+1 by omega,Nat.pow_succ',Nat.mul_assoc] at e
  rcases i with ⟨rfl,i⟩|⟨rfl,i⟩ <;> rcases d with ⟨rfl,d⟩|⟨rfl,d⟩
  · apply porArriba (z:=4+k) s (by omega) (by omega)
    rw [d,Nat.mul_left_comm (3^(2+k)) 2 v] at e
    rw [show 4+k-1=2+k+1 by omega,Nat.pow_succ',Nat.mul_assoc]
    omega
  · have hd := congrArg (fun z => 3^(2+k)*z) d
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^(2+k))] at hd
    have hc : 5≤3^(2+k)*v-u := by omega
    by_cases hk : k=0
    · subst k
      let c := 3^2*v-u
      have f : Dibujo 4 c u v (p+0) (q+1) := by
        simp [Dibujo,Figura,c]
        omega
      exact ⟨4,c,f,by unfold c; omega,borde hn (by unfold c; omega) (by have := m.2.1; omega)⟩
    · apply porArriba (z:=3+k) s (by omega) (by omega)
      rw [show 3+k-1=2+k by omega]
      omega
  · apply porArriba (z:=5+k) s (by omega) (by omega)
    rw [d,Nat.mul_left_comm (3^(2+k)) 2 v] at e
    rw [show 5+k-1=2+k+1+1 by omega,Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    omega
  · have hd := congrArg (fun z => 3^(2+k)*z) d
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^(2+k))] at hd
    apply porArriba (z:=4+k) s (by omega) (by omega)
    rw [show 4+k-1=2+k+1 by omega,Nat.pow_succ',Nat.mul_assoc]
    omega


def Objetivo (n x y p q : Nat) := Marca x y p q ∧ 16*x<27*n+23

theorem conserva {n x y p q : Nat} (hn : 500≤n) (m : Caja n x y)
    (s : Caja n (T x) (T y)) (ne : T x≠T y) (b : Bajo n x y p q)
    (neg : ¬Objetivo n x y p q) : Bajo n (T x) (T y) (p+x%2) (q+y%2) := by
  obtain ⟨z,c,f,hc,w⟩ := b
  by_cases a : z≤4
  · apply finitas a hc hn f w m s ne
    apply Bool.eq_false_iff.mpr
    intro k
    simp only [marca,Bool.and_eq_true,beq_iff_eq] at k
    obtain ⟨⟨rfl,rfl⟩,t⟩ := k
    simp [Dibujo,Figura] at f
    rw [t,show umbral 1 11 20=(6561,44469) by decide] at w
    simp only [evalua] at w
    exact neg ⟨⟨f.1,f.2,t⟩,by omega⟩
  · simp only [Dibujo,Figura,show z≠0 by omega,show z-1≠0 by omega,↓reduceIte] at f
    apply ilimitadas (k:=z-5) hn m s (marcha x) (marcha y) (by omega)
    rw [show 3+(z-5)=z-1-1 by omega]
    omega

theorem excluido {n x y p q : Nat} (m : Caja n x y) (b : Bajo n x y p q)
    (v : Vecinos x y p q) : False := by
  obtain ⟨z,c,f,hc,w⟩ := b
  unfold Vecinos at v
  unfold Dibujo Figura at f
  split at f
  · omega
  split at f
  · omega
  have a : z=2 := by omega
  rw [a] at f w
  simp at f
  rw [show c=1 by omega,show umbral 2 1 (x%27)=(3888,38880) by rfl] at w
  simp only [evalua] at w
  have := m.1
  omega

#print axioms conserva
end Franjas.Margen

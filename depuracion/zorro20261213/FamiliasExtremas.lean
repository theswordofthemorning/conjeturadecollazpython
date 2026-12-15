/- De una fila comprobada al primer encuentro con reloj extremo. -/
import DosSalidasExtremas
import EjemplosArbol
namespace RamaImpar.Extremos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 7000000
attribute [local irreducible] iterar peso T

theorem subeTabla {n m h : Nat}
    (e : extrema n h m (h+5) 0 (peso (h+3) m) (iterar (h+3) m)=true)
    (i : Nat) : Solo (n+9*2^h*i) (m+2^(h+3)*i) h := by
  unfold Solo
  rw [(alzar _ _ _).1,(alzar _ _ _).2]
  exact deTabla e i

theorem creceCoste {h p : Nat} (b : 9*2^(h+1)<3^p) (a : Nat) :
    9*2^(h+a+1)<3^(p+a) := by
  have g := Nat.mul_lt_mul_of_pos_right b (Nat.two_pow_pos a)
  have u := Nat.mul_le_mul_left (3^p) (Nat.pow_le_pow_left (by decide : 2≤3) a)
  rw [show h+a+1=h+1+a by omega,Nat.pow_add 2 (h+1),Nat.pow_add 3 p,←Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le g u

theorem fecha {f : Fila} {t a : Nat} (v : revisa f=true) (s : Salida f t a) :
    Forzada (N f t) (M f t) (f.h+a+2) := by
  simp only [revisa,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨mp,ml,pp,o,b,g,r,d⟩,e⟩,j⟩ := v
  obtain ⟨z,u,bz⟩ := s
  have w : 0<W f := by unfold W; omega
  obtain ⟨eq,l⟩ := traslada o w (by omega) t
  have a1 : iterar f.h (N f t)=X f+3^W f*t := (alzarNueve _ _ _).1
  have a2 : iterar (f.h+3) (M f t)=Y f+3^P f*t := (alzar _ _ _).1
  rw [←a1,←a2] at eq l
  obtain ⟨r1,r2,z1,z2⟩ := dosSitios (a:=a) eq (by rw [l,Nat.add_right_comm]; exact u) bz
  let B := f.h+2-min (W f) (P f)
  have bl : f.h-peso f.h f.n≤B := by unfold B W; omega
  have bh : 2^(f.K+1)*3^(f.h-peso f.h f.n)<3^(f.K+1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bl)) g
  have no : ¬Directa (N f t) (f.h+a) := by
    intro c
    have r0 : 0<N f f.k := by unfold N; omega
    exact soloIdentidad r0 e (necesario (by omega) bh r r1 c)
  have sg : Solo (N f t) (M f t) (f.h+a) :=
    estable (by change f.h+2≤P f+B; unfold B; omega) pp g d (subeTabla j) r2
  have pm : 0<M f t := by unfold M; omega
  have lm : M f t<N f t := by
    unfold M N
    rw [Nat.pow_add,Nat.mul_assoc (2^f.h),Nat.mul_left_comm _ (2^3),Nat.mul_assoc 9]
    omega
  have q1 : peso (f.h+a) (N f t)+2=W f+a := by
    rw [sumaPesos,pesoUnos r1,show peso f.h (N f t)=peso f.h f.n from (alzarNueve _ _ _).2]
    unfold W
    omega
  have q2 : peso (f.h+a+3) (M f t)=P f+a := by
    rw [show f.h+a+3=f.h+3+a by omega,sumaPesos,pesoUnos r2,
        show peso (f.h+3) (M f t)=P f from (alzar _ _ _).2]
  apply primera pm lm _ _ _ no sg
  · rw [q1,q2,show f.h+a+3=f.h+3+a by omega,Salidas.sumar,Salidas.sumar (f.h+3)]
    exact z1
  · rw [show f.h+a+3=f.h+3+a by omega,Salidas.sumar,Salidas.sumar (f.h+3)]
    exact z2
  · rw [q1,q2,show min (W f+a) (P f+a)=min (W f) (P f)+a by omega]
    exact creceCoste b a

theorem progresion {f : Fila} (l : f ∈ filas) (a : Nat) :
    ∃ t, ∀ i, Forzada (N f t+9*2^(f.h+a+2)*i) (M f t+2^(f.h+a+2+3)*i) (f.h+a+2) := by
  obtain ⟨t,c⟩ := realiza f a
  refine ⟨t,fun i => ?_⟩
  have g := fecha (List.all_eq_true.mp cinco _ l) (c i)
  unfold N M at *
  rw [(mueve f.n f.m f.h t (a+2) i).1,(mueve f.n f.m f.h t (a+2) i).2,
      ←Nat.add_assoc f.h a 2] at g
  exact g

#print axioms fecha
#print axioms progresion
end RamaImpar.Extremos

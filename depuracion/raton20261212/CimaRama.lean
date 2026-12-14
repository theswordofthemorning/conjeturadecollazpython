/- Los dos números originales se leen en los índices n y n+7 de la rama de cero. -/
import CuentaRama

namespace PlazoRama
open Salidas PruebaM SieteRelojes PodaM

def A (n : Nat) := 2*n+13

theorem a_rama {n : Nat} (hn : 1≤n) :
    iterar 2 (Z (2*n-1))=destino 0 n := by
  have ht := escala 0 n
  have hg : 9^n=3*3^(2*n-1) := by
    rw [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤2*n),Nat.pow_mul]
  rw [hg] at ht
  have hl := suma_uno (2*n-1)
  have hr := resto_cima (by omega : (2*n-1)%2=1)
  simp only [iterar,T]
  split <;> split <;> omega

theorem finales {n : Nat} (hn : 13≤n) (m : Nat) :
    iterar (A n+(m+3)) (M (A n)) =
      iterar (m+1) (destino (destino 0 n) 7) ∧
    iterar (A n+(m+3)) (729*M (A n)) =
      iterar (m+1) (destino 0 n) := by
  have ha : 38≤A n := by unfold A; omega
  have h1 : iterar 2 (Z (A n))=destino 0 (n+7) := by
    rw [show A n=2*(n+7)-1 by unfold A; omega]
    exact a_rama (by omega)
  have h2 : iterar 2 (Z (A n-14))=destino 0 n := by
    rw [show A n-14=2*n-1 by unfold A; omega]
    exact a_rama (by omega)
  rw [sumar (A n),sumar (A n),cima,arriba _ ha,show m+3=2+(m+1) by omega,
      sumar 2,sumar 2,h1,h2,CotaRama.concatenar]
  exact ⟨rfl,rfl⟩

def Encuentro (n m : Nat) :=
  Cita (A n+(m+3)) (M (A n)) (729*M (A n))

theorem basta {n m : Nat} (hn : 13≤n) (he : Exito m 7 (destino 0 n)) :
    Encuentro n m := by
  refine ⟨A n+(m+3),A n+(m+3),Nat.le_refl _,Nat.le_refl _,?_⟩
  rw [(finales hn m).1,(finales hn m).2]
  exact he.1.symm

theorem crece {m : Nat} (hm : 6≤m) : 64+2*(m-6)≤2^m := by
  induction hm with
  | refl => decide
  | @step m hm ih => rw [Nat.pow_succ]; omega

theorem criterio {n m : Nat} (hn : 13≤n) (hm : 2^m≤n) :
    Encuentro n m ↔ Exito m 7 (destino 0 n) := by
  refine ⟨?_,basta hn⟩
  rintro ⟨i,j,hi,hj,he⟩
  have hf := Nat.lt_two_pow_self (n:=m)
  have ha : 39≤A n := by unfold A; omega
  have ho : A n%2=1 := by unfold A; omega
  have hij : i=j := by
    by_cases hl : m<30
    · have hs := (exacto ha ho (by omega) (by omega)).mp he
      omega
    have hu := crece (by omega : 6≤m)
    exact sincronizar (by omega : 33≤m+3) (by unfold A; omega) hi hj he
  subst j
  have hu := congrArg (iterar (A n+(m+3)-i)) he
  rw [← sumar,← sumar,Nat.add_sub_of_le hi,(finales hn m).1,(finales hn m).2] at hu
  exact (fisica (grande (w:=0) (by omega : m+3≤2*n))).mp
    ⟨m+1,m+1,Nat.le_refl _,Nat.le_refl _,hu.symm⟩

theorem periodo_mersenne {n m : Nat} (hn : 13≤n) (hm : 2^m≤n) (i : Nat) :
    Encuentro (n+i) m ↔ prueba m 7 (2*casilla 0 n m i)=true := by
  rw [criterio (by omega) (by omega), comprobacion]
  exact indice 0 n m i 7

#print axioms finales
#print axioms criterio
#print axioms periodo_mersenne
end PlazoRama

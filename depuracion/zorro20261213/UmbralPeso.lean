/- El plazo adaptativo conserva infinitos fallos del criterio elemental
   si una de las dos prolongaciones binarias sigue sin señal. -/
import ContinuidadPeso
namespace UmbralPeso
open Salidas TresUnos EntradaDirecta FiltroPeso ContinuarFiltroTres ClasePeso
open ContinuidadPeso InduccionTresClases InduccionVecinas

def Detecta (a : Nat) := Real (k a) (x a) (plazo (k a)) ∨ Real (k a) (y a) (plazo (k a))
def Uniforme (a j : Nat) := ∀ t, 0<t → Detecta (a+2^j*t)

theorem eleccion (b J : Nat) : ∃ c, (c=1 ∨ c=2) ∧ (b+2^J*c)%9≠5 := by
  have l : 2^J%3≠0 := by
    induction J with
    | zero => decide
    | succ J ih => rw [Nat.pow_succ']; omega
  by_cases h : (b+2^J)%9=5
  · exact ⟨2,Or.inr rfl,by omega⟩
  exact ⟨1,Or.inl rfl,by omega⟩

theorem reserva {a J r : Nat} (p : 2*r≤peso J (z a))
    (w : plazo (k a)≤3*r) (n : ¬Hay a J) (g : a%9≠5) : ¬Detecta a := by
  have u : 15≤plazo (k a) := by
    unfold plazo altura
    have := Nat.le_max_left 20 (k a).log2
    omega
  obtain ⟨L,e⟩ := Nat.exists_eq_add_of_le u
  have q : ¬Hay a L := by
    rintro ⟨i,l,f⟩
    by_cases b : i≤J
    · exact n ⟨i,b,f⟩
    have h : 2*r≤peso i (z a) := by
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show J≤i by omega)
      rw [sumarPeso]; omega
    have s : 2^(15+i)≤3^(peso i (z a)) := by
      calc
        _ ≤ 2^(3*r) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3^(2*r) := by
          rw [Nat.pow_mul,Nat.pow_mul]
          exact Nat.pow_le_pow_left (by decide) _
        _ ≤ _ := Nat.pow_le_pow_right (by decide) h
    unfold Comun Prueba at f
    rw [Nat.pow_add 3 10] at f
    omega
  rintro (x0|y0)
  · have t := directa (k:=k a) (a:=x a) (e:=0) (Or.inl ⟨rfl,rfl⟩) x0
    rw [e,(salida a L).1] at t
    exact t.elim g q
  have t := directa (k:=k a) (a:=y a) (e:=2) (Or.inr ⟨rfl,rfl⟩) y0
  rw [e,(salida a L).2] at t
  exact q t

theorem contraejemplo {a j : Nat} (r : ¬Dos a j) (M : Nat) :
    ∃ t, 0<t ∧ M<k (a+2^j*t) ∧ ¬Detecta (a+2^j*t) := by
  let s := 35+2*j+a+M
  let J := j+1+2*s
  obtain ⟨t,h,u,p⟩ := prolongar r (2*s)
  let b := a+2^j*t
  obtain ⟨c,f,v⟩ := eleccion b J
  let A := b+2^J*c
  have q : 2^J=2^j*2^(1+2*s) := by unfold J; rw [Nat.add_assoc,Nat.pow_add]
  have d : A=a+2^j*(t+2^(1+2*s)*c) := by
    unfold A b
    rw [q,Nat.mul_assoc (2^j) (2^_),Nat.add_assoc,← Nat.mul_add]
  have l : 0<t+2^(1+2*s)*c := Nat.add_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide))
    (by omega))
  refine ⟨_,l,?_⟩
  rw [← d]
  have m : J<2^J := Nat.lt_two_pow_self
  have g : 2^J≤A ∧ A<4*2^J := by
    have z1 := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (n:=j) (by decide : 0<2))
    rw [← q] at z1
    have z2 : a<2^J := by unfold J s at m ⊢; omega
    unfold A b
    rcases f with rfl|rfl <;> omega
  have w : k A<2^(15+J+2) := by
    rw [Nat.pow_add 2 (15+J),Nat.pow_add 2 15]
    unfold k
    omega
  have ht := (Nat.log2_lt (n:=k A) (by unfold k; omega)).mpr w
  have h1 : plazo (k A)≤3*s := by
    unfold plazo altura
    unfold J at ht
    unfold s at ht ⊢
    omega
  have m1 : M<k A := by
    have h2 : M≤J := by unfold J s; omega
    unfold k
    omega
  have n : ¬Hay A J := fun z0 => u.1 ((comparte (a:=b) (J:=J) c).mp z0)
  have y1 : z A=z b+2^J*(531441*c) := by
    unfold A z
    rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_left_comm 531441 (2^J)]
  have y2 : 2*s≤peso J (z A) := by rw [y1,pesoTrasladado]; exact p
  exact ⟨m1,reserva y2 h1 n v⟩

theorem dosRamas {a j : Nat} (q : Dos a j) (t : Nat) : Hay (a+2^j*t) (j+1) := by
  have h : a+2^j*t=(a+2^j*(t%2))+2^(j+1)*(t/2) := by
    rw [Nat.pow_succ,Nat.mul_assoc (2^j) 2,Nat.add_assoc,← Nat.mul_add,
        Nat.mod_add_div]
  rw [h,comparte (t:=t/2)]
  rcases Nat.mod_two_eq_zero_or_one t with u|u
  · rw [u,Nat.mul_zero,Nat.add_zero]; exact q.1
  rw [u,Nat.mul_one]; exact q.2

theorem acierto {a j : Nat} (h : j≤384) (g : 32≤a ∨ 5≤j) (q : Dos a j)
    {t : Nat} (p : 0<t) :
    Real (k (a+2^j*t)) (y (a+2^j*t)) (15+(j+1)) ∧
    15+(j+1)≤plazo (k (a+2^j*t)) := by
  have m : 1048576≤k (a+2^j*t) := by
    unfold k
    rcases g with g|g
    · omega
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) g) (show 1≤t by omega)
    omega
  have w := (real (J:=j+1) m (by omega)).2.mpr (dosRamas q t)
  have c : 2^(15+j)≤k (a+2^j*t) := by
    have z1 := Nat.mul_le_mul_left (2^j) (show 1≤t by omega)
    rw [Nat.mul_one] at z1
    rw [Nat.pow_add]
    unfold k; omega
  have b := (Nat.le_log2 (by omega)).mpr c
  have l := Nat.le_max_right 20 (k (a+2^j*t)).log2
  unfold plazo altura
  exact ⟨w,by omega⟩

theorem criterio {a j : Nat} (h : j≤384) (g : 32≤a ∨ 5≤j) : Uniforme a j ↔ Dos a j := by
  constructor
  · intro w
    apply Classical.byContradiction
    intro c
    obtain ⟨v,p,_,n⟩ := contraejemplo c 0
    exact n (w v p)
  intro q t p
  obtain ⟨⟨i,l,w⟩,u⟩ := acierto h g q p
  exact Or.inr ⟨i,by omega,w⟩

theorem cubre {a j : Nat} (h : j≤384) (g : 32≤a ∨ 5≤j) (q : Dos a j) {t : Nat} (p : 0<t) :
    Completa (k (a+2^j*t)) (plazo (k (a+2^j*t))) := by
  let b := a+2^j*t
  obtain ⟨w,u⟩ := acierto h g q p
  have e := quince b
  have z1 : iterar 15 (x b)=iterar 15 (y b) := e.1.trans e.2.1.symm
  refine Or.inr ⟨HuellaPrefijo.directos ⟨15,15,by omega,by omega,z1⟩,Or.inr ?_⟩
  exact CuarentaQuince.crece u (apoyo (k:=k b) (a:=y b) (e:=2) (Or.inr ⟨rfl,rfl⟩) w)

theorem periodo (a j t : Nat) : k (a+2^j*t)=k a+2^(15+j)*t := by
  unfold k
  rw [Nat.pow_add,Nat.mul_assoc (2^15),Nat.mul_add,Nat.add_assoc]

#print axioms eleccion
#print axioms reserva
#print axioms contraejemplo
#print axioms dosRamas
#print axioms acierto
#print axioms criterio
#print axioms cubre
#print axioms periodo
end UmbralPeso

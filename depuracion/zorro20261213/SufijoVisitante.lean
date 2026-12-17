/- Codificación de sufijos mediante el aditivo. Aritmética en naturales
   para la comparación con un camino inverso de ganancia máxima. -/
import UmbralVisitante
namespace SufijoVisitante
open Salidas

def cuenta : List Bool → Nat
  | [] => 0
  | b::w => if b then cuenta w + 1 else cuenta w

def aditivo : List Bool → Nat
  | [] => 0
  | b::w => 2*aditivo w + (if b then 3^(cuenta w) else 0)

def palabra : Nat → Nat → List Bool
  | 0,_ => []
  | n+1,x => (x%2==1) :: palabra n (T x)

theorem longitud (n x : Nat) : (palabra n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [palabra,List.length_cons,ih]

theorem afin (n x : Nat) :
    2^n * iterar n x = 3^(cuenta (palabra n x))*x + aditivo (palabra n x) := by
  induction n generalizing x with
  | zero => simp [iterar,aditivo,palabra,cuenta]
  | succ n ih =>
    rw [iterar,palabra,cuenta,aditivo,Nat.pow_succ' (m:=2),Nat.mul_assoc,ih,
        Nat.mul_add,← Nat.mul_assoc 2,Nat.mul_comm 2 (3^_),Nat.mul_assoc]
    by_cases h : x%2=1
    · have u : 2*T x=3*x+1 := by unfold T; split <;> omega
      simp only [h,beq_self_eq_true, if_true, Nat.pow_succ, u, Nat.mul_add,
        Nat.mul_one,Nat.mul_assoc]
      omega
    · have u : 2*T x=x := by unfold T; split <;> omega
      have e : x%2=0 := by omega
      simp only [e,u]
      rfl

theorem impar (r : Nat) : 3^r%2=1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; omega

theorem unica {a b : List Bool} (l : a.length=b.length) (p : cuenta a=cuenta b)
    (c : aditivo a=aditivo b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at l
    | cons y b =>
      have h : a.length=b.length := by simpa using l
      have u := impar (cuenta a)
      have v := impar (cuenta b)
      cases x <;> cases y <;> simp only [cuenta,aditivo,Bool.false_eq_true,if_false,if_true] at p c
      · exact congrArg (List.cons false) (ih h p (by omega))
      · omega
      · omega
      · have t : cuenta a=cuenta b := by omega
        rw [t] at c
        exact congrArg (List.cons true) (ih h t (by omega))

-- Cada sufijo no vacío tiene ganancia a lo sumo A/D.
def Acotada (A D : Nat) : List Bool → Prop
  | [] => True
  | b::w => 3^(cuenta (b::w))*D ≤ 2^(w.length+1)*A ∧ Acotada A D w

theorem ancho {w : List Bool} {A D : Nat} (h : Acotada A D w) :
    3*aditivo w*D ≤ cuenta w * (2^w.length*A) := by
  induction w with
  | nil => simp [aditivo,cuenta]
  | cons b w ih =>
    obtain ⟨u,v⟩ := h
    have t := ih v
    cases b
    · change 3*(2*aditivo w+0)*D ≤ cuenta w*(2^(w.length+1)*A)
      rw [Nat.add_zero,Nat.mul_left_comm 3 2, Nat.mul_assoc 2, Nat.pow_succ',
        Nat.mul_assoc 2, Nat.mul_left_comm (cuenta w)]
      omega
    · change 3^(cuenta w+1)*D ≤ 2^(w.length+1)*A at u
      change 3*(2*aditivo w+3^(cuenta w))*D ≤ (cuenta w+1)*(2^(w.length+1)*A)
      rw [Nat.pow_succ', Nat.pow_succ' (m:=2), Nat.mul_assoc 2] at u
      rw [Nat.mul_add,Nat.add_mul,Nat.mul_left_comm 3 2,Nat.mul_assoc 2,
         Nat.pow_succ' (m:=2),Nat.mul_assoc 2,Nat.succ_mul (cuenta w),Nat.mul_left_comm (cuenta w)]
      omega

-- Una clase de aditivos módulo 3^r. El reloj del máximo es l, el del
-- sufijo es l+d. El cociente del aditivo queda en un intervalo corto.
theorem indice {w : List Bool} {l d r : Nat}
    (p : cuenta w=r) (n : w.length=l+d) (c : Acotada (3^r) (2^l) w) :
    3*(aditivo w / 3^r) ≤ r*2^d := by
  have u := ancho c
  rw [n,p,Nat.pow_add] at u
  have v : 3*aditivo w ≤ r*2^d*3^r := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<2) (n:=l))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using u
  have t := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self (aditivo w) (3^r))
  rw [← Nat.mul_assoc] at t
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans t v) (Nat.pow_pos (by decide))

theorem codigo {a b : List Bool} {r : Nat} (l : a.length=b.length)
    (p : cuenta a=r) (q : cuenta b=r)
    (f : aditivo a%3^r=aditivo b%3^r)
    (g : aditivo a/3^r=aditivo b/3^r) : a=b := by
  apply unica l (p.trans q.symm)
  have e := Nat.mod_add_div (aditivo a) (3^r)
  rw [f,g,Nat.mod_add_div] at e
  exact e.symm

theorem constantes :
    103494^32 > 3*100000^32 ∧ 102189^32 < 2*100000^32 ∧
    5*103494+3*100000 < 8*102189 ∧
    624*15849*34 + 5849*1000 > 34*1000*10000 ∧ 624*34 > 15000 ∧
    5*1585 < 8*1000 := by decide +kernel

#print axioms afin
#print axioms longitud
#print axioms unica
#print axioms ancho
#print axioms indice
#print axioms codigo
#print axioms constantes
end SufijoVisitante

namespace SufijoVisitante
open Salidas

-- Cuando los pasos concuerdan se sabe el resto de ambos sitios.
theorem divide {n x y : Nat} (h : palabra n x=palabra n y) :
    2^n ∣ x-y := by
  have a := afin n x
  rw [h] at a
  have b := afin n y
  have c : Nat.Coprime (2^n) (3^(cuenta (palabra n y))) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.pow_left _ (by decide))
  apply c.dvd_of_dvd_mul_left
  exact ⟨iterar n x-iterar n y, by rw [Nat.mul_sub,Nat.mul_sub]; omega⟩

theorem concordancia {n x y : Nat} (h : palabra n x=palabra n y) :
    x%2^n=y%2^n := by
  have aux {a b : Nat} (l : b≤a) (u : palabra n a=palabra n b) :
      a%2^n=b%2^n := by
    obtain ⟨k,e⟩ := divide u
    rw [show a=b+2^n*k by omega,Nat.add_mul_mod_self_left]
  rcases Nat.le_total x y with v|v
  · exact (aux v h.symm).symm
  · exact aux v h

-- Para A=3^J-1, el cociente de A*r módulo una vuelta distingue
-- los restos r de una misma congruencia y toma a lo sumo A valores.
theorem corto {r A m : Nat} (a : 0<A) (l : r<m) :
    A*r/m < A := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<m)).mpr
  exact Nat.mul_lt_mul_of_pos_left l a

theorem separa {r s A m : Nat} (a : 0<A) (w : A*r%m=A*s%m)
    (g : A*r/m=A*s/m) : r=s := by
  apply Nat.mul_left_cancel a
  have e := Nat.mod_add_div (A*r) m
  rw [w,g,Nat.mod_add_div] at e
  exact e.symm

#print axioms divide
#print axioms concordancia
#print axioms corto
#print axioms separa
end SufijoVisitante

namespace SufijoVisitante

-- Relacionar las dos fechas en el mismo sitio físico. El representante
-- x puede variar entre historias que comparten el competidor de aditivo A.
theorem resto {x y z r l d A B : Nat}
    (real : 2^(l+d)*x=3^r*y+B) (otra : 2^l*x=3^r*z+A) :
    B%3^r=(2^d*A)%3^r := by
  rw [Nat.add_comm l,Nat.pow_add,Nat.mul_assoc,otra,Nat.mul_add,
      Nat.mul_left_comm (2^d) (3^r)] at real
  have f := congrArg (fun a => a%3^r) real
  rw [Nat.add_comm (3^r * _) _,Nat.add_comm (3^r * y) _,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at f
  exact f.symm

def Compatible (r l d A : Nat) (w : List Bool) : Prop :=
  w.length=l+d ∧ cuenta w=r ∧ Acotada (3^r) (2^l) w ∧
  ∃ x y z, 2^(l+d)*x=3^r*y+aditivo w ∧ 2^l*x=3^r*z+A

-- Un código finito para cada fibra, con la división entera del enunciado.
theorem fibra {r l d A : Nat} :
    ∃ f : List Bool → Nat,
      (∀ w, Compatible r l d A w → f w ≤ r*2^d/3) ∧
      (∀ u v, Compatible r l d A u → Compatible r l d A v → f u=f v → u=v) := by
  refine ⟨fun w => aditivo w/3^r, ?_, ?_⟩
  · rintro w ⟨n,p,c,_⟩
    have t := indice p n c
    dsimp
    omega
  · rintro u v ⟨n,p,_,x,y,z,h,g⟩ ⟨m,q,_,a,b,c,i,j⟩ e
    exact codigo (n.trans m.symm) p q ((resto h g).trans (resto i j).symm) e

#print axioms resto
#print axioms fibra
end SufijoVisitante

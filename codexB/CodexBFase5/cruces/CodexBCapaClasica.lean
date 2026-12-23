import CodexBUnicaEnLaCapa
import CodexBUveReal

/- Codex B · Coordenadas en el mapa clásico. Si las dos ramas
   entran por predecesores distintos, la V clásica queda exactamente
   una capa antes del contacto de T en ambos relojes clásicos. -/
namespace CodexBCapaClasica
open Salidas (T iterar)
open Reinicios (peso)
open IgualdadIdentitaria (camino camino_mas_uno paso_impar paso_par)
open CodexBUveReal (atajo)
open CodexBVertice (EsV impar)
open CodexBVisita (paso)
open CodexBCartografia (anota)
attribute [local irreducible] T iterar peso camino
variable {x y i j z m : ℕ}

def reloj (x i : ℕ) := i+peso i x
def Par (x v a : ℕ) := camino a x=v ∧ camino (a+1) x=v/2
def Impar (x v a : ℕ) := 0<a ∧ camino (a-1) x = impar v ∧ Par x v a

theorem llega (p : iterar i x%2=0) (g : iterar (i+1) x=z) :
    iterar i x=2*z ∧ Par x (2*z) (reloj x (i+1)-1) := by
  rw [paso,T,ite_eq_left p] at g
  have t : iterar i x=2*z := by omega
  have h : reloj x (i+1)-1 = i+peso i x := by
    rw [reloj,CodexBImparesDistintos.peso_uno,p];omega
  rw [h]
  refine ⟨t,by unfold Par;rw [camino_mas_uno,atajo,paso_par p,t];omega⟩

theorem salta (p : iterar j y%2=1) (g : iterar (j+1) y=z) :
    EsV (2*z) ∧ Impar y (2*z) (reloj y (j+1)-1) := by
  rw [paso,T,ite_eq_right (by omega)] at g
  have t : 3*iterar j y+1=2*z := by omega
  have h : reloj y (j+1)-1=j+peso j y+1 := by
    rw [reloj,CodexBImparesDistintos.peso_uno,p];omega
  rw [h]
  refine ⟨by unfold EsV;omega,by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel,atajo,impar];omega
  have h₁ : camino (j+peso j y+1) y=2*z := by rw [camino_mas_uno,atajo,paso_impar p,t]
  exact ⟨h₁,by rw [camino_mas_uno,h₁,paso_par (by omega)]⟩

theorem marca (a : iterar (i+1) x=z) (b : iterar (j+1) y=z)
    (d : iterar i x ≠ iterar j y) :
    EsV (2*z) ∧
    ((Par x (2*z) (reloj x (i+1)-1) ∧ Impar y (2*z) (reloj y (j+1)-1)) ∨
     (Impar x (2*z) (reloj x (i+1)-1) ∧ Par y (2*z) (reloj y (j+1)-1))) := by
  have h : iterar i x%2≠iterar j y%2 := by
    rw [paso,T] at a b
    split_ifs at a b <;> omega
  rcases Nat.mod_two_eq_zero_or_one (iterar i x) with f|f
  · have p := salta (by omega : iterar j y%2=1) b
    exact ⟨p.1,Or.inl ⟨(llega f a).2,p.2⟩⟩
  have p := salta f a
  exact ⟨p.1,Or.inr ⟨p.2,(llega (by omega) b).2⟩⟩

theorem fechas {u : ℤ × ℤ} (a : anota x (i+1) y (j+1) u) :
    ((reloj x (i+1)-1:ℕ):ℤ)-((reloj y (j+1)-1:ℕ):ℤ)=u.1+u.2 := by
  rw [←a.2]
  simp only [Prod.fst_sub,Prod.snd_sub,CodexBCartografia.marca,reloj]
  omega

theorem mitad (t : 0<m) (u : 2^m∣x+1) (d : 4∣iterar m x) :
    let V := 2*iterar (m+2) x
    EsV V ∧ V = iterar (m+1) x ∧ V=3*iterar m (x/2)+1 ∧
    Par x V (2*m+1) ∧ Impar (x/2) V (2*m) := by
  have z := (CodexBPrimeraTrasLaRacha.altura t u).2
  have f := CodexBLongitudDelVector.punto u d t
  have l : iterar (m+1) x%2=0 := by rw [paso,T];split <;> omega
  have k : iterar m (x/2)%2=1 := by
    rw [show m=m-1+1 by omega,paso,T]
    split <;> omega
  have r := llega l (rfl : iterar (m+1+1) x = iterar (m+2) x)
  have s := salta k f.1.symm
  have e : reloj x (m+1+1)-1=2*m+1 := by
    rw [reloj,CodexBImparesDistintos.peso_uno,CodexBImparesDistintos.peso_uno,l,
      (CodexBImpulsoDelUltimo.racha u le_rfl).2]
    omega
  have g : reloj (x/2) (m+1)-1=2*m := by
    have := fechas (i:=m+1) f
    rw [e] at this
    simp only at this
    omega
  rw [e] at r
  rw [g] at s
  have a := f.1.symm
  rw [paso,T,ite_eq_right (by omega)] at a
  exact ⟨s.1,r.1.symm,by omega,r.2,s.2⟩

end CodexBCapaClasica
#print axioms CodexBCapaClasica.marca
#print axioms CodexBCapaClasica.fechas
#print axioms CodexBCapaClasica.mitad

import CodexBOrdenTotalAfin

/- Codex B · Árbol inverso completo con presupuesto de impares.
   No se acota el número de divisiones. Los nodos incluyen
   la longitud para distinguir recorridos repetidos en el centro. -/
namespace CodexBArbolLevantado
open Salidas Reinicios CodexBMenorPaso CodexBOrdenTotalAfin CodexBBrechaRelativa
attribute [local irreducible] T iterar peso
variable {x y z m A B w d e n k u : ℕ}

def Nodo (z w y d : ℕ) := iterar d y=z ∧ peso d y≤w
def salto (w y d : ℕ) := 2^d*3^(w-peso d y)
def eleva (w n y d : ℕ) := y+salto w y d*n

theorem ruta (g : Nodo z w y d) : Ruta z w y (salto w y d) :=
  ⟨d,g.1,g.2,rfl⟩

theorem sube (g : Nodo z w y d) (n : ℕ) :
    Nodo (z+3^w*n) w (eleva w n y d) d ∧ peso d (eleva w n y d)=peso d y := by
  rw [Nodo,eleva,salto,mul_assoc,(alzar _ _ _).1,(alzar _ _ _).2,
    g.1,←mul_assoc (3^_),←pow_add,Nat.add_sub_of_le g.2]
  exact ⟨⟨rfl,g.2⟩,rfl⟩

theorem baja (g : Nodo (z+3^w*n) w u d) :
    ∃ y, Nodo z w y d ∧ u=eleva w n y d := by
  have h : salto w u d*n≤u := by
    by_contra! t
    rw [salto,mul_assoc] at t
    have r := CodexBResiduoTrazo.tamano t
    rw [g.1,←mul_assoc,←pow_add,Nat.add_sub_of_le g.2] at r
    omega
  obtain ⟨y,e⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm,salto,mul_assoc] at e
  have t := alzar d y (3^(w-peso d u)*n)
  rw [←e,g.1] at t
  have q := t.2
  rw [←q,←mul_assoc,←pow_add,Nat.add_sub_of_le g.2] at t
  exact ⟨y,⟨(Nat.add_right_cancel t.1).symm,q ▸ g.2⟩,by rw [eleva,salto,←q,mul_assoc];exact e⟩

theorem padre (g : Nodo z w y (d+1)) : Nodo z w (T y) d := by
  rw [Nodo,iterar,peso] at g
  exact ⟨g.1,by omega⟩

theorem arista (g : Nodo z w y (d+1)) (n : ℕ) :
    T (eleva w n y (d+1))=eleva w n (T y) d ∧ eleva w n y (d+1)%2=y%2 := by
  have b := g.2
  rw [peso] at b
  have s : y%2+(w-peso (d+1) y)=w-peso d (T y) := by rw [peso];omega
  let a := 2^d*(3^(w-peso (d+1) y)*n)
  have h : T (y+2*a)=T y+3^(y%2)*a := by
    simpa only [pow_one,iterar,peso,add_zero] using (alzar 1 y a).1
  have v : eleva w n y (d+1)=y+2*a := by unfold eleva salto a;rw [pow_succ'];ring
  rw [v,h]
  refine ⟨?_,by omega⟩
  unfold eleva salto a
  rw [←s,pow_add];ring

theorem inyectiva (g : Vale w) (v : 0<n) (p : Nodo z w x d) (q : Nodo z w y e)
    (h : eleva w n x d=eleva w n y e) : x=y ∧ d=e := by
  obtain ⟨a,b⟩ := (iguales g (ruta p) (ruta q) v).mp h
  have t : Odd (3:ℕ) := by decide
  exact ⟨a,(CodexBPendientesImpares.dos t.pow t.pow b).1⟩

theorem todas (g : Vale w) (v : 0<n) (u : ℕ) :
    (∃ d, Nodo (z+3^w*n) w u d) ↔
    ∃! p : ℕ × ℕ, Nodo z w p.1 p.2 ∧ u=eleva w n p.1 p.2 := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨y,a,e⟩ := baja h
    refine ⟨(y,d),⟨a,e⟩,?_⟩
    rintro ⟨x,b⟩ ⟨q,l⟩
    exact Prod.ext (inyectiva g v q a (l.symm.trans e)).1 (inyectiva g v q a (l.symm.trans e)).2
  rintro ⟨⟨y,d⟩,⟨h,rfl⟩,_⟩
  exact ⟨_,(sube h _).1⟩

theorem una (g : Vale w) (l : 3^w≤z) (p : Nodo z w y d) (q : Nodo z w y e) : d=e := by
  have u : z=z-3^w+3^w*1 := by rw [mul_one,Nat.sub_add_cancel l]
  rw [u] at p q
  obtain ⟨x,h,a⟩ := baja p
  obtain ⟨v,t,b⟩ := baja q
  exact (inyectiva g (by decide : 0<1) h t (a.symm.trans b)).2

theorem ciclo (g : Vale (peso d z)) (p : 0<d) (h : iterar d z=z) : z<3^peso d z := by
  by_contra! t
  have v := una g t (y:=z) (d:=d) (e:=0) ⟨h,le_rfl⟩ ⟨by rw [iterar],by rw [peso];omega⟩
  omega

end CodexBArbolLevantado
#print axioms CodexBArbolLevantado.sube
#print axioms CodexBArbolLevantado.baja
#print axioms CodexBArbolLevantado.arista
#print axioms CodexBArbolLevantado.inyectiva
#print axioms CodexBArbolLevantado.todas
#print axioms CodexBArbolLevantado.una
#print axioms CodexBArbolLevantado.ciclo


/- Dos clases distintas por palabra de exponentes, sin suponer
   independencia de observaciones en una órbita. -/
import NodoUnitario
namespace PalabraUnitaria
open FlechaUnitaria ClasesUnitarias NodoUnitario AritmeticaUnitaria

def Valida : List Nat → Prop
  | [] => True
  | r::l => 2≤r ∧ Valida l

def Derecha (r : Nat) : List Nat → Nat → Prop
  | [],X => Nodo X ∧ Racha r X
  | q::l,X => Nodo X ∧ Racha r X ∧ ∃ Y, Unidad (X-1) (Y-1) ∧ Derecha q l Y

def Izquierda : List Nat → Nat → Prop
  | [],_ => True
  | r::l,Y => ∃ X, Nodo X ∧ Racha r X ∧ Unidad (X-1) (Y-1) ∧ Izquierda l X

def Palabra (i : List Nat) (r : Nat) (d : List Nat) (X : Nat) :=
  Izquierda i X ∧ Derecha r d X

variable {i d : List Nat} {r X Y : Nat}

theorem inicio (u : Unidad (X-1) (Y-1)) : Nodo X := by
  have g := (crece u).1
  obtain ⟨_,p,_⟩ := u
  exact ⟨g,p.2⟩

theorem centro (h : Derecha r d X) : Nodo X := by
  cases d <;> exact h.1

theorem der (v : Valida (r::d)) :
    Derecha r d X ↔ Futuro r d X ∧ X%3≠0 := by
  induction d generalizing r X with
  | nil =>
    exact ⟨fun ⟨g,h⟩ => ⟨marcaFinal g h,(datos g).1⟩,
           fun ⟨g,h⟩ => fin v.1 g h⟩
  | cons q l ih =>
    constructor
    · rintro ⟨g,h,Y,u,p⟩
      have b := g.1
      exact ⟨⟨Y,ecuacion (by omega) u h,((ih v.2).mp p).1⟩,(datos g).1⟩
    rintro ⟨⟨Y,e,f⟩,a⟩
    have j := destino v.1 e
    have y := (ih v.2).mpr ⟨f,by omega⟩
    obtain ⟨u,h⟩ := origen v.1 e a (centro y)
    exact ⟨inicio u,h,Y,u,y⟩

theorem residuo (h : Valida i) (p : Pasado 1 i X ∨ Pasado 2 i X) : X%3≠0 := by
  cases i with
  | nil => simp only [Pasado] at p; omega
  | cons r l =>
    rcases p with ⟨Y,e,_⟩|⟨Y,e,_⟩ <;> have := destino h.1 e <;> omega

theorem izq (v : Valida i) (g : Nodo Y) :
    Izquierda i Y ↔ Pasado 1 i Y ∨ Pasado 2 i Y := by
  induction i generalizing Y with
  | nil =>
    have := (datos g).1
    simp only [Izquierda,Pasado,true_iff]
    omega
  | cons r l ih =>
    constructor
    · rintro ⟨X,b,h,u,p⟩
      have := b.1
      have e := ecuacion (by omega) u h
      rcases (ih v.2 b).mp p with a|a
      · exact Or.inl ⟨X,e,a⟩
      exact Or.inr ⟨X,e,a⟩
    have y (X : Nat) (e : E r X Y) (p : Pasado 1 l X ∨ Pasado 2 l X) :
        Izquierda (r::l) Y := by
      obtain ⟨u,h⟩ := origen v.1 e (residuo v.2 p) g
      exact ⟨X,inicio u,h,u,(ih v.2 (inicio u)).mpr p⟩
    rintro (⟨X,e,p⟩|⟨X,e,p⟩)
    · exact y X e (Or.inl p)
    exact y X e (Or.inr p)

theorem patron (a : Valida i) (b : Valida (r::d)) :
    Palabra i r d X ↔ Futuro r d X ∧ (Pasado 1 i X ∨ Pasado 2 i X) := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨((der b).mp q).1,(izq a (centro q)).mp p⟩
  rintro ⟨p,q⟩
  have y := (der b).mpr ⟨p,residuo a q⟩
  exact ⟨(izq a (centro y)).mpr q,y⟩

theorem dosClases (a : Valida i) (b : Valida (r::d)) :
    ∃ u v w, v%3^(trits i)≠w%3^(trits i) ∧ ∀ X, 0<X →
      (Palabra i r d X ↔ X%2^(bits r d)=u%2^(bits r d) ∧
        (X%3^(trits i)=v%3^(trits i) ∨ X%3^(trits i)=w%3^(trits i))) := by
  obtain ⟨u,f⟩ := una r d
  obtain ⟨v,g⟩ := rama 1 i
  obtain ⟨w,h⟩ := rama 2 i
  refine ⟨u,v,w,?_,fun X p => ?_⟩
  · intro e
    let t := v+3^(trits i)*1
    have y : 0<t := by
      have := Nat.pow_pos (n:=trits i) (by decide : 0<3)
      unfold t
      omega
    have z : t%3^(trits i)=v%3^(trits i) := Nat.add_mul_mod_self_left _ _ _
    exact disjuntas i t ((g t y).mpr z) ((h t y).mpr (z.trans e))
  rw [patron a b,f,g _ p,h _ p]

end PalabraUnitaria
#print axioms PalabraUnitaria.patron
#print axioms PalabraUnitaria.dosClases

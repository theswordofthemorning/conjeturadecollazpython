import CodexBTrasladaCita

/- Codex B · Correspondencia de todos los visitantes a cada par
   de fechas, con conservación del peso y del precio de cada uno. -/
namespace CodexBBiyectaCita
open Salidas Reinicios CodexBTrasladaCita CodexBTrazo CodexBPrecioTecho
attribute [local irreducible] T iterar peso
variable {x y z v D i d n : ℕ}

def Gana (x i d y : ℕ) := 0<y ∧ iterar d y=iterar i x ∧ Mejora x i y d
def Chico (x i d y : ℕ) := 0<y ∧ y<x ∧ iterar d y=iterar i x

theorem centro (l : i≤D) (x n : ℕ) :
    iterar i (x+6^D*n)=iterar i x+3^(peso i x+D)*(2^(D-i)*n) ∧
    peso i (x+6^D*n)=peso i x := by
  rw [show 6^D*n=2^i*(3^D*(2^(D-i)*n)) by
    rw [show (6:ℕ)=2*3 by decide,mul_pow,mul_left_comm (2^i),←mul_assoc (2^i),
      ←pow_add,Nat.add_sub_of_le l];ring,pow_add,mul_assoc (3^_)]
  exact alzar _ _ _

theorem avanza (h : d≤D) (x i y n : ℕ) :
    iterar d (mueve x i D d y n)=iterar d y+3^(peso i x+D)*(2^(D-i)*n) ∧
    peso d (mueve x i D d y n)=peso d y := by
  have p := cota d y
  rw [mueve,factor,mul_assoc,mul_assoc,(alzar _ _ _).1,(alzar _ _ _).2,
    ←mul_assoc (3^peso d y),←pow_add,show peso d y+(D-peso d y+peso i x)=peso i x+D by omega]
  exact ⟨rfl,rfl⟩

theorem inyectiva (h : d≤D) (g : mueve x i D d y n=mueve x i D d z n) : y=z := by
  have f : peso d y=peso d z := by rw [←(avanza h x i y n).2,g,(avanza h x i z n).2]
  rw [mueve,mueve,f] at g
  exact Nat.add_right_cancel g

theorem revierte (l : i≤D) (h : d≤D) (g : iterar d v=iterar i (x+6^D*n)) :
    ∃ y, v=mueve x i D d y n ∧ iterar d y=iterar i x := by
  rw [(centro l x n).1] at g
  let k := 3^(D-peso d v+peso i x)*(2^(D-i)*n)
  have b : 2^d*k≤v := by
    by_contra! s
    have t := CodexBResiduoTrazo.tamano s
    have w := cota d v
    unfold k at t
    rw [g,←mul_assoc (3^peso d v),←pow_add,show peso d v+(D-peso d v+peso i x)=peso i x+D by omega] at t
    omega
  obtain ⟨y,e⟩ := Nat.exists_eq_add_of_le b
  rw [add_comm] at e
  have a := (alzar d y k).2
  rw [←e] at a
  have u : v=mueve x i D d y n := by
    rw [mueve,factor,←a,mul_assoc,mul_assoc]
    exact e
  rw [u,(avanza h _ _ _ _).1] at g
  exact ⟨y,u,Nat.add_right_cancel g⟩

theorem levanta (l : i≤D) (h : d≤D) (p : 0<n) (g : Gana x i d y) :
    Chico (x+6^D*n) i d (mueve x i D d y n) := by
  refine ⟨Nat.lt_of_lt_of_le g.1 (Nat.le_add_right _ _),(orden l h p g.2.1).mpr g.2.2,?_⟩
  rw [(avanza h _ _ _ _).1,(centro l _ _).1,g.2.1]

theorem exacta (a : 0<x) (l : i≤D) (h : d≤D) (p : 0<n) :
    Chico (x+6^D*n) i d v ↔ ∃! y, Gana x i d y ∧ v=mueve x i D d y n := by
  constructor
  · rintro ⟨_,t,g⟩
    obtain ⟨y,u,e⟩ := revierte l h g
    rw [u] at t
    exact ⟨y,⟨⟨CodexBSeisElevado.positiva a e,e,(orden l h p e).mp t⟩,u⟩,
      fun z w=>inyectiva h (w.2.symm.trans u)⟩
  rintro ⟨y,⟨f,rfl⟩,_⟩
  exact levanta l h p f

theorem mismas_fechas (a : 0<x) (l : i≤D) (h : d≤D) (p : 0<n) :
    (∃ y, Gana x i d y) ↔ ∃ v, Chico (x+6^D*n) i d v := by
  refine ⟨fun ⟨_,g⟩=>⟨_,levanta l h p g⟩,?_⟩
  rintro ⟨_,t⟩
  obtain ⟨y,⟨u,_⟩,_⟩ := (exacta a l h p).mp t
  exact ⟨y,u⟩

end CodexBBiyectaCita
#print axioms CodexBBiyectaCita.centro
#print axioms CodexBBiyectaCita.avanza
#print axioms CodexBBiyectaCita.inyectiva
#print axioms CodexBBiyectaCita.revierte
#print axioms CodexBBiyectaCita.exacta
#print axioms CodexBBiyectaCita.mismas_fechas
